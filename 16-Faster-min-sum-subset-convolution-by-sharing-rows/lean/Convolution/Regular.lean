module

public import Convolution.Tables

@[expose] public section
set_option autoImplicit false

namespace MSSC
variable {A B C I : Type} [Model A] [Model B] [Model C] {n b d : I → Nat} {x : I → A} {y : I → B}

abbrev Positive (d : I → Nat) := {i // 0 < d i}
abbrev Bottom (d : I → Nat) := {i // d i = 0}

/-- A computation with a fixed branching factor and polynomial depth. -/
def Work.regular (r : Nat) (step : I → Nat → I) (h : Poly n d)
    (hd : Fast n x d) (pos : ∀ i, 0 < b i)
    (dec : ∀ i, 0 < d i → ∀ j < r, n (step i j) = n i ∧ d (step i j) < d i)
    (level : ∀ i, 0 < d i → mass (List.range r) (fun j => b (step i j)) ≤ b i)
    (down : ∀ j < r, Work (fun i : Positive d => n i) (fun i => x i)
        (fun i => x (step i j)) (fun i => b i))
    (up : Work (fun i : Positive d => n i)
        (fun i => (x i, (List.range r).map (fun j => y (step i j))))
        (fun i => y i) (fun i => b i))
    (leaf : Work (fun i : Bottom d => n i) (fun i => x i) (fun i => y i) (fun i => b i)) :
    Work n x y b := by
  let calls := fun i => if d i = 0 then [] else (List.range r).map (step i)
  let p i := decide (d i = 0)
  have hp : Fast n x p := (hd.nat h).eq (.nat _ 0)
  have z (i : When p true) : d i = 0 := of_decide_eq_true i.property
  have s (i : When p false) : 0 < d i := Nat.pos_of_ne_zero (of_decide_eq_false i.property)
  let S := fun i : When p false => (⟨i.val, s i⟩ : Positive d)
  let Z := fun i : When p true => (⟨i.val, z i⟩ : Bottom d)
  apply Work.tree calls h pos
  · apply hp.branch
    · exact ((Fast.nil _ A).work _).change fun i => by simp [calls,z i]
    · apply (Work.fixed (List.range r) (fun i j => x (step i.val j)) ?_).change
      · intro i
        simp [calls, Nat.ne_of_gt (s i), Function.comp_def]
      · intro j hj
        exact (down j (List.mem_range.mp hj)).pull S
  · apply (hp.attach _).branch
    · exact (Fast.id _).fst.before (leaf.pull Z)
    · have eq : (fun i : When p false => (x i, (calls i).map y)) =
          (fun i => (x (S i), (List.range r).map (fun j => y (step (S i) j)))) := by
        funext i; simp [S,calls,Nat.ne_of_gt (s i),Function.comp_def]
      rw [eq]
      exact up.pull S
  · intro i j hj
    by_cases he : d i = 0
    · simp [calls,he] at hj
    simp only [calls, he, ↓reduceIte, List.mem_map, List.mem_range] at hj
    obtain ⟨l,hl,rfl⟩ := hj
    exact dec i (Nat.pos_of_ne_zero he) l hl
  · intro i
    by_cases he : d i = 0
    · simp [calls, he]
    simpa [calls,he] using level i (Nat.pos_of_ne_zero he)

/-- Retrieve one answer in a fixed list of subcalls. -/
def Fast.child (r j : Nat) (y : I → Nat → B) (hj : j < r) (fallback : I → B)
    (h : Fast n x fallback) :
    Fast n (fun i => (x i,(List.range r).map (y i))) (fun i => y i j) := by
  apply (Fast.pick j (Fast.id _).snd (h.attach _)).change
  intro i
  simp [List.getElem?_map, List.getElem?_range hj]

end MSSC
