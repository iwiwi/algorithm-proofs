module

public import Convolution.Chunks.Individual

@[expose] public section
set_option autoImplicit false

/-!
## A certificate for a block boundary

The guard at offset -1 prevents a residue just below zero from reappearing
after appending bits. Guarding offsets -1, 0, 1 suffices at every depth.
-/

namespace MSSC.Chunks

def near (c : Int) := -1 ≤ c ∧ c ≤ 1

theorem mapped {A B : Type} {xs : List A} {f : A → B} {p : B → Prop} :
    (∃ u ∈ xs.map f, p u) ↔ ∃ v ∈ xs, p (f v) := by
  constructor
  · rintro ⟨u,h,hp⟩; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h; exact ⟨v,hv,hp⟩
  · rintro ⟨v,hv,hp⟩; exact ⟨_,List.mem_map.mpr ⟨v,hv,rfl⟩,hp⟩

def agrees (z : Int) (l : List Int) : Prop :=
  ∀ c, near c → (z = c ↔ ∃ t ∈ l, z = t + c)

theorem next_test {z v c : Int} {l : List Int} (h : agrees z l)
    (step : 2*z-2 ≤ v ∧ v ≤ 2*z+2) (hc : near c) :
    v = c ↔ ∃ t ∈ l, v = t*2 + c := by
  unfold near at hc
  constructor
  · intro e
    obtain ⟨t,ht,he⟩ := (h z (by unfold near; omega)).mp rfl
    exact ⟨t,ht,by omega⟩
  · rintro ⟨t,ht,he⟩
    have := (h (z-t) (by unfold near; omega)).mpr ⟨t,ht,by omega⟩
    omega

abbrev Data := Table × Table × Table × List Int

def Data.a (r : Data) := r.1
def Data.b (r : Data) := r.2.1
def Data.c (r : Data) := r.2.2.1
def Data.tags (r : Data) := r.2.2.2

def Data.offsets (r : Data) (a b s : Mask) (d : Nat) :=
  r.tags.map fun t => (r.a a + r.b b - r.c s + t) * (2:Int)^d

def gap (x : Input) (i : Nat) (a b s : Mask) := x.sumAt i a b - x.state i s

def Valid (x : Input) (i : Nat) (r : Data) :=
  ∀ s ∈ cube x.n, ∀ a b, Cut a b s → agrees (gap x i a b s) (r.offsets a b s 0)

def empty : Data := (fun _ => 0,fun _ => 0,fun _ => 0,[0])

theorem empty_valid (x : Input) : Valid x 0 empty := by
  intro s hs a b hab c _
  simp [Data.offsets,empty,Data.a,Data.b,Data.c,Data.tags]

variable {x : Input} {i j : Nat} {r : Data} {s a b : Mask}

theorem state_step (x : Input) (i : Nat) (s : Mask) :
    2*x.state i s ≤ x.state (i+1) s ∧ x.state (i+1) s ≤ 2*x.state i s + 2 := by
  by_cases h : s ∈ cube x.n
  · rw [Input.state,Input.step,support_on _ h]
    unfold selectValue; split <;> try split
    all_goals omega
  · have t (k : Nat) : x.state k s = 0 := by
      cases k with
      | zero => rfl
      | succ k => simp [Input.state,Input.step,support,h]
    simp [t]

theorem Valid.extend (v : Valid x i r) (h : i ≤ j) (e : j ≤ x.b+1)
    (hs : s ∈ cube x.n) (hc : Cut a b s) :
    agrees (gap x j a b s) (r.offsets a b s (j-i)) := by
  induction j with
  | zero =>
    have := Nat.eq_zero_of_le_zero h; subst i; exact v s hs _ _ hc
  | succ j ih =>
    by_cases hh : i=j+1
    · subst i; simpa using v s hs _ _ hc
    have ha : i ≤ j := by omega
    intro c hnear
    have step : 2*gap x j a b s - 2 ≤ gap x (j+1) a b s ∧
        gap x (j+1) a b s ≤ 2*gap x j a b s + 2 := by
      have := Input.sum_step (x := x) (i := j) (by omega) a b
      have := state_step x j s
      unfold gap; omega
    rw [next_test (ih ha (by omega)) step hnear]
    simp only [Data.offsets,mapped,show j+1-i=j-i+1 by omega,Int.pow_succ,Int.mul_assoc]

end MSSC.Chunks
