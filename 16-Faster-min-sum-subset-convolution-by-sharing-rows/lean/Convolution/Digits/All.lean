module

public import Convolution.Digits.Visit

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! List every cut once with initial flag zero. This occurs only when
there is enough total precision to absorb even the full list. -/

namespace MSSC.Heavy

def unmarked (p : Pair) : Item := (p.1,p.2,0)
def complete (n : Nat) := restrict n fun s => (splits s).map unmarked

theorem complete_on {s : Mask} {n : Nat} (hs : s ∈ cube n) :
    complete n s = (splits s).map unmarked := ite_eq_left hs

theorem complete_volume (n : Nat) : volume n (complete n) = 3^n := by
  unfold volume
  rw [mass_congr (g:=fun s => 2^pop s) (fun s hs =>
    by rw [complete_on hs,List.length_map,length_splits]),cube_power]

theorem complete_full (n : Nat) : Full n (complete n) := by
  intro s hs
  rw [complete_on hs,List.length_map]
  refine ⟨splits_pos _,?_⟩
  intro a ha
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
  exact ⟨cut_of_mem hp,Or.inl rfl⟩

namespace Tree

variable {A I : Type} [Model A] {n t : I → Nat} {x : I → A}
    {q : I → Digit} {r : I → Rows}

def initial (h : Tree n x q t) :
    Work n x (fun i => complete (q i).n) (base q) := by
  have a : Within n (space q) (base q) :=
    .by_le fun _ => Nat.le_mul_of_pos_left _ (h.pos _)
  have b : Within n (fun i => 3^(q i).n) (base q) := by
    apply ((Within.refl n (base q)).factor (.const (3^9))).mono
    intro i
    rw [Nat.mul_comm]
    apply Nat.le_trans (all_le _)
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_right
    rw [h.size]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  apply build (t:=fun _ s => 2^pop s) h.dimCode
    ((Within.by_le (fun _ => cube_peak _)).trans a)
  · simp only [cube_power]; exact b
  · have u := ((ShortRows.cube h.dimCode.poly).arg x).splits
    exact u.map (f:=fun _ => unmarked)
      ((Fast.id _).snd.fst.pair ((Fast.id _).snd.snd.pair (.lit _ 0)))

def decode (h : Tree n x q t) (hr : ∀ i, Full (q i).n (r i))
    (g : Fast n x (fun i => (q i).stack (r i) (t i) (2^t i))) :
    Work n x (fun i => (q i).best (r i)) (base q) :=
  (h.geometry.decode hr g).budget h.fits

def solve (h : Tree n x q t) (ht : ∀ i, lanes (q i).n ≤ 2^t i)
    (hg : Fast n x (fun i => (q i).data)) :
    Act n (speed q) x (fun i => (q i).best (complete (q i).n)) (base q) := by
  let v i := ((q i).nodes (t i),complete (q i).n)
  let r i := complete (q i).n
  let w i := (q i).stack (r i) (t i) (2^t i)
  have e (i) : Full (q i).n (r i) := complete_full _
  have g := (Fast.id (n:=n) (fun i => (x i,v i))).snd
  have u := (h.attach v).run g.fst ht e (fun _ => Nat.le_of_eq (complete_volume _)) g.snd
  exact ((h.leaves hg).both h.initial).saveAct
    (u.saveLocal (((h.attach v).attach w).decode e (Fast.id _).snd))

end Tree
end MSSC.Heavy
