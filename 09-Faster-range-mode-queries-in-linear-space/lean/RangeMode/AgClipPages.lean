module

public import RangeMode.AgClipMembers

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Meet Thin

variable {I : Type} {e : Env I} {a : I → Band.Params} {p : I → Clip.Tile}
  {j k s : I → Nat} {l : I → Items}

theorem LocalClip.pagesZ (h : LocalClip e a p s) (i : I) :
    (p i).box.pages≤(a i).Z^2 := by
  have hx := panel_pages (p i).box
  have ht := h.HZ i
  change _ ≤ (p i).H+1 at hx
  apply Nat.le_trans _ (factorZ _ (oneZ _)); omega

theorem LocalClip.numPages (h : LocalClip e a p s) :
    Know e (fun i => (p i).box.pages) :=
  h.spec.pages.know (h.nat (fun i => Nat.le_trans (h.pagesZ i) (powerN _ (by decide))))

theorem LocalClip.pagePos (h : LocalClip e a p s) (hj : Know e j)
    (hi : ∀ i, j i<(p i).box.pages) :
    Know e (fun i => j i*(p i).box.t) ∧ ∀ i, j i*(p i).box.t≤(p i).H := by
  have hu i : j i*(p i).box.t≤(p i).H :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (hi i))) (Nat.div_mul_le_self ..)
  exact ⟨hj.mul h.spec.t (h.nat (fun i => Nat.le_trans (hu i)
    (Nat.le_trans (h.HZ _) (ZN _)))),hu⟩

theorem LocalClip.raw (h : LocalClip e a p s) (v : ItemData e a l)
    (hj : Know e j) (hi : ∀ i, j i<(p i).box.pages) :
    Eval e (fun i => (p i).box.raw ((p i).mask (l i) (s i)) (j i))
      (fun i => (a i).Z^11) := by
  obtain ⟨hx,hu⟩ := h.pagePos hj hi
  have ht i : (p i).box.t≤(a i).Z := Nat.le_trans (Nat.le_of_eq (h.teq i)) (a i).tiny
  refine (Access.pack (t:=fun i => (a i).Z^9) ?_ h.room h.spec.t h.room.two
    (fun _ _ _ => Nat.lt_succ_of_le (bit_le _))
    (h.nat (fun i => Nat.le_trans (Nat.le_of_eq (h.zeq i)) (ZN _)))).mono
    (fun i => LocalStep _ (ht i))
  constructor
  intro J g f k hf hk hl
  have u := h.pull hf
  have hz := (hx.pull hf).add hk (u.broad (fun i => by
    have h₁ := Nat.le_trans (hu (f i)) (Nat.le_trans (h.HZ _) (ZN _))
    have h₂ := Nat.lt_of_lt_of_le (hl i) (Nat.le_trans (ht _) (ZN _))
    omega))
  exact u.second.find (v.pull hf) u.start (fun _ => (p _).start) hz

theorem LocalClip.pages (h : LocalClip e a p s) (v : ItemData e a l) :
    Writes e (fun i => (p i).box.pages)
      (fun i j => (Deep.weight (j*(p i).box.t) ((p i).mask (l i) (s i)) : Int))
      (fun i => (a i).Z^15) (fun i => 4*(a i).Z) := by
  refine (Writes.nat (t:=fun i => (a i).Z^11) h.numPages ⟨?_⟩).mono
    (fun i => Nat.le_trans (step_by _ (h.pagesZ i) (Nat.le_refl _))
      ((a i).power (by decide)))
  intro J g f j hf hj hi
  obtain ⟨hx,hu⟩ := (h.pull hf).pagePos hj hi
  exact (h.pull hf).weight (v.pull hf) hx hu

theorem LocalClip.rawPages (h : LocalClip e a p s) (v : ItemData e a l) :
    Writes e (fun i => (p i).box.pages)
      (fun i j => ((p i).box.raw ((p i).mask (l i) (s i)) j : Int))
      (fun i => (a i).Z^15) (fun i => 4*(a i).Z) := by
  refine (Writes.nat (t:=fun i => (a i).Z^11) h.numPages ⟨?_⟩).mono
    (fun i => Nat.le_trans (step_by _ (h.pagesZ i) (Nat.le_refl _))
      ((a i).power (by decide)))
  exact fun hf hj hi => (h.pull hf).raw (v.pull hf) hj hi

end RangeMode.AG
