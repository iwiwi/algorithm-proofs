module

public import RangeMode.AgPatchTest

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Thin

theorem Bd (a : Band.Params) : a.B≤a.d := Nat.le_trans (Nat.le_mul_of_pos_right _ a.tp)
  (Nat.le_mul_of_pos_right _ (Nat.mul_pos a.wp (Nat.pow_pos a.tp)))

theorem list_edge (a : Band.Params) : listTime a≤edgeWork a 17 :=
  Nat.mul_le_mul_right _ (Bd _)

theorem patch_cost (a : Band.Params) :
    a.screen.delay*(a.G*edgeWork a 17)≤graphBill a 18 := by
  rw [Nat.mul_comm]
  have h := Nat.le_trans (Nat.mul_le_mul_right (edgeWork a 17) (G_pair a))
    (Nat.le_of_eq (edge_bill a 17))
  apply Nat.le_trans (Nat.mul_le_mul h a.delay_le)
  exact Nat.le_of_eq (by simpa using bill_shift a 17 1)

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {z : ∀ i, Geometry (a i)} {r : Bool} {l x n m t u b s : I → Nat}
  {v : I → Mem} {S : I → Deep.Mask}

theorem cacheBits (hn : Know e n)
    (test : ∀ {J : Type} {g : Env J} {f : J → I} {k : J → Nat}, Refines e g f →
      Know g k → (∀ i, k i<n (f i)) → Test g (fun i => S (f i) (k i)) (fun i => u (f i)))
    (ht : ∀ i, steps (n i) (u i)≤t i) (hm : ∀ i, m i≤t i)
    (hz : ∀ i, 2*n i+1+b i≤s i)
    (run : ∀ {J : Type} {g : Env J} {f : J → I}, Refines e g f →
      Bits g (fun i => n (f i)) (fun i => S (f i)) →
      Writes g (fun i => m (f i)) (fun i => v (f i)) (fun i => t (f i)) (fun i => b (f i))) :
    Writes e m v t s := by
  have ha : Access e n (fun i j => bit (S i j)) u :=
    ⟨fun hf hk hi => (test hf hk hi).bit⟩
  refine ((Writes.nat (s:=fun _ => 0) hn ha).mono ht).usingTable
    (fun i => by dsimp; have := hz i; omega) hz
    (fun i => Nat.le_trans (steps_ge ..) (ht i)) hm ?_
  intro J g f hf hc
  exact run hf ⟨fun hu hk hi => (hc.pull hu).at hk hi⟩

theorem Directed.patchCodes (h : Directed e a A z r)
    (hl : Know e l) (hu : ∀ i, l i<(a i).screen.delay)
    (hx : Know e x) (hi : ∀ i, x i<(a i).G) :
    Writes e (fun i => (a i).screen.listSize)
      (fun i => (a i).screen.codes (((z i).grid.z r).patch ((a i).common.P (A i)) (l i) (x i)))
      (fun i => edgeWork (a i) 17) (fun i => 20*(a i).W) := by
  refine cacheBits (S:=fun i => ((z i).grid.z r).patch ((a i).common.P (A i)) (l i) (x i))
    (u:=fun i => (a i).Z^3) (b:=fun i => 16*(a i).Q) h.d ?_ ?_
    (fun _ => Nat.le_trans (screen_rates _).2.1 (list_edge _)) ?_ ?_
  · intro J g f k hf hk _
    exact (h.pull hf).patch (hl.pull hf) (fun _ => hu _) (hx.pull hf) (fun _ => hi _) hk
  · intro i
    exact Nat.le_trans (scale_by _ (Nat.le_refl _) (Nat.le_refl _)) (edge_mono _ (by decide))
  · intro i; have := dW (a i); have := (a i).QW; have := Wp (a i); omega
  intro J g f hf hb
  exact ((h.pull hf).codes hb).mono (fun _ => list_edge _)

end RangeMode.AG
