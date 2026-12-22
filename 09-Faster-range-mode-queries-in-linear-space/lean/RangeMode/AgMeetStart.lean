module

public import RangeMode.AgMeetContent
public import RangeMode.AgStreamWindow

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Meet Probe Thin

def startSize (p : Meet.Shape) (l : Items) (s : Nat) :=
  siftLength (p.n 0) (p.shape 0) (l.live p s)

theorem start_limit (p : Meet.Shape) (l : Items) (s : Nat) :
    startSize p l s≤3*p.Z := by
  have ht := sift_length (p.n 0) (p.shape 0) (l.live p s)
  rw [shape_span (Nat.zero_le _)] at ht
  have := p.num 0
  have := p.sizeP
  unfold startSize; omega

variable {I : Type} {e : Env I} {a : I → Band.Params} {p : I → Meet.Shape}
  {l : I → Items} {s : I → Nat}

theorem LocalShape.numZ (h : LocalShape e a p) (i : I) (k : Nat) :
    (p i).n k≤(a i).Z := by rw [←h.zeq]; exact (p i).num _

theorem Seeded.start (h : Seeded e a p s) (u : ItemData e a l) :
    Writes e (fun i => startSize (p i) (l i) (s i))
      (fun i => Sift.write ((p i).n 0) ((p i).first (l i) (s i)))
      (fun i => (a i).Z^28) (fun i => 8*(a i).Z) := by
  have hs i := shape_span (p:=p i) (Nat.zero_le _)
  refine cacheBits (S:=fun i => (l i).live (p i) (s i))
    (b:=fun i => 2*((p i).shape 0).n+1) (u:=fun i => (a i).Z^11)
    h.stats.P (fun hf hk _ => (h.pull hf).live (u.pull hf) hk) ?_ ?_ ?_ ?_
  · exact fun i => Nat.le_trans (LocalStep _ (h.sizeP i)) ((a i).power (by decide))
  · intro i
    have ht := start_limit (p i) (l i) (s i)
    rw [h.zeq] at ht
    exact Nat.le_trans (by omega : _ ≤8*(a i).Z+1)
      (Nat.le_trans (factorZ _ (oneZ _)) ((a i).power (by decide)))
  · intro i
    have hz : 0<(p i).n 0 := Nat.pow_pos (by decide)
    have he := Nat.le_trans (Nat.le_mul_of_pos_left _ hz) (Nat.le_of_eq (hs i))
    have := h.sizeP i
    have := twoZ (a i)
    omega
  intro J g f hf ht
  have hh := h.pull hf
  refine ((hh.codec (Know.zero g) (fun _ => Nat.zero_le _)).initial (hh.stats.n (Know.zero g))
    (hh.nat (fun i => Nat.le_trans (Nat.le_of_eq (hs (f i)))
      (Nat.le_trans (hh.sizeP i) (ZN _)))) (ht.resize (fun i => Nat.le_of_eq (hs (f i))))).mono ?_
  exact fun i => Nat.le_trans (LocalStep _ (hh.numZ i _)) ((a _).power (by decide))

theorem Seeded.keys (h : Seeded e a p s) (u : ItemData e a l) :
    Writes e (fun i => (p i).P)
      (fun i j => ((l i).key ((l i).inv (p i) (s i) j) : Int))
      (fun i => (a i).Z^28) (fun i => 8*(a i).Z) := by
  refine (Writes.nat (t:=fun i => (a i).Z^11) h.stats.P ⟨?_⟩).mono
    (fun i => Nat.le_trans (LocalStep _ (h.sizeP i)) ((a i).power (by decide)))
  intro J g f j hf hj _
  exact ((h.pull hf).inv (u.pull hf) hj).letVal
    (fun hg hk => (((u.pull hf).pull hg).key hk).raiseZ (by decide))

end RangeMode.AG
