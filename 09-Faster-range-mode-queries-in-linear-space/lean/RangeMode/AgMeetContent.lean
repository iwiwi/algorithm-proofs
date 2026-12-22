module

public import RangeMode.AgMeetReply

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Meet Probe Thin

variable {I : Type} {e : Env I} {a : I → Band.Params} {p : I → Meet.Shape}
  {l : I → Items} {j s : I → Nat}

theorem LocalShape.widthZ (h : LocalShape e a p) (i : I) {j : Nat} (hj : j≤(p i).depth) :
    (p i).width j≤(a i).Z^6 := by
  have ht := Nat.mul_le_mul ((p i).num j) (Meet.Shape.descriptor hj)
  rw [←Nat.pow_succ',h.zeq] at ht
  exact ht

theorem LocalShape.answers (h : LocalShape e a p) (hj : Know e j) (hi : ∀ i, j i<(p i).depth) :
    Writes e (fun i => (p i).width (j i)) (fun i => ((p i).stage (j i)).answers (fun _ => 1))
      (fun i => (a i).Z^26) (fun i => 8*(a i).Z) := by
  have hd i := Nat.le_of_lt (hi i)
  have ht := h.stage hj hi
  have hm : Word e (fun i => answerSpan ((p i).stage (j i)) ((p i).n (j i))) := by
    apply h.broad
    intro i
    change (p i).n (j i)*((p i).shape (j i)).n+3*((p i).shape (j i)).n≤_
    rw [shape_span (hd i)]
    have := Nat.le_trans (h.sizeP i) (ZN _)
    have : ((p i).shape (j i)).n≤(a i).N := ht.before.small i
    omega
  refine (ht.answers (t:=fun i => (a i).Z^3) ⟨fun hf _ _ =>
    (h.room.one.pull hf).eval _⟩ hm (fun _ => Nat.le_refl _) (h.replyWord hd)
    (h.stats.n hj) _).mono ?_
  intro i
  exact Nat.le_trans (Zpower_le (a i) (h.widthZ i (hd i))
    (LocalStep _ (d:=3) (h.lenZ i (j i)))) ((a i).power (by decide))

theorem Seeded.requests (h : Seeded e a p s) (u : ItemData e a l)
    (hj : Know e j) (hi : ∀ i, j i<(p i).depth) :
    Writes e (fun i => (p i).width (j i))
      (fun i => pack ((p i).shape (j i)).size (fun b c =>
        ((p i).request (s i) (l i).token (j i) b c : Int)))
      (fun i => (a i).Z^26) (fun i => 8*(a i).Z) := by
  have hd i := Nat.le_of_lt (hi i)
  refine (Prints.grid (t:=fun i => (a i).Z^13) (h.stats.n hj) (fun _ => Sift.Format.sp _)
    (fun _ => Zpower_pos ..) ?_).mono (fun i => Nat.le_trans
      (Zpower_le _ (h.widthZ i (hd i)) (Nat.le_refl _)) ((a i).power (by decide)))
  intro J g f b hf hb hu
  refine Writes.byCell ((h.codec hj hd).size.pull hf) (fun _ => Zpower_pos ..) ?_
  intro K r w c hw hc _
  have hh := hf.trans hw
  exact (h.pull hh).request (u.pull hh) (hj.pull hh) (fun _ => Nat.le_of_lt_succ (hi _))
    (hb.pull hw) (fun _ => hu _) hc

theorem Seeded.replies (h : Seeded e a p s) (u : ItemData e a l)
    (hj : Know e j) (hi : ∀ i, j i<(p i).depth) :
    Writes e (fun i => ((p i).shape (j i)).size*(p i).codes (j i))
      (fun i => pack ((p i).codes (j i)) (fun c b =>
        ((p i).reply (fun k => bit ((l i).find (p i) (s i) (j i) k)) (j i) c b : Int)))
      (fun i => (a i).Z^26) (fun i => 8*(a i).Z) := by
  have hd i := Nat.le_of_lt (hi i)
  refine (Prints.grid (t:=fun i => (a i).Z^11) (h.codec hj hd).size
    (fun _ => Nat.mul_pos (Meet.Shape.zp _) (Sift.Format.sp _))
    (fun _ => Zpower_pos ..) ?_).mono ?_
  · intro J g f c hf hc _
    refine Writes.byCell ((h.codeCount hj hd).pull hf) (fun _ => Zpower_pos ..) ?_
    intro K r w b hw hb hu
    have hh := hf.trans hw
    exact Writes.single (h.room.pull hh) ((h.pull hh).reply (u.pull hh) (hj.pull hh)
      (fun _ => Nat.le_of_lt_succ (hi _)) (hc.pull hw) hb hu)
  intro i
  exact Zpower_le _ (Zpower_le _ (by rw [←h.zeq]; exact Meet.Shape.descriptor (hd i))
    (by rw [←h.zeq]; exact Meet.Shape.sent (hd i))) (Nat.le_refl _)

theorem Seeded.content (h : Seeded e a p s) (u : ItemData e a l)
    (hj : Know e j) (hi : ∀ i, j i<(p i).depth) :
    Writes e (fun i => (p i).part (j i)) (fun i => (p i).content (l i) (s i) (j i))
      (fun i => (a i).Z^26) (fun i => 8*(a i).Z) := by
  refine (((h.stage hj hi).table).mono ?_).join
    ((h.answers hj hi).join ((h.requests u hj hi).join (h.replies u hj hi)))
  intro i
  have ht := Meet.Shape.tab (hi i)
  rw [h.zeq] at ht
  exact Nat.le_trans (Zpower_le _ ht (Nat.le_refl _)) ((a i).power (by decide))

theorem Seeded.layers (h : Seeded e a p s) (u : ItemData e a l) :
    Writes e (fun i => (p i).layers)
      (fun i => Ladder.assemble (p i).depth (p i).part ((p i).content (l i) (s i)))
      (fun i => (a i).Z^28) (fun i => 8*(a i).Z) := by
  have hv : Pieces e (fun i => (p i).depth) (fun i => (p i).part)
      (fun i => (p i).content (l i) (s i)) (fun i _ => (a i).Z^26)
      (fun i => 8*(a i).Z) :=
    fun _ _ _ _ hf hj hi => (h.pull hf).content (u.pull hf) hj hi
  apply (hv.assemble h.stats.depth).mono
  intro i
  rw [total_const, Nat.add_comm, ←Nat.mul_succ]
  exact LocalStep _ (d:=26) (Nat.le_of_lt (h.depthZ i))

end RangeMode.AG
