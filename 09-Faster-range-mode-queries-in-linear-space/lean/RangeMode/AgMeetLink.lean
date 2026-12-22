module

public import RangeMode.AgMeetStride

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin
variable {I : Type} {e : Env I} {p : I → Meet.Shape}
  {j n : I → Nat} {a b : I → Mem}

theorem MeetStats.joint (h : MeetStats e p) (ha : Reader e a) (hb : Reader e b)
    (hj : Know e j) (hi : ∀ i, j i<(p i).depth) :
    Reply e (fun i => (p i).stage (j i)) (fun i => (p i).joint (a i) (b i) (j i)) := by
  have hz := h.cells hj hi
  have he := fun i => Nat.le_of_lt (hi i)
  have hw := h.blockSize hj he
  have hl : Reader e (fun i => (p i).requestAt (a i) (j i)) := (ha.move hz).move hw
  have hr : Reader e (fun i => (p i).replyAt (b i) (j i)) := ((hb.move hz).move hw).move hw
  refine ⟨?_⟩
  intro J g f k c hf hk hc hu
  have hg := h.room.pull hf
  have hs := (h.size hj he).pull hf
  have hy := (h.codes hj he).pull hf
  have hx := ((hl.pull hf).move (hk.addr.mul hs hg)).nat hc
  apply (((hr.pull hf).move (hc.addr.mul hy hg)).nat hx).congr
  intro i
  simp only [Sift.Pass.read,Meet.Shape.joint,view,pack,Meet.Shape.stage]
  have hp : c i<((p (f i)).shape (j (f i))).size := hu i
  have hu' := Digits.pair_fst hp (k i)
  have hv' := Digits.pair_snd hp (k i)
  unfold Digits.pair at hu' hv'
  rw [hu',hv']

theorem MeetStats.link (h : MeetStats e p) (ha : Reader e a) (hb : Reader e b)
    (hj : Know e j) (hi : ∀ i, j i<(p i).depth) :
    Link e (fun i => (p i).stage (j i))
      (fun i => ((p i).wires (a i) (b i)).tab (j i))
      (fun i => ((p i).wires (a i) (b i)).left (j i))
      (fun i => ((p i).wires (a i) (b i)).right (j i)) := by
  have hx := ha.atIndex h.depth hj
  have hy := hb.atIndex h.depth hj
  have he := fun i => Nat.le_of_lt (hi i)
  have hk := h.succ hj hi
  exact ⟨h.room,h.size hj he,h.size hk hi,h.replies hj he,h.blank hk hi,
    hx,(hx.move (h.cells hj hi)).reply h.room (h.size hj he),h.joint hx hy hj hi⟩

theorem MeetStats.sifter (h : MeetStats e p) (ha : Reader e a) (hb : Reader e b)
    (hl : Know e (fun i => (p i).layers)) :
    Sifter e (fun i => (p i).circuit) (fun i => (p i).wires (a i) (b i)) :=
  ⟨h.room,h.depth,h.depthFit,ha.view hl,h.a h.depth (fun _ => Nat.le_refl _),
    h.width h.depth (fun _ => Nat.le_refl _),h.little (fun i => (p i).sizeP),
    fun hf hj _ => ⟨(h.pull hf).n hj,(h.pull hf).little (fun _ => Meet.Shape.num _ _)⟩,
    fun hf => (h.pull hf).link (ha.pull hf) (hb.pull hf)⟩

theorem MeetStats.keys (h : MeetStats e p) (ha : Reader e a)
    (hl : Know e (fun i => (p i).layers)) :
    Instant e (fun i => (p i).keyAt (a i)) :=
  ⟨fun hf hx => (((ha.view hl).move h.last).pull hf).nat hx⟩

end RangeMode.AG
