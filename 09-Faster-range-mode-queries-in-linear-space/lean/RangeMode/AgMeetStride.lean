module

public import RangeMode.AgMeetStats

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe
variable {I : Type} {e : Env I} {p : I → Meet.Shape}
  {j : I → Nat} {z : I → Sift.Pass}

theorem pass_cells (he : Room e) (hp : Addr e (fun i => (z i).p.size))
    (hq : Addr e (fun i => (z i).q.size)) (hr : Addr e (fun i => (z i).replies)) :
    Addr e (fun i => (z i).cells) := by
  have hx : Addr e (fun _ => 4) := he.two.capSum he.two he
  exact he.two.addr.mul (hq.mul (hp.mul (hr.mul (hr.mul hx he) he) he) he) he

theorem MeetStats.blank (h : MeetStats e p) (hj : Know e j) (hi : ∀ i, j i≤(p i).depth) :
    Know e (fun i => ((p i).shape (j i)).code []) :=
  format_blank h.room h.t (h.low hj hi)
    (h.bound (by decide : 5≤64) (fun i => Meet.Shape.descriptor (hi i)))

theorem MeetStats.sent (h : MeetStats e p) (hj : Know e j) (hi : ∀ i, j i≤(p i).depth) :
    Addr e (fun i => ((p i).send (j i)).low) := by
  have he := h.room
  have hm := (he.two.capSum hj he).add (he.two.capProduct hj he) he
  apply ((hm.mul (h.a hj hi).addr he).exp he).congr
  intro i
  dsimp only [Meet.Shape.send,Sift.Format.low]
  rw [Nat.pow_mul,Nat.pow_add,Nat.pow_add]

theorem MeetStats.codes (h : MeetStats e p) (hj : Know e j) (hi : ∀ i, j i≤(p i).depth) :
    Addr e (fun i => (p i).codes (j i)) :=
  h.Z.addr.mul (format_size (p:=fun i => (p i).send (j i))
    h.room (h.a hj hi) h.t (h.sent hj hi)) h.room

theorem MeetStats.replies (h : MeetStats e p) (hj : Know e j) (hi : ∀ i, j i≤(p i).depth) :
    Addr e (fun i => ((p i).stage (j i)).replies) :=
  (h.a hj hi).addr.exp h.room

theorem MeetStats.succ (h : MeetStats e p) (hj : Know e j) (hi : ∀ i, j i<(p i).depth) :
    Know e (fun i => j i+1) :=
  hj.add h.room.one (h.depthFit.le (fun i => Nat.le_succ_of_le (hi i)))

theorem MeetStats.cells (h : MeetStats e p) (hj : Know e j) (hi : ∀ i, j i<(p i).depth) :
    Addr e (fun i => ((p i).stage (j i)).cells) := by
  have hb := fun i => Nat.le_of_lt (hi i)
  exact pass_cells (z:=fun i => (p i).stage (j i)) h.room (h.size hj hb)
    (h.size (h.succ hj hi) hi) (h.replies hj hb)

theorem MeetStats.blockSize (h : MeetStats e p) (hj : Know e j) (hi : ∀ i, j i≤(p i).depth) :
    Addr e (fun i => (p i).width (j i)) :=
  (h.n hj).addr.mul (h.size hj hi) h.room

theorem MeetStats.part (h : MeetStats e p) (hj : Know e j) (hi : ∀ i, j i<(p i).depth) :
    Addr e (fun i => (p i).part (j i)) := by
  have hb := fun i => Nat.le_of_lt (hi i)
  have he := h.room
  have hw := h.blockSize hj hb
  exact (h.cells hj hi).add (hw.add (hw.add
    ((h.size hj hb).mul (h.codes hj hb) he) he) he) he

theorem MeetStats.last (h : MeetStats e p) :
    Addr e (fun i => ((p i).shape (p i).depth).cells) :=
  (h.size h.depth (fun _ => Nat.le_refl _)).mul
    (h.room.one.capSum (h.a h.depth (fun _ => Nat.le_refl _)) h.room) h.room

theorem MeetStats.layers (h : MeetStats e p) :
    Eval e (fun i => (p i).layers) (fun i => (p i).t) := by
  have hh := Addr.sum (u:=fun i => (p i).part) h.room h.depth
    (fun hf hj hi => (h.pull hf).part hj hi)
  have hu : Word e (fun i => (p i).layers) :=
    h.bound (by decide : 17≤64) (fun i =>
      Nat.le_trans (Nat.le_add_right _ _) (p i).words_le)
  have ht : Eval e (fun i => total (p i).depth (p i).part) (fun i => (p i).t) := by
    apply (hh.mono (s:=fun i => (p i).t) (fun i => by
      dsimp only [Meet.Shape.depth]; have := (p i).large; have := (p i).tall; omega)).congr
    intro i
    have hm := hu i; dsimp only [Meet.Shape.layers,Ladder.storage] at hm
    rw [Nat.min_eq_left (by unfold top; omega)]
  exact (h.depth.eval _).add ht hu

end RangeMode.AG
