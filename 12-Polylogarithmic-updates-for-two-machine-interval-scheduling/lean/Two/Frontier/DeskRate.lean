module
public import Two.Frontier.Desk

@[expose] public section
namespace Two
open Keys Duo Agenda

theorem Ribbon.Valid.atEnd {P : Int} {H h j m : Nat} {d : Agenda} {x : Ribbon} {b : Bool}
    (p : Large H) (_u : d.Valid H) (w : x.Valid P H h j d) (l : h ≤ H) (y : 1 < d.len)
    (e : x.width d.len ≤ m) :
    (x.last d).book.weight+(x.last d).sent.size ≤ amp H 16 0 (group H (layer j b) m) := by
  have g := w.small p l (by omega)
  simp only [resource] at g
  exact Nat.le_trans g (Nat.le_trans (amp_mono H 12 0 (group_grow H j e))
    (p.raise (show 12≤16 by decide) (Nat.le_refl _) _))

namespace Transition

variable {P : Int} {b : Bool} {d e : Agenda} {H h j n a i : Nat} {t : Transition}

theorem Prepared.incoming (w : t.Prepared P b H h j d e a n) :
    let l := t.newL.face (t.keep+1)
    let r := t.newR.face (t.keep+1)
    let m := t.bill P b H (layer j b) d a
    (l.book.weight+l.sent.size ≤ m) ∧ (r.book.weight+r.sent.size ≤ m) := by
  have l := Nat.le_trans (Nat.le_succ _) w.old.len
  have v : 1 < e.len := by rw [w.next.len]; exact Nat.succ_lt_succ w.next.start
  have c := opening P b H (layer j b) d a t
  have left := w.left.atEnd (b:=b) w.old.large w.next.live l v (Nat.le_trans (Nat.le_add_right ..) w.factors)
  have right := w.right.atEnd (b:=b) w.old.large w.next.live l v (Nat.le_trans (Nat.le_add_left ..) w.factors)
  rw [Ribbon.last,w.next.len] at left right
  exact ⟨Nat.le_trans left c,Nat.le_trans right c⟩

theorem Prepared.prepayment (w : t.Prepared P b H h j d e a n)
    (r : 0<t.volume d a) (v : t.finalMarks P b) :
    (t.sites P b t.keep).shadow.size ≤ t.bill P b H (layer j b) d a := by
  have u := (w.advance (fun _ => v)).1
  have h := (u.closedAt w.next.start (by rw [w.next.len]; exact Nat.le_succ _)).shadow
  rw [send,ite_eq_right (Nat.ne_of_gt r)] at h
  have c : e.after (t.update P b d a).width t.keep ≤ t.volume d a := by
    change e.after (d.renew t.prior.width t.keep a) t.keep ≤ _
    rw [w.next.added _ _ (Nat.le_refl _)]
    exact Nat.le_refl _
  have k : (t.sites P b t.keep).shadow.size ≤ amp H 8 0 (group H (layer j b) (t.volume d a))+21 :=
    h.prev c
  apply Nat.le_trans _ (opening ..)
  have p := w.old.large
  have := p.boost 8 0 (group H (layer j b) (t.volume d a))
  have := p.raise (show 9 ≤ 16 by decide) (show 0 ≤ 0 by decide) (group H (layer j b) (t.volume d a))
  have := p.one 8 0 (Nat.le_trans r (p.groupMin (layer j b) _))
  simp only [Nat.reduceAdd] at *
  omega

theorem feeParts {s t : Station} {q : Toll} (hp : 0<P) (f : Station.Step P b s t q) :
    (Station.broken P s t q).mid.size ≤ Station.total P b s t q ∧
    (t.level.watched.diff s.level.watched).size ≤ Station.total P b s t q := by
  have k : (t.level.watched.diff s.level.watched).size ≤ BookGrowth s.level t.level := by
    apply Nat.le_trans _ (Machine.BookDelta (Change.mk s.level t.level)).all_le
    apply card_mono
    intro z r
    simp only [Book.all,Book.watched,Machine.BookDelta,mem_union,mem_diff] at *
    grind
  have u := f.volume hp
  simp only [Station.news,BookGrowth,Machine.BookDelta,Book.weight] at u k
  omega

theorem Prepared.parts (w : t.Prepared P b H h j d e a n)
    (r : 0<t.volume d a) (s : 1 ≤ i) (u : i ≤ t.keep) :
    (t.erasure P i).mid.size ≤ t.bill P b H (layer j b) d a ∧
    ((t.mid P i).diff (t.prior.mids i)).size ≤ t.bill P b H (layer j b) d a := by
  have g := feeParts w.old.pos (w.step s u)
  rw [←whereAt P b s (Nat.le_succ_of_le u)]
  exact ⟨Nat.le_trans g.1 (w.localFee r s u),Nat.le_trans g.2 (w.localFee r s u)⟩

end Transition
end Two
