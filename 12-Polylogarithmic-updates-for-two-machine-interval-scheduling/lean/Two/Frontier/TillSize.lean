module
public import Two.Frontier.Till

@[expose] public section
namespace Two
open Keys Duo Lamp Change

def Site.Spread (P : Int) (s t : Site) :=
  Book.Spread P ⟨s.edge.data,t.edge.data⟩ ∧
  Grows P ⟨s.edge.other,t.edge.other⟩ ∧ Grows P ⟨s.base.onSet,t.base.onSet⟩ ∧
  Marks.Spread P ⟨s.base.seen,t.base.seen⟩ ∧ Marks.Spread P ⟨s.exposed,t.exposed⟩

def BookGrowth (s t : Book) := (Machine.BookDelta ⟨s,t⟩).weight

theorem book_change {P : Int} {s t : Book} (h : Book.Spread P ⟨s,t⟩) :
    BookGrowth s t+s.weight = t.weight := by
  have e := h.1.rise
  have f := h.2.1.rise
  have g := h.2.2.rise
  rw [←h.1.diff] at e
  rw [←h.2.1.diff] at f
  rw [←h.2.2.diff] at g
  simp only [BookGrowth,Machine.BookDelta,Book.weight,map] at *
  omega

theorem grow_size {P : Int} {s t : Keys} (h : Grows P ⟨s,t⟩) :
    (t.diff s).size+s.size=t.size := by
  have n := h.rise
  rw [←h.diff] at n
  exact (Nat.add_comm ..).trans n

namespace Station

variable {P : Int} {b : Bool} {s t : Station} {q : Toll}
def news (s t : Station) :=
  BookGrowth s.level t.level + (t.other.diff s.other).size + (t.site.sent.diff s.site.sent).size +
  (t.active.diff s.active).size + BookGrowth s.raw.pure t.raw.pure +
  BookGrowth s.marks.pure t.marks.pure

theorem Step.grows (hp : 0 < P) (z : Step P b s t q) : s.site.Spread P t.site := by
  have n := z.notice hp
  have d := z.raised hp
  exact ⟨n.book,n.kw,d.onSet,d.seen,n.signs⟩

theorem Step.edits (hp : 0 < P) (z : Step P b s t q) : s.news t + s.size = t.size := by
  obtain ⟨i,h,k,v,w⟩ := z.grows hp
  have a : BookGrowth s.level t.level+s.level.weight=t.level.weight := book_change i
  have a' : (t.other.diff s.other).size+s.other.size=t.other.size := grow_size h
  have f : (t.site.sent.diff s.site.sent).size+s.site.sent.size=t.site.sent.size :=
    grow_size (z.notice hp).sent
  have b' : (t.active.diff s.active).size+s.active.size=t.active.size := grow_size k
  have c : BookGrowth s.raw.pure t.raw.pure+s.raw.total=t.raw.total :=
    book_change (P:=P) (s:=s.raw.pure) (t:=t.raw.pure) v
  have d : BookGrowth s.marks.pure t.marks.pure+s.marks.total=t.marks.total :=
    book_change (P:=P) (s:=s.marks.pure) (t:=t.marks.pure) w
  unfold news size
  omega

theorem Step.summary (hp : 0 < P) (z : Step P b s t q) :
    planCost P b s t q+s.news t ≤ total P b s t q ∧
    total P b s t q+s.reserve P b = t.reserve P b+100000*q.coin := by
  have := (z.quote hp).rate
  have := z.edits hp
  simp only [total,reserve]
  omega

theorem Step.volume (hp : 0 < P) (z : Step P b s t q) :
    (events P b s t q).changed.size + (broken P s t q).weight + s.news t + 1 ≤
      total P b s t q := by
  have t := (z.summary hp).1
  have v : 0 < q.coin := Nat.succ_pos _
  unfold planCost at t
  omega

theorem Step.bounds (hp : 0 < P) (z : Step P b s t q) :
    let fee := total P b s t q
    chargeLink P s t q ≤ fee ∧ chargeSigns P s t q ≤ fee ∧ chargeRoad P s t q ≤ fee ∧
    chargeWindow P b s t q ≤ fee ∧ chargeAct P s t q ≤ fee ∧ chargeChange P s t q ≤ fee ∧
    s.news t ≤ fee ∧ 1 ≤ fee := by
  have := (z.summary hp).1
  have v : 0 < q.coin := Nat.succ_pos _
  unfold planCost at this
  omega

end Station
end Two
