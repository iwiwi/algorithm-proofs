module
public import Planar.SSwitchRows

@[expose] public section

noncomputable section
namespace Planar.SCPU
open Cell QCircuit Credit QPiece
open scoped Classical

namespace Deck
variable (d : Deck) (p : d.Row → Prop) (j : d.C.I)
def tally := d.rows.index.count p
def area := d.C.len+d.C.dimension
def patchSize := d.C.len+d.tally p
def chosenAt :=
  ((d.a j).ports.xs.filter (fun x => decide (p ⟨j,x⟩))).map Subtype.val
def reportAt := seq (fun x => nat ((d.a j).v x)) (d.chosenAt p j)
def batch := sparse d.tag (d.reportAt p) d.children

theorem contains (x) : x ∈ d.chosenAt p j ↔ d.claim p j x := by
  simp only [chosenAt,List.mem_map,List.mem_filter,decide_eq_true_eq,claim]
  exact ⟨fun ⟨y,⟨_,u⟩,e⟩ => e ▸ ⟨_,u⟩,fun ⟨h,u⟩ => ⟨⟨x,h⟩,⟨(d.a j).ports.full _,u⟩,rfl⟩⟩

theorem size_of : d.children.length + total (fun i => (d.chosenAt p i).length) d.children =
    d.patchSize p := by
  rw [patchSize,d.perm.length_eq,d.C.idx.length,tally,←Index.len,Index.select,Dict.order]
  change _ = _ + ((d.children.flatMap d.strand).filter _).length
  rw [List.filter_flatMap,RTrace.flatten_len]
  refine congrArg (_+·) (total_congr _ _ _ ?_)
  intro i _
  rw [chosenAt,List.length_map,strand,List.filter_map,List.length_map]
  rfl

theorem widths : (d.strand j).length = (d.a j).marks.length := by
  simp [strand,Atlas.ports]

theorem on_list : j ∈ d.children := d.perm.mem_iff.mpr (d.C.idx.all j)
theorem no_repeat : d.children.Nodup := d.perm.nodup_iff.mpr d.C.idx.unique
theorem total_rows : d.children.length + total (fun i => (d.a i).marks.length) d.children =
    d.area := by simpa only [widths,area] using d.costs

end Deck

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {d : I → Deck}
  {p : ∀ i, (d i).Row → Prop} {j : ∀ i, (d i).C.I} {s : ∀ i, (d i).V}
  {x : ∀ i, (d i).Row} {v : ∀ i, (d i).C.V (j i)}

abbrev Tag (G : Ctx I) (d : I → Deck) (j : ∀ i, (d i).C.I) :=
  G.Idx (fun i => (d i).tag (j i))
abbrev Badges (G : Ctx I) (d : I → Deck) (p : ∀ i, (d i).Row → Prop) :=
  G.Inspect (A:=fun i => (d i).Row) (fun i => (d i).rows) p

theorem Family.printed (a : G.Family d) (m : G.Tag d j) :
    G.Printed (fun i => (d i).child (j i)) :=
  let u := a.member (j:=j) (Access.refl _) m
  ⟨u.1,u.2⟩

theorem Family.layout (a : G.Family d) :
    G.Paid (fun i => (d i).layout) (fun i => (d i).area) :=
  (a.all.build (fun i j => ((d i).child j).binder) (fun i j => ((d i).a j).marks.length)
    ((a.pull a.all.access).printed (j:=Item.x) a.all.code).binder).le
      (fun i => Nat.le_of_eq (d i).total_rows)

theorem Family.recordAt (a : G.Family d) (h : G.Badges d p) (m : G.Tag d j) :
    G.Paid (fun i => (d i).reportAt (p i) (j i))
      (fun i => ((d i).strand (j i)).length) := by
  have y := a.printed m
  let t i := ((d i).a (j i)).ports
  let V i := {x // ((d i).C.child (j i)).active x}
  have z : G.Domain (A:=V) t :=
    ⟨y.window.survey.name.map (fun _ => Subtype.val),
      y.plain.same (fun i => (Atlas.ports_seq _).symm)⟩
  let q i (x : V i) := p i ⟨j i,x⟩
  have w : (G.each t).Check (fun r => q r.i r.x) := by
    apply h (x:=fun r : Item (A:=V) (fun i => (t i).xs) => ⟨j r.i,r.x⟩) z.access
    exact ((Idx.pull m z.access).coupled z.code).same (fun r => ((d r.i).key_at ..).symm)
  exact ((z.keep (fun i x => decide (q i x)) w.bool).le (t:=fun i => ((d i).strand (j i)).length)
    (by simp [Deck.strand,t])).same (fun i => by rw [Deck.reportAt,Deck.chosenAt,seq_map];rfl)

theorem Family.batch (a : G.Family d) (h : G.Badges d p) :
    G.Paid (fun i => (d i).batch (p i)) (fun i => (d i).area) :=
  (a.all.build (fun i => (d i).reportAt (p i)) (fun i j => ((d i).strand j).length)
    ((a.pull a.all.access).recordAt (h.pull a.all.access) (j:=Item.x) a.all.code)).le
      (fun i => Nat.le_of_eq (d i).costs)

theorem Family.chosenAt (a : G.Family d) (h : G.Fast (fun i => (d i).batch (p i)))
    (m : G.Tag d j) :
    G.Roster (A:=fun i => (d i).C.V (j i)) (fun i => ((d i).a (j i)).v)
      (fun i => (d i).chosenAt (p i) (j i)) :=
  ⟨(a.printed m).window.survey.name,(h.get m).same
    (fun i => sparse.entry (d i).inj ((d i).on_list _) _)⟩

end Ctx
end Planar.SCPU
