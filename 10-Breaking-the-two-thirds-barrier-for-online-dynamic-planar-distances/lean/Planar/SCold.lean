module
public import Planar.SRelay

@[expose] public section

noncomputable section
namespace Planar.SCPU
open Cell QCircuit QPiece Credit
open scoped Classical

namespace Shore
variable (a : Shore) (u : a.U) (p : a.R → Prop) (j : a.d.C.I)
def limited := (((a.d.a j).ports.xs).filter (fun x => decide (a.cold u p ⟨j,x⟩))).map Subtype.val
theorem limited_iff (x) : x ∈ a.limited u p j ↔ a.d.C.targets a.d.closed (a.unknown u p) j x := by
  rw [limited,List.mem_map]
  constructor
  · rintro ⟨y,h,rfl⟩
    exact ⟨.inl y.property,(a.chosen u p ⟨j,y⟩).mpr (of_decide_eq_true (List.mem_filter.mp h).2)⟩
  · rintro ⟨h,t⟩
    let y := (⟨x,h.resolve_right (fun q => q)⟩ : {x // (a.d.C.child j).active x})
    exact ⟨y,List.mem_filter.mpr ⟨(a.d.a j).ports.full _,decide_eq_true
      ((a.chosen u p ⟨j,y⟩).mp t)⟩,rfl⟩

def crop : Crop a.d a.d.closed (a.unknown u p) where
  ids := a.d.children
  rows := a.limited u p
  extra := fun _ => []
  has i x := by rw [List.append_nil,a.limited_iff]
  marks i x h := ((a.limited_iff u p i x).mp h).1.resolve_right (fun q => q)
  listed i _ _ := a.d.perm.mem_iff.mpr (a.d.C.idx.all _)

def rosterAt := seq (fun x => nat ((a.d.a j).v x)) (a.limited u p j)
def crops := sparse a.d.tag (a.rosterAt u p) a.d.children
def runSize := a.d.C.len+a.count u p

theorem crop_size : (a.crop u p).work = a.runSize u p := by
  change a.d.children.length + total (fun i => (a.limited u p i).length) a.d.children =
    a.d.C.len + a.count u p
  rw [a.d.perm.length_eq,a.d.C.idx.length,←a.length_targets,targets,Index.select,ix,Dict.order]
  change _ = _ + ((a.d.children.flatMap a.d.strand).filter _).length
  rw [List.filter_flatMap,RTrace.flatten_len]
  refine congrArg (_+·) (total_congr _ _ _ ?_)
  intro i _
  rw [limited,List.length_map,Deck.strand,List.filter_map,List.length_map]
  rfl

end Shore

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {a : I → Shore}
  {u : ∀ i, (a i).U} {p : ∀ i, (a i).R → Prop} {j : ∀ i, (a i).d.C.I}

theorem Promotion.rosterAt (b : G.Promotion a u p)
    (m : G.Idx (fun i => (a i).d.tag (j i))) :
    G.Paid (fun i => (a i).rosterAt (u i) (p i) (j i))
      (fun i => ((a i).d.strand (j i)).length) := by
  have y := b.area.atlas.family.member (j:=j) (Access.refl _) m
  let t i := ((a i).d.a (j i)).ports
  let V i := {x // ((a i).d.C.child (j i)).active x}
  have z : G.Domain (A:=V) t :=
    ⟨y.1.survey.name.map (fun _ => Subtype.val),
      y.2.same (fun i => (Atlas.ports_seq _).symm)⟩
  let q i (x : V i) := (a i).cold (u i) (p i) ⟨j i,x⟩
  have w : (G.each t).Check (fun r => q r.i r.x) := by
    apply b.cold (x:=fun r : Item (A:=V) (fun i => (t i).xs) => ⟨j r.i,r.x⟩) z.access
    exact ((m.pull z.access).coupled z.code).same (fun r => ((a r.i).d.key_at ..).symm)
  exact ((z.keep (fun i x => decide (q i x)) w.bool).le (t:=fun i => ((a i).d.strand (j i)).length)
    (by simp [Deck.strand,t])).same (fun i => by rw [Shore.rosterAt,Shore.limited,seq_map];rfl)

theorem Promotion.crops (b : G.Promotion a u p) :
    G.Paid (fun i => (a i).crops (u i) (p i)) (fun i => (a i).z^9) := by
  have z := b.area.atlas.family.all
  refine (z.build (fun i => (a i).rosterAt (u i) (p i))
    (fun i j => ((a i).d.strand j).length)
    ((b.pull z.access).rosterAt (j:=Item.x) z.code)).weaken ?_
  exact b.area.atlas.bound.shrink (fun i => Nat.le_of_eq (a i).d.costs)

structure Strip (G : Ctx I) (a : I → Shore) (u : ∀ i, (a i).U)
    (p : ∀ i, (a i).R → Prop) : Prop where
  cluster : G.Cluster a u p
  crops : G.Fast (fun i => (a i).crops (u i) (p i))

theorem Strip.pull (b : G.Strip a u p) (h : Access G H f) :
    H.Strip (fun j => a (f j)) (fun j => u (f j)) (fun j => p (f j)) :=
  ⟨b.cluster.pull h,b.crops.pull h⟩

theorem Strip.area (b : G.Strip a u p) : G.Coast a := b.cluster.area

theorem Strip.aisle (b : G.Strip a u p) :
    G.Aisle (d:=fun i => (a i).d) (S:=fun i => (a i).d.closed)
      (A:=fun i => (a i).unknown (u i) (p i)) (fun i => (a i).crop (u i) (p i)) := by
  have y := b.area.atlas.family
  refine ⟨y.all.name,y.code,y.all.list,?_⟩
  intro J H f j h _ n
  refine ⟨(y.member (j:=j) h n).1.closed,((b.crops.pull h).get n).same ?_⟩
  intro i
  let d := (a (f i)).d
  exact sparse.entry d.inj (d.perm.mem_iff.mpr (d.C.idx.all (j i))) _

end Ctx
end Planar.SCPU
