module
public import Planar.SLeast

@[expose] public section

noncomputable section
namespace Planar.SCPU
open Cell QCircuit QCircuit.Layout QPiece Credit QQuota
open scoped Classical

namespace Deck
variable (d : Deck) (q : d.Row → Prop) (s : d.V) (x : d.Row)

abbrev closed := Division.noneShown d.b.p
abbrev A := d.C.union d.closed
abbrev cost := d.table d.closed

def quote (s : d.V) (x y : d.Row) :=
  d.b.cost s (d.atV y) + d.price x.1 (d.atV y) (d.atV x)
def direct (q : d.Row → Prop) (s : d.V) (x : d.Row) :=
  Minimum.selected d.ceiling (fun y => q y ∧ y.1 = x.1) (d.quote s x) d.rows.xs

theorem edge (w : d.plain s) (e : d.C.Link) :
    d.b.cost s (d.atV (d.C.dst e)) ≤ d.b.cost s (d.atV (d.C.src e)) + d.cost e :=
  d.C.link_cover.edge (w:=d.cost) (s:=s) (δ:=d.b.cost s)
    (fun i => d.exact d.closed w (d.C.shown i)) e

theorem within {x y : d.Row} (w : d.plain s) (same : y.1 = x.1) :
    d.b.cost s (d.atV x) ≤ d.quote s x y := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  change j = i at same
  subst j
  let e : d.C.Link := ⟨i,y.val,x.val,.inl y.property,.inl x.property⟩
  change _ ≤ _ + d.price i (d.link i y.val) (d.link i x.val)
  rw [d.local_price]
  exact d.edge _ w e

theorem direct_ok (w : d.plain s) : d.b.cost s (d.atV x) ≤ d.direct q s x := by
  unfold direct Minimum.selected
  have k : d.b.cost s (d.atV x) ≤ d.ceiling := d.b.maxPrice _ d.bd _ _
  apply Minimum.limit k
  intro y _
  split
  · rename_i h;exact d.within _ w h.2
  exact k

theorem direct_at (e : d.C.Link) (m : q (d.C.src e)) :
    d.direct q s (d.C.dst e) ≤ d.b.cost s (d.atV (d.C.src e)) + d.cost e := by
  unfold direct Minimum.selected
  apply Nat.le_trans (Minimum.below _ _ (d.rows.full (d.C.src e)))
  dsimp only
  rw [ite_eq_left (show q (d.C.src e) ∧ (d.C.src e).fst = (d.C.dst e).fst from ⟨m,rfl⟩)]
  change _ + d.price e.i (d.link e.i e.x) (d.link e.i e.y) ≤ _
  rw [d.local_price]
  exact Nat.le_refl _

end Deck

namespace Shore
variable (a : Shore) (u : a.U) (p : a.R → Prop) (x : a.R) (v : a.V)

def shared (p : a.R → Prop) (v : a.V) := ∃ y, p y ∧ a.addr y = v
def warm (x : a.R) := p x ∨ (a.shared p (a.addr x) ∧ ¬a.covered u x)
def cold (x : a.R) := ¬a.shared p (a.addr x) ∧ ¬a.covered u x
def unknown (v : a.V) := ∃ x, a.addr x = v ∧ a.cold u p x
def targets := a.ix.select (a.cold u p)
def groupAt (v : a.V) := a.targets u p |>.filter (fun y => decide (a.addr y = v))
def count := a.ix.count (a.cold u p)
def vertices := a.d.b.p.G.vertices.select (a.unknown u p)

theorem uniform {x y : a.R} (h : a.addr x = a.addr y) : a.covered u x ↔ a.covered u y := by
  have e : a.keyAt u x = a.keyAt u y := congrArg (a.label u) h
  unfold covered heavy Dict.load via
  rw [a.site_eq u x,a.site_eq u y,e,h]

theorem cold_eq {x y : a.R} (h : a.addr x = a.addr y) : a.cold u p x ↔ a.cold u p y := by
  rw [cold,cold,h,a.uniform u h]

theorem chosen : a.unknown u p (a.addr x) ↔ a.cold u p x :=
  ⟨fun ⟨_,h,t⟩ => (a.cold_eq u p h).mp t,fun h => ⟨_,rfl,h⟩⟩

theorem visible (h : a.unknown u p v) : a.d.plain v := by
  obtain ⟨x,rfl,_⟩ := h;exact a.shown x

theorem on (h : p x) : a.warm u p x := .inl h

theorem available (h : a.warm u p x) : a.shared p (a.addr x) :=
  h.elim (fun k => ⟨_,k,rfl⟩) And.left

theorem classified (h : ¬a.unknown u p (a.addr x)) : a.warm u p x ∨ a.covered u x := by
  by_cases k : a.covered u x
  · exact .inr k
  · exact .inl (.inr ⟨Classical.byContradiction fun no => h ⟨_,rfl,no,k⟩,k⟩)

theorem extra (h : a.warm u p x) (k : ¬p x) : a.need u p x := ⟨k,(h.resolve_left k).2⟩
theorem frozen (h : a.cold u p x) : a.need u p x := ⟨fun r => h.1 ⟨x,r,rfl⟩,h.2⟩
theorem cost : a.count u p ≤ a.ix.count (a.need u p) :=
  a.ix.count_le (fun _ => a.frozen _ _ _)
theorem length_targets : (a.targets u p).length = a.count u p := a.ix.len _
theorem group_iff : x ∈ a.groupAt u p v ↔ a.cold u p x ∧ a.addr x = v := by
  simp [groupAt,targets,Index.mem]

theorem cap_vertices : (a.vertices u p).length ≤ a.count u p := by
  rw [vertices,Index.len,←length_targets]
  apply Nat.le_trans _ (Nat.le_of_eq (List.length_map (f:=a.addr) (as:=a.targets u p)))
  apply Index.cover
  rintro _ ⟨x,rfl,t⟩
  exact List.mem_map.mpr ⟨x,(a.ix.mem _ _).mpr t,rfl⟩

end Shore
end Planar.SCPU
