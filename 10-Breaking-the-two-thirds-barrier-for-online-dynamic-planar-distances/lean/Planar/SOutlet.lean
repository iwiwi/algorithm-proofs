module
public import Planar.SRecovery

@[expose] public section

noncomputable section
namespace Planar.SCPU
open Cell QCircuit QCircuit.Layout QPiece QFast Credit
open scoped Classical

namespace Deck
variable (d : Deck)
abbrev pointKey (x : d.Row) := d.b.a.v (d.atV x)
def anchor (x : d.Row) := d.rows.delegate d.pointKey x
def eachVertex := d.rows.samples d.pointKey
theorem key_same {x y : d.Row} : d.pointKey x = d.pointKey y ↔ d.atV x = d.atV y :=
  ⟨d.b.a.inj _ _,congrArg _⟩
theorem anchor_eq (x : d.Row) : d.atV (d.anchor x) = d.atV x :=
  d.key_same.mp (d.rows.rep_eq d.pointKey x)
theorem each_distinct : (d.eachVertex.map d.atV).Nodup := by
  apply Dict.distinct_map (f:=d.b.a.v)
  rw [List.map_map]
  exact d.rows.unique d.pointKey
theorem here (x : d.Row) : d.anchor x ∈ d.eachVertex := d.rows.member d.pointKey x
end Deck

namespace Shore
variable (a : Shore) (u : a.U) (p : a.R → Prop) (x : a.R) (v : a.V)

def core := a.d.eachVertex.filter (fun x => decide (a.cold u p x))
def outlets := (a.core u p).map a.addr
def near := a.d.rows.bin a.d.pointKey (a.d.b.a.v v)
def finder := pair (a.d.rows.grouped a.d.pointKey)
  (seq (fun x => nat (a.d.rows.key x)) a.d.eachVertex)
def roster := pair (nat (a.count u p)) (seq (fun x => nat (a.d.rows.key x)) (a.core u p))

theorem base_iff : x ∈ a.core u p ↔ x ∈ a.d.eachVertex ∧ a.cold u p x := by simp [core]
theorem anchored (h : a.cold u p x) : a.d.anchor x ∈ a.core u p :=
  (a.base_iff ..).mpr ⟨a.d.here _,(a.cold_eq u p (a.d.anchor_eq _)).mpr h⟩

theorem listed : v ∈ a.outlets u p ↔ a.unknown u p v := by
  simp only [outlets,List.mem_map,base_iff,unknown]
  refine ⟨fun ⟨x,m,e⟩ => ⟨x,e,m.2⟩,?_⟩
  rintro ⟨x,rfl,h⟩
  exact ⟨_,(a.base_iff ..).mp (a.anchored u p x h),a.d.anchor_eq x⟩

theorem outlet_seeds (s : a.V) :
    Seeds (a.job u p s) (a.outlets u p) (fun v => some (a.seed u p s v)) := by
  intro v c;rw [←a.seeds, a.active_iff,a.listed]

theorem core_short : (a.core u p).length ≤ a.count u p := by
  rw [←a.length_targets]
  apply le_subset ((a.d.rows.distinct _).filter _)
  intro x t
  exact (a.ix.mem _ _).mpr ((a.base_iff ..).mp t).2

theorem outlets_short : (a.outlets u p).length ≤ a.count u p :=
  (List.length_map _).symm ▸ a.core_short u p

theorem counts : total (fun x => (a.groupAt u p (a.addr x)).length) (a.core u p) =
    a.count u p := by
  have r : (a.outlets u p).Nodup := by
    apply Dict.distinct_map (f:=a.d.b.a.v)
    rw [outlets,List.map_map]
    exact QOrder.nodup_image ((a.d.rows.distinct _).filter _) (by
      intro x s y t h
      have i := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp ((a.base_iff ..).mp s).1).2
      have j := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp ((a.base_iff ..).mp t).1).2
      exact i.symm.trans ((a.d.rows.common a.d.pointKey h).trans j))
  have e := a.ix.bins_mass (a.outlets u p) r (a.cold u p) a.addr
    (fun x v => (a.listed u p _).mpr ⟨_,rfl,v⟩)
  rw [outlets,total_map] at e
  refine Eq.trans (total_congr _ _ _ ?_) e
  intro x _
  exact (a.ix.count_list ((a.ix.distinct _).filter _) (fun y => a.group_iff u p y _)).symm

theorem near_eq (t : a.unknown u p v) : a.near v = a.groupAt u p v := by
  unfold near groupAt targets
  simp only [Dict.bin,Index.select,List.filter_filter]
  apply List.filter_congr
  intro y _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  have eq : a.d.pointKey y = a.d.b.a.v v ↔ a.addr y = v :=
    ⟨a.d.b.a.inj _ _,congrArg _⟩
  rw [eq]
  exact ⟨fun e => ⟨e,(a.chosen ..).mp (e.symm ▸ t)⟩,And.left⟩

end Shore
end Planar.SCPU


noncomputable section
namespace Planar.SCPU
open Cell QCircuit QPiece
open scoped Classical

namespace Shore
variable (a : Shore) (p : a.R → Prop) (v : a.V)

def shares := (a.ix.select p).filter (fun y => decide (a.d.pointKey y = a.d.b.a.v v))
def relay := gather (fun x => nat (a.d.rows.key x)) a.d.pointKey (a.ix.select p)
def speaker (h : a.shared p v) :=
  Choice.first (fun y => a.d.pointKey y = a.d.b.a.v v)
    (L:=a.ix.select p) (by
      obtain ⟨y,t,l⟩ := h
      exact ⟨_,(a.ix.mem _ _).mpr t,congrArg _ l⟩)

theorem relay_eq : Trie.get (a.relay p) (a.d.b.a.v v) =
    seq (fun x => nat (a.d.rows.key x)) (a.shares p v) := get_gather ..

theorem relay_present :
    (!(Trie.get (a.relay p) (a.d.b.a.v v)).nilp) = true ↔ a.shared p v := by
  rw [relay_eq]
  have aux (L : List a.R) :
      (!(seq (fun x => nat (a.d.rows.key x)) L).nilp) = true ↔ L ≠ [] := by
    cases L <;> simp
  rw [aux,shares]
  constructor
  · intro h
    obtain ⟨y,m⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨k,r⟩ := List.mem_filter.mp m
    exact ⟨y,(a.ix.mem _ _).mp k,a.d.b.a.inj _ _ (of_decide_eq_true r)⟩
  · rintro ⟨y,m,e⟩
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨(a.ix.mem _ _).mpr m,
      decide_eq_true (congrArg a.d.b.a.v e)⟩)

theorem speaker_ok (h : a.shared p v) : p (a.speaker p v h) ∧ a.addr (a.speaker p v h) = v := by
  unfold speaker
  exact ⟨(a.ix.mem _ _).mp (Choice.selected ..).1,a.d.b.a.inj _ _ (Choice.selected (fun y => a.d.pointKey y = a.d.b.a.v v) _).2⟩

theorem speaker_key (h : a.shared p v) :
    (Trie.get (a.relay p) (a.d.b.a.v v)).head = nat (a.d.rows.key (a.speaker p v h)) := by
  rw [relay_eq,shares]
  unfold speaker
  refine Eq.trans ?_ (Choice.header _ _ (fun x => nat (a.d.rows.key x)))
  apply congrArg Cell.head
  apply congrArg _
  apply List.filter_congr
  intro y _
  exact Bool.eq_iff_iff.mpr (by simp)

end Shore
end Planar.SCPU
