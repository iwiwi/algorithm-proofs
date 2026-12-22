module
public import Planar.SWriteRows

@[expose] public section

namespace Planar.SCPU.Deck
open Cell QPiece QCircuit Credit
open scoped Classical
variable (d : Deck) (X : List d.V) (i : d.C.I)

def routed (x : d.V) := decide (d.tag (d.loc x) = d.tag i)
noncomputable def extra (x : d.V) : Option (d.C.V i) :=
  if h : d.loc x = i then some (show ∃ y, d.link i y = x by rw [←h];exact d.hit x).choose
  else none
noncomputable def extras := X.filterMap (d.extra i)

theorem extra_at {x : d.V} (h : d.loc x = i) : ∃ y, d.extra i x = some y ∧ d.link i y = x := by
  rw [extra,dite_eq_left h]
  have t : ∃ y, d.link i y = x := by rw [←h];exact d.hit x
  exact ⟨_,rfl,t.choose_spec⟩

theorem extra_iff (x : d.V) (y : d.C.V i) :
    d.extra i x = some y ↔ d.link i y = x ∧ d.loc x = i := by
  by_cases h : d.loc x = i
  · obtain ⟨v,e,z⟩ := d.extra_at _ h
    rw [e];simp only [Option.some.injEq]
    exact ⟨fun b => ⟨b ▸ z,h⟩,fun b => (d.C.atChild i).unique _ _ (z.trans b.1.symm)⟩
  · simp [extra,h]

theorem has_extra (x : d.C.V i) :
    x ∈ d.extras X i ↔ d.link i x ∈ X ∧ d.loc (d.link i x) = i := by
  simp only [extras,List.mem_filterMap,d.extra_iff]
  constructor
  · rintro ⟨v,h,rfl,s⟩;exact ⟨h,s⟩
  · rintro ⟨h,s⟩;exact ⟨_,h,rfl,s⟩

theorem short : (d.extras X i).length ≤ X.length := List.length_filterMap_le ..

theorem print_extra : seq (fun y => nat ((d.a i).v y)) (d.extras X i) =
    seq (fun x => nat (d.b.a.v x)) (X.filter (d.routed i)) := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    change seq _ ((x::X).filterMap _) = _
    rw [List.filterMap_cons,List.filter_cons]
    by_cases h : d.loc x = i
    · obtain ⟨v,e,z⟩ := d.extra_at _ h
      rw [e,ite_eq_left (by simp [routed,h])]
      simp only [Cell.cons];rw [d.names]
      rw [show (d.C.atChild i).v v = x from z];exact congrArg _ ih
    · have n : d.tag (d.loc x) ≠ d.tag i := fun e => h (d.inj _ _ e)
      rw [ite_eq_right (by simp [routed,n]),show d.extra i x = none by simp [extra,h]]
      exact ih

def want (x : d.V) := x ∈ X
def request := X.map d.loc
noncomputable def messages := sparse d.tag (fun j => (d.child j).fringe (d.extras X j)) (d.request X)

theorem received : Trie.get (d.messages X) (d.tag i) = (d.child i).fringe (d.extras X i) := by
  rw [messages,sparse.read d.inj];split
  · rfl
  · rename_i h
    have e : d.extras X i = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v m;obtain ⟨z,q⟩ := (d.has_extra _ _ _).mp m
      exact h (List.mem_map.mpr ⟨_,z,q⟩)
    rw [e];rfl

noncomputable def crop : Crop d (d.want X) (d.C.visible (d.want X)) where
  ids := d.children
  rows i := (d.a i).marks
  extra := d.extras X
  has i x := by
    rw [List.mem_append, (d.a i).active, d.has_extra]
    unfold Division.targets
    rw [d.C.all_visible]
    simp only [and_self,Division.showAt,want]
    constructor
    · exact fun u => u.imp_right And.left
    · intro u
      by_cases m : (d.C.child i).active x
      · exact .inl m
      have h := u.resolve_left m
      obtain ⟨v,e⟩ := d.hit (d.link i x)
      exact .inr ⟨h,(d.C.exclusive i x m e.symm).symm⟩
  marks i x := ((d.a i).active x).mp
  listed i _ _ := d.perm.mem_iff.mpr (d.C.idx.all _)

theorem work : (d.crop X).work = d.C.len + d.C.dimension := by
  change d.children.length + total (fun i => (d.a i).marks.length) d.children = _
  rw [d.perm.length_eq,d.C.idx.length,total_perm d.perm]
  exact congrArg (_+·) (total_congr _ _ _ (fun i _ =>
    ((d.C.child i).G.vertices.count_list (d.a i).unique (d.a i).active).symm))

theorem cap : (d.namesAt (d.want X)).length ≤ X.length + d.C.dimension := by
  apply Nat.le_trans (d.length_names _)
  exact Nat.add_le_add_right (d.b.p.G.vertices.cover (fun _ h => h)) _

end Planar.SCPU.Deck
