module
public import Reach.RoundInput

@[expose] public section

/-! The length of the deduplicated incidence bucket is the true exit degree, even in the presence of repeated dart records. -/
namespace Reach.Bracket
open Flux Tape Thirds Pairs Alg
variable {V E : Type} {p : Ends V E} {r : Dart E → Dart E} {u : E → Nat} {v : V → Nat}
  {j : Dart E → Nat} {S : Foil.Sheet} {T : Foil.Tags} {L : List E} {U : List V}
  {B C : V → VertexTree V} {N M : Tree Nat} {x y z : V} {e b : E} {m : PredV E} {k i n : Nat}
variable [DecidableEq V]
namespace Stage
variable (s : Stage p r u v j S T L B N k)
include s

theorem leaving (t : e ∈ exits p L B x) :
    (partId v N x,u e) ∈ binders (arcs S T N) := by
  obtain ⟨h,l⟩ := (star_mem _ _ _ _).mp t
  rcases l with l|l
  · rw [(s.key.ids _ _).mpr (show rep B x = rep B (p e).1 from l)]
    exact List.mem_map.mpr ⟨_,s.pushed h (.inl rfl),rfl⟩
  rw [(s.key.ids _ _).mpr (show rep B x = rep B (p e).2 from l)]
  exact List.mem_map.mpr ⟨_,s.pushed h (.inr rfl),rfl⟩

theorem binder_iff : (partId v N x,i) ∈ binders (arcs S T N) ↔
    i ∈ (exits p L B x).map u := by
  constructor
  · intro h
    obtain ⟨a,t,g⟩ := List.mem_map.mp h
    obtain ⟨e,y,z,l,m,rfl⟩ := s.origin t
    have eq := (s.key.ids y x).mp (congrArg Prod.fst g)
    refine List.mem_map.mpr ⟨e,(star_mem _ _ _ _).mpr ⟨l,?_⟩,congrArg Prod.snd g⟩
    rcases m with m|m <;> simp [meets,qends,relabel,m,eq]
  rintro h
  obtain ⟨e,l,rfl⟩ := List.mem_map.mp h
  exact s.leaving l

theorem count (x : V) :
    (uniques ((group (binders (arcs S T N))).bucket (partId v N x))).length =
      qdeg p L B (rep B x) := by
  let q := uniques ((group (binders (arcs S T N))).bucket (partId v N x))
  have b (i) : i ∈ q ↔ i ∈ (exits p L B x).map u := by
    unfold q; rw [unique_mem,bucket_mem,s.binder_iff]
  have h := map_nd (j:=u) (exits_nd (p:=p) (B:=B) (x:=x) s.nodup)
    (fun _ _ _ _ e => s.table.edge e)
  change q.length = (exits p L B x).length
  rw [←List.length_map (f:=u)]
  exact Nat.le_antisymm (RingCode.list_le (unique_nodup _) (fun _ m => (b _).mp m))
    (RingCode.list_le h (fun _ m => (b _).mpr m))

theorem size_at (t : e ∈ live p L B) (a : joins p e x y) :
    size (sizes (arcs S T N)) (partId v N x) = qdeg p L B (rep B x) := by
  have h : partId v N x ∈ keys (binders (arcs S T N)) :=
    mem_keys.mpr ⟨u e,List.mem_map.mpr ⟨_,s.pushed t a,rfl⟩⟩
  rw [size,sizes,batch_get _ h,Option.getD_some,s.count]

end Stage

end Reach.Bracket
