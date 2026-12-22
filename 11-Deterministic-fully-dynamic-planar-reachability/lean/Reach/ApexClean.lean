module
public import Reach.ApexMap

@[expose] public section

/-! Normalize the sheet once, with a unique row per dart identifier, before constructing the tree and its reserve. -/
namespace Reach.Apex
open Wagner
variable {V I : Type} {G H : Rel V} {F : Rel I} {x y z h t : V}
  {A B P : PredV V} {c : V → V} {b : I → PredV V} {i j k : I}
open Alg Process
noncomputable section
variable {g : Source} {x y z n : Nat}

def index (S : Foil.Sheet) := table (S.map (fun t => (t.1,t)))
def fetch (S : Foil.Sheet) (x) := ((index S).get x).getD (0,0,0,0,0,0)
def clean (S : Foil.Sheet) := (uniques (Foil.numbers S)).map (fetch S)

variable {E : Type} {p : Flux.Ends V E} {r : Tape.Dart E → Tape.Dart E} {u : E → Nat} {v : V → Nat}
  {j : Tape.Dart E → Nat} {S : Foil.Sheet}

theorem get_row (t : Foil.Table p r u v j S) {a : Foil.Row} (m : a ∈ S) :
    fetch S a.1 = a := by
  have w : (index S).get a.1 = some a := by
    apply table_unique
    intro b; rw [List.mem_map]
    constructor
    · rintro ⟨c,l,g⟩
      obtain ⟨y,rfl⟩ := (t.rows _).mp l
      obtain ⟨x,rfl⟩ := (t.rows _).mp m
      obtain rfl := t.name (show j y = j x from (Prod.mk.inj g).1)
      exact (Prod.mk.inj g).2
    intro h; exact ⟨a,m,Prod.ext rfl h⟩
  rw [fetch,w]; rfl

theorem clean_table (t : Foil.Table p r u v j S) : Foil.Table p r u v j (clean S) := by
  refine ⟨t.edge,t.vertex,t.name,fun b => ?_⟩
  rw [←t.rows,clean,List.mem_map]
  constructor
  · rintro ⟨x,l,rfl⟩
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp (unique_mem.mp l)
    rwa [get_row t m]
  exact fun m => ⟨_,unique_mem.mpr (List.mem_map_of_mem m),get_row t m⟩

theorem clean_once (t : Foil.Table p r u v j S) : (clean S).Nodup := by
  apply Tape.unmap (j:=Prod.fst)
  rw [clean,List.map_map]
  have l := unique_nodup (Foil.numbers S)
  suffices (uniques (Foil.numbers S)).map (Prod.fst ∘ fetch S) = uniques (Foil.numbers S) by
    rwa [this]
  refine Eq.trans ?_ (List.map_id _)
  apply List.map_congr_left
  intro x m
  obtain ⟨a,q,rfl⟩ := List.mem_map.mp (unique_mem.mp m)
  rw [Function.comp_apply,get_row t q]; rfl

theorem clean_size (S) : (clean S).length ≤ S.length := by
  rw [clean,List.length_map]
  exact Nat.le_trans (unique_le _) (Nat.le_of_eq (List.length_map _))

end

end Reach.Apex
