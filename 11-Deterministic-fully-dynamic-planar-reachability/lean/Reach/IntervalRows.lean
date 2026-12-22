module
public import Reach.IntervalTest

@[expose] public section

/-! Assign fresh block numbers after concatenating all levels. Equal offsets in different blocks cannot create spurious paths. -/
namespace Reach.Sweeps
open Alg Contours Signs Gap Same Prune Publish Brush
variable {n i j k p x y z a b d : Nat} {A B : Wave.Arcs} {H : Rel Nat}
  {pos : Nat → Nat} {l : List Arc} {v w : List Nat} {c : Frame Nat} {T : PredV Nat}
  {E : Net Nat} {s t : Sheet Nat} {u : Bool}
variable {L M : List Task} {t r : Task} {U : List Bundle}

def inputs (pos : Nat → Nat) (P : Bundle × Nat) : List RowKey :=
  P.1.2.2.map (fun t => (pos t.1,P.2,t.2))

def outputs (n : Nat) (pos : Nat → Nat) (P : Bundle × Nat) : List IndexKey :=
  P.1.1.map (fun y => (pos y,P.2,offset n P.1.2.1 y))

def wires (n : Nat) (pos : Nat → Nat) (U : List Bundle) :=
  ranges (U.zipIdx.flatMap (inputs pos)) (U.zipIdx.flatMap (outputs n pos))

theorem zip_at {X : Type} {x : X} {l : List X} (m : x ∈ l) :
    ∃ i, (x,i) ∈ l.zipIdx := by
  obtain ⟨i,e⟩ := List.mem_iff_getElem?.mp m
  exact ⟨_,List.mk_mem_zipIdx_iff_getElem?.mpr e⟩

theorem zip_same {X : Type} {x y : X} {l : List X} (m : (x,i) ∈ l.zipIdx)
    (k : (y,i) ∈ l.zipIdx) : x = y :=
  Option.some.inj ((List.mk_mem_zipIdx_iff_getElem?.mp m).symm.trans
    (List.mk_mem_zipIdx_iff_getElem?.mp k))

theorem zip_sub {X : Type} {x : X} {l : List X} (m : (x,i) ∈ l.zipIdx) : x ∈ l :=
  List.mem_iff_getElem?.mpr ⟨_,List.mk_mem_zipIdx_iff_getElem?.mp m⟩

theorem wires_ok (n pos U x y) :
    Hub.link (wires n pos U) x y ↔ ∃ a b, pos a=x ∧ pos b=y ∧ reads n U a b := by
  rw [wires,ranges_ok]
  constructor
  · rintro ⟨i,t,j,p,r,z⟩
    obtain ⟨⟨c,g⟩,m,h⟩ := List.mem_flatMap.mp p
    obtain ⟨⟨a,t⟩,d,e⟩ := List.mem_map.mp h
    obtain ⟨⟨u,k⟩,l,w⟩ := List.mem_flatMap.mp r
    obtain ⟨b,f,q⟩ := List.mem_map.mp w
    simp only [Prod.mk.injEq] at e q
    obtain ⟨rfl,rfl,rfl⟩ := e
    obtain ⟨rfl,rfl,rfl⟩ := q
    obtain rfl := zip_same m l
    exact ⟨a,b,rfl,rfl,_,zip_sub m,f,_,d,z⟩
  rintro ⟨a,b,rfl,rfl,c,m,f,t,d,z⟩
  obtain ⟨i,w⟩ := zip_at m
  exact ⟨i,t,_,List.mem_flatMap.mpr ⟨_,w,List.mem_map_of_mem d⟩,
    List.mem_flatMap.mpr ⟨_,w,List.mem_map_of_mem f⟩,z⟩

theorem tally_zip {X : Type} (f : X → Nat) (L : List X) :
    tally (fun p : X × Nat => f p.1) L.zipIdx = tally f L := by
  have w (i : Nat) : (L.zipIdx i).map Prod.fst = L := by
    induction L generalizing i with
    | nil => rfl
    | cons x L ih => rw [List.zipIdx_cons,List.map_cons,ih]
  rw [tally,tally,←Function.comp_def (f:=f) (g:=Prod.fst),←List.map_map,
    w,List.length_zipIdx]

theorem zip_size {X Y : Type} {f : X → Nat} {g : X × Nat → List Y}
    (h : ∀ p, (g p).length ≤ f p.1) (L : List X) :
    (L.zipIdx.flatMap g).length ≤ tally f L := by
  rw [←tally_zip f L]
  generalize L.zipIdx = u
  induction u with
  | nil => simp
  | cons x u ih =>
    rw [List.flatMap_cons,List.length_append,tally_cons]
    exact Nat.add_le_add (Nat.le_succ_of_le (h x)) ih

end Reach.Sweeps
