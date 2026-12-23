module

public import Diameter.LeafTree

@[expose] public section

namespace Diameter.Attach

open Planar.QCircuit Cycles TimeLine

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f k m : Nat}
  {L : A.Listing face m} {p : D → Option (Fin m)} {g : Fin m → D}

def book (I : Index D h) (g : Fin m → D) : Meter (Array (Option Nat)) :=
  let B := Positions.build (code I) 0 (List.ofFn g)
  (Meter.array I.list (Positions.find (code I) B.out)).add (m+h+2+B.work)

def whereAt (m : Nat) (I : Index D h) (B : Array (Option Nat)) (d : D) : Option (Fin m) :=
  match (Meter.read B (code I d)).out with
  | some i => if u : i < m then some ⟨i,u⟩ else none
  | none => none

theorem book_spec (I : Index D h) (cap : h ≤ 2^k) (L : A.Listing face m) :
    let B := book I (select L)
    Corner (whereAt m I B.out) (select L) ∧ B.work ≤ 4+m*(k+4)+(k+5)*h := by
  have key := codes I cap
  let U := List.ofFn (select L)
  let B := Positions.build (code I) 0 U
  have nd : U.Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq
    simp only [U,List.getElem_ofFn] at eq
    exact Nat.ne_of_lt lt (congrArg Fin.val (injective L eq))
  have ok := Positions.built key nd
  constructor
  · intro d i
    have access : (Meter.read (book I (select L)).out (code I d)).out =
        (Positions.find (code I) B.out d).out := by
      simp [book,Meter.array,Meter.read,code,Index.list,B,U,I.left]
    have rm : (Positions.find (code I) B.out d).out = some i.val ↔ select L i = d := by
      have hi : i.val < U.length := by simp [U]
      change (Positions.find (code I) (Positions.build (code I) 0 U).out d).out = _ ↔ _
      rw [ok,List.getElem?_eq_getElem hi]
      simp [U]
    rw [whereAt,access,←rm]
    cases u : (Positions.find (code I) B.out d).out
    · simp
    rename_i j
    by_cases t : j < m
    · simp [t,Fin.ext_iff]
    have bad : j ≠ i.val := by omega
    simp [t,bad]
  have b := Positions.build_cost key 0 U
  have cost := Meter.array_work (xs:=I.list) (f:=Positions.find (code I) B.out)
    (d:=k+1) (fun d _ => Positions.find_cost key _ d)
  rw [I.length] at cost
  rw [show U.length = m by simp [U]] at b
  change m+h+2+B.work+(Meter.array I.list (Positions.find (code I) B.out)).work ≤ _
  simp only [B,Nat.mul_add,Nat.add_mul] at b cost ⊢
  omega

def clip : Span (Node V m × Dart D m) → Option (Span (V × D))
  | ⟨a,b,(.inl x,.inl d)⟩ => some ⟨a,b,(x,d)⟩
  | _ => none

def project (jobs : Trees.Parents (Node V m) (Dart D m)) : Trees.Parents V D :=
  jobs.filterMap clip

theorem projected (jobs : Trees.Parents (Node V m) (Dart D m)) (i : Nat) (x : V) (d : D) :
    (x,d) ∈ now i (project jobs) ↔ (.inl x,.inl d) ∈ now i jobs := by
  induction jobs with
  | nil => simp [project,now]
  | cons s jobs ih =>
    obtain ⟨a,b,node,dart⟩ := s
    rcases node with v|v <;> rcases dart with e|e <;>
      simp only [project,List.filterMap_cons,clip] <;> rw [now_cons]
    all_goals
      try rw [now_cons]
      change (_ ↔ _)
      unfold project at ih
      split <;> simp [ih]

variable {w : D → Int} {ord : Dart D m → Nat}
  {P : Multiple.Paths (extend A p g) (weights w) ord}
  {jobs : Trees.Parents (Node V m) (Dart D m)}

theorem emitted (S : A.Sphere face n h f) (ok : Corner p g) (i : Fin m)
    (q : Multiple.RowsMatch P (.inr i)
      (Multiple.input (extend A p g) (weights w) mark (sphere S ok).vertices.list
        (sphere S ok).darts.list) (now i.val jobs)) :
    Trees.Scheduled (restricted P i S.toValid) (project jobs) i.val := by
  intro x d
  rw [projected]
  change _ ↔ x ≠ A.vertex (g i) ∧ pick P i x = d
  rw [←chosen]
  refine ⟨fun hit => (q.2 _ _ hit).symm,?_⟩
  intro eq
  have mem := q.1.mem_iff.mpr ((Multiple.listed (sphere S ok) (weights w) mark
    (.inl x)).mpr rfl)
  obtain ⟨⟨y,e⟩,hit,same⟩ := List.mem_map.mp mem
  change y = .inl x at same
  subst y
  rw [←eq,←q.2 _ _ hit]
  exact hit

end Diameter.Attach
