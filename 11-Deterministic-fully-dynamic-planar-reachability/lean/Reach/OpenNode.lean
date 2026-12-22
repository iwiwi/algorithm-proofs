module
public import Reach.Connector

@[expose] public section

/-! Query invariant at an opened node. The frontier may contain
query vertices in addition to old boundary vertices. -/
namespace Reach.Tape
open Flux Ribbons Contours Signs

variable {E F : Type} [DecidableEq F] {p : Ends Nat E}
    {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {R : Panel p d r L} {C : Bool → Panel p d r L}
    {M : E → Rel Nat} {B W : Nat} {Q : PredV Nat}
    {l : Bool → List Arc}

def visible (R : Panel p d r L) (Q : PredV Nat) (x : Nat) :=
  R.term x ∨ (Q x ∧ R.openSet x)
def interface (R : Panel p d r L) (C : Bool → Panel p d r L) (Q : PredV Nat) (x : Nat) :=
  front C x ∨ (Q x ∧ R.openSet x)

structure Good (R : Panel p d r L) (M : E → Rel Nat)
    (B W : Nat) (Q : PredV Nat) (out : List Arc) : Prop where
  used : supports (plain (graph out)) (R.sandbox B W)
  exactOn : ∀ x y, visible R Q x → visible R Q y →
    (Path (R.relation M) x y ↔ Path (plain (graph out)) x y)

theorem closed (h : Table M B W R) (miss : ∀ x, Q x → ¬R.openSet x) :
    Good R M B W Q h.arcs := by
  have only {x} (v : visible R Q x) : R.term x :=
    v.resolve_right (fun b => miss x b.1 b.2)
  constructor
  · intro x y e
    have a := plain_uses (inventory h.ok) x y e
    exact ⟨R.labels h.width a.1,R.labels h.width a.2⟩
  · exact fun x y a b => ordinary h.ok x y (only a) (only b)

theorem tiny (s : Sources p M) : Good R M B W Q (R.direct s) := by
  refine ⟨?_,?_⟩
  · rw [direct_eq]
    exact fun x y e => ((R.located s.direction x y e).imp Or.inl Or.inl)
  · rw [direct_eq]
    exact fun _ _ _ _ => Iff.rfl

def stages (link : Rel Nat) (part : Bool → Rel Nat) : Option Bool → Rel Nat
  | none => link
  | some i => part i

def blend (direct : List Arc) (l : Bool → List Arc) :=
  direct ++ (l false ++ l true)

theorem blend_eq (direct : List Arc) (l : Bool → List Arc) :
    plain (graph (blend direct l)) =
      join (stages (plain (graph direct)) (fun i => plain (graph (l i)))) := by
  funext x y
  apply propext
  constructor
  · intro h
    obtain ⟨bit,hit⟩ := Sparse.proj.mp h
    rw [blend,List.mem_append,List.mem_append] at hit
    rcases hit with e|e|e
    · exact ⟨none,Sparse.proj.mpr ⟨bit,e⟩⟩
    · exact ⟨some false,Sparse.proj.mpr ⟨bit,e⟩⟩
    · exact ⟨some true,Sparse.proj.mpr ⟨bit,e⟩⟩
  · rintro ⟨_|i,e⟩
    · obtain ⟨bit,hit⟩ := Sparse.proj.mp e
      exact Sparse.proj.mpr ⟨bit,List.mem_append.mpr (.inl hit)⟩
    obtain ⟨bit,hit⟩ := Sparse.proj.mp e
    refine Sparse.proj.mpr ⟨bit,List.mem_append.mpr (.inr ?_)⟩
    cases i
    · exact List.mem_append.mpr (.inl hit)
    · exact List.mem_append.mpr (.inr hit)

theorem physical_eq (z : Union R C) (M : E → Rel Nat) :
    R.relation M = join (stages (join (inter R C M)) (fun i => (C i).relation M)) := by
  rw [compiled z M (fun _ => 0)]
  funext x y
  apply propext
  constructor
  · rintro (⟨i,t⟩|e)
    · exact ⟨some i,t⟩
    · exact ⟨none,e⟩
  · rintro ⟨_|i,e⟩
    · exact .inr e
    · exact .inl ⟨i,e⟩

theorem shared_local (z : Union R C) {i x} (v : interface R C Q x)
    (occ : (C i).openSet x) : visible (C i) Q x := by
  rcases v with ⟨j,t⟩|q
  · obtain rfl := z.disjoint _ _ _ ((C j).contains t) occ
    exact .inl t
  · exact .inr ⟨q.1,occ⟩

theorem shared_cover (z : Union R C) (small : R.small B) (s : Sources p M)
    (kids : ∀ i, Good (C i) M B W Q (l i)) {i x y}
    (a : interface R C Q x) (b : interface R C Q y) :
    Path ((C i).relation M) x y ↔ Path (plain (graph (l i))) x y := by
  have free {v : Nat} (h : interface R C Q v) : v < B :=
    h.elim (z.small_front small) (fun t => small _ t.2)
  have child := kids i
  constructor
  · intro path
    rcases confined ((C i).located s.direction) path with rfl|⟨u,v⟩
    · exact .nil
    exact (child.exactOn _ _ (shared_local z a u) (shared_local z b v)).mp path
  · intro path
    rcases confined child.used path with rfl|⟨u,v⟩
    · exact .nil
    have hit {n : Nat} (t : interface R C Q n) := (C i).physical (W := W) n (free t)
    exact (child.exactOn _ _ (shared_local z a (hit a u)) (shared_local z b (hit b v))).mpr path

theorem opened (z : Union R C) (small : R.small B) (s : Sources p M)
    (kids : ∀ i, Good (C i) M B W Q (l i)) :
    Good R M B W Q (blend (strips R C s) l) := by
  let link := join (inter R C M)
  have actual : supports link (interface R C Q) :=
    fun x y t => (on_front z s.direction x y t).imp Or.inl Or.inl
  have phys : Cover (stages link (fun i => (C i).relation M))
      (extend (fun i => (C i).openSet) (interface R C Q)) (interface R C Q) :=
    covered (P := stages link (fun i => (C i).relation M)) actual
      (fun i => (C i).located s.direction) (fun i j x a b => .inl (z.disjoint _ _ _ a b))
  have code : Cover (stages link (fun i => plain (graph (l i))))
      (extend (fun i => (C i).sandbox B W) (interface R C Q)) (interface R C Q) :=
    covered (P := stages link (fun i => plain (graph (l i)))) actual
      (fun i => (kids i).used) (fun _ _ _ a b => .inl (z.no_alias small a b))
  have front_ok (v : Nat) (h : front C v) : R.sandbox B W v := by
    obtain ⟨i,t⟩ := h
    exact .inl ((z.all _).mpr ⟨i,(C i).contains t⟩)
  refine ⟨?_,?_⟩
  · rw [blend_eq,strip_eq z]
    rintro x y ⟨_|i,e⟩
    · exact (on_front z s.direction x y e).imp (front_ok _) (front_ok _)
    · exact ((kids i).used _ _ e).imp (z.sandbox i) (z.sandbox i)
  · rw [physical_eq z,blend_eq,strip_eq z]
    intro x y a b
    apply phys.replace code _ (a.imp_left z.reserve) (b.imp_left z.reserve)
    rintro (_|i) x y t u
    · exact Iff.rfl
    exact shared_cover z small s kids (i := i) t u

end Reach.Tape
