module
public import Planar.QFront

@[expose] public section

namespace Planar.QPiece
open Planar.QCircuit Planar.QCircuit.Layout
open scoped Classical

variable {p q r : Piece} {k : Phase}

def Piece.graph (p : Piece) : Graph p.V p.D := ⟨p.A.vertex,p.A.End⟩

structure Chart (p q : Piece) where
  v : q.V → p.V
  d : q.D → p.D
  vertex : ∀ e, v (q.A.vertex e) = p.A.vertex (d e)
  reverse : ∀ e, d (q.A.rev e) = p.A.rev (d e)
  unique : ∀ x y, v x = v y → x = y
  one : ∀ x y, d x = d y → x = y
  inheritMark : ∀ x, p.active (v x) → q.active x

namespace Chart
variable (a : Chart p q)

def unit (p : Piece) : Chart p p :=
  ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ _ h => h,fun _ _ h => h,fun _ h => h⟩

def compose (b : Chart q r) : Chart p r where
  v := a.v ∘ b.v
  d := a.d ∘ b.d
  vertex e := (congrArg a.v (b.vertex e)).trans (a.vertex _)
  reverse e := (congrArg a.d (b.reverse e)).trans (a.reverse _)
  unique _ _ h := b.unique _ _ (a.unique _ _ h)
  one _ _ h := b.one _ _ (a.one _ _ h)
  inheritMark _ h := b.inheritMark _ (a.inheritMark _ h)

theorem tail (e) : a.v (q.graph.tail e) = p.graph.tail (a.d e) := a.vertex _
theorem head (e) : a.v (q.graph.head e) = p.graph.head (a.d e) :=
  (a.vertex (q.A.rev e)).trans (congrArg p.A.vertex (a.reverse e))

end Chart

namespace Piece.Split

variable (s : p.Split k)

noncomputable def chart (i : Bool) : Chart p (s.piece i) where
  v := Subtype.val
  d := Subtype.val
  vertex _ := rfl
  reverse _ := rfl
  unique _ _ h := Subtype.ext h
  one _ _ h := Subtype.ext h
  inheritMark x h := (p.region.persists p.G (s.bond i) x).mpr (.inl h)

theorem shared {i j} (ne : i ≠ j)
    {x : (s.piece i).V} {y : (s.piece j).V} (eq : (s.chart i).v x = (s.chart j).v y) :
    (s.piece i).active x := by
  apply (p.region.persists p.G (s.bond i) x).mpr
  right
  change p.A.Active _ ((s.chart i).v x)
  rw [eq]
  have hit : p.A.Active (p.region.keep (s.color j)) ((s.chart j).v y) := y.property
  have inv : Neg (s.color i) = s.color j := by
    cases i <;> cases j <;> first | contradiction | rfl | exact p.region.double _
  rwa [inv]

noncomputable def host (e : p.D) : Bool :=
  if s.P (p.region.base e) then false else true

theorem assigned (e : p.D) : p.region.owns (s.color (s.host e)) e := by
  unfold host
  split
  · exact ‹s.P (p.region.base e)›
  · exact ‹¬s.P (p.region.base e)›

noncomputable def localDart (e : p.D) : (s.piece (s.host e)).D :=
  ⟨e,.inl (s.assigned e)⟩

theorem place (e : p.D) : (s.chart (s.host e)).d (s.localDart e) = e := rfl

end Piece.Split

structure Division (p : Piece) where
  I : Type
  len : Nat
  idx : Index I len
  child : I → Piece
  atChild : ∀ i, Chart p (child i)
  host : p.D → I
  contains : ∀ e, ∃ d, (atChild (host e)).d d = e
  meet : ∀ {i j}, i ≠ j → ∀ x y, (atChild i).v x = (atChild j).v y →
    (child i).active x

namespace Division

def single (p : Piece) : Division p :=
  ⟨Fin 1,1,Index.fin _,fun _ => p,fun _ => Chart.unit p,fun _ => 0,
    fun e => ⟨e,rfl⟩,fun {i j} ne => False.elim (ne (Fin.ext (by omega)))⟩

noncomputable def binary (s : p.Split k) : Division p :=
  ⟨Bool,2,Index.bool,s.piece,s.chart,s.host,fun e => ⟨_,s.place e⟩,
    fun ne _ _ eq => s.shared ne eq⟩

variable (C : Division p)

noncomputable def localDart (e : p.D) := (C.contains e).choose

theorem place (e : p.D) : (C.atChild (C.host e)).d (C.localDart e) = e :=
  (C.contains e).choose_spec

theorem at_vertex (x : p.V) : ∃ i y, (C.atChild i).v y = x := by
  obtain ⟨d,rfl⟩ := p.G.stars.full x
  exact ⟨_,_,((C.atChild (C.host d)).vertex (C.localDart d)).trans
    (congrArg p.A.vertex (C.place d))⟩

theorem exclusive (i) (x) (unmarked : ¬ (C.child i).active x) {j} {y}
    (eq : (C.atChild i).v x = (C.atChild j).v y) : i = j :=
  Classical.byContradiction fun ne => unmarked (C.meet ne _ _ eq)

end Division
end Planar.QPiece
