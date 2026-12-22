module
public import Planar.SOutline

@[expose] public section

namespace Planar.SCPU
open QCircuit QCircuit.Layout QPiece Cell
open scoped Classical

structure Marking (p : Piece) where
  v : Dict p.V
  d : Dict p.D
  f : Dict p.F
  stamped : p.region.stamp = some d.key

def Marking.board {p : Piece} (a : Marking p) : Board := ⟨p,a.v,a.d,a.f,a.stamped⟩
def Board.marking (b : Board) : Marking b.p := ⟨b.v,b.d,b.f,b.stamped⟩

structure Batch (b : Board) where
  C : Division b.p
  ids : Dict C.I
  leaf : ∀ i, Marking (C.child i)
  sameV : ∀ i x, (leaf i).v.key x = b.v.key ((C.atChild i).v x)
  sameD : ∀ i e, (leaf i).d.key e = b.d.key ((C.atChild i).d e)
  cap : ∀ i {h m}, b.Cap h m → (leaf i).board.Cap h m

namespace Batch
variable {b : Board} {k : Phase} {d t : Nat} (w : Batch b)

abbrev atLeaf (i : w.C.I) := (w.leaf i).board
def who (e : b.p.D) := w.ids.key (w.C.host e)

noncomputable def store :=
  pair w.ids.names (pair (w.ids.record (fun i => (w.atLeaf i).store))
    (b.d.record (fun e => nat (w.who e))))

def single (b : Board) : Batch b :=
  ⟨Division.single b.p,Dict.fin 1,fun _ => b.marking,fun _ _ => rfl,fun _ _ => rfl,
    fun _ {_ _} h => h⟩

variable (s : b.p.Split k) (l : Batch (b.sub (s.bond false))) (r : Batch (b.sub (s.bond true)))

noncomputable def joinLeaf : ∀ i, Marking ((Division.merge s l.C r.C).child i)
  | .inl i => l.leaf i
  | .inr i => r.leaf i

noncomputable def join : Batch b where
  C := Division.merge s l.C r.C
  ids := l.ids.sum r.ids
  leaf := joinLeaf s l r
  sameV := by
    rintro (i|i) x
    · exact l.sameV i x
    · exact r.sameV i x
  sameD := by
    rintro (i|i) x
    · exact l.sameD i x
    · exact r.sameD i x
  cap := by
    rintro (i|i) h m p
    · exact l.cap i (p.sub (s.bond false))
    · exact r.cap i (p.sub (s.bond true))

theorem left (e : b.p.D) (a : b.p.region.owns s.P e) :
    (join s l r).who e = 2*l.who (⟨e,Or.inl a⟩ : (b.p.region.side (s.bond false)).Dart) := by
  have eq : s.host e = false := ite_eq_left a
  have go (i : Bool) (u : (s.piece i).D) (q : (s.chart i).d u = e) (v : i = false) :
      (l.ids.sum r.ids).key (Division.address s l.C r.C i u) =
      2*l.who (⟨e,Or.inl a⟩ : (b.p.region.side (s.bond false)).Dart) := by
    subst i
    have same : u = (⟨e,Or.inl a⟩ : (b.p.region.side (s.bond false)).Dart) := Subtype.ext q
    rw [same];rfl
  exact go _ (s.localDart e) (s.place e) eq

theorem right (e : b.p.D) (a : ¬b.p.region.owns s.P e) :
    (join s l r).who e = 2*r.who (⟨e,Or.inl a⟩ : (b.p.region.side (s.bond true)).Dart)+1 := by
  have eq : s.host e = true := ite_eq_right a
  have go (i : Bool) (u : (s.piece i).D) (q : (s.chart i).d u = e) (v : i = true) :
      (l.ids.sum r.ids).key (Division.address s l.C r.C i u) =
      2*r.who (⟨e,Or.inl a⟩ : (b.p.region.side (s.bond true)).Dart)+1 := by
    subst i
    have same : u = (⟨e,Or.inl a⟩ : (b.p.region.side (s.bond true)).Dart) := Subtype.ext q
    rw [same];rfl
  exact go _ (s.localDart e) (s.place e) eq

end Batch
end Planar.SCPU
