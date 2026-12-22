module
public import Planar.SRead

@[expose] public section

namespace Planar.SCPU
open QCircuit QCircuit.Layout QPiece Cell RExtension
open scoped Classical

structure Site where
  p : Piece
  a : Atlas p
  dart : p.D → Nat
  one : ∀ x y, dart x = dart y → x = y
  list : List p.D
  perm : list.Perm p.G.darts.list
  pad : Nat
  cap : Nat
  c : p.A.Code pad cap
  fee : Nat

namespace Site
variable (s : Site) (W : Nat)

abbrev Weight := s.p.D → Nat
abbrev legal := Bounded s.p s.fee
abbrev pane (w : s.Weight) : Pane := ⟨s.p,s.a,s.pad,s.cap,s.c,w⟩
abbrev large (w : s.Weight) := (s.pane w).packed W
def high : s.p.A.Code (enlarge s.pad s.p.h (W*W)) s.cap :=
  stack s.c _ (s.a.channels W) _

theorem unique : s.list.Nodup := s.perm.nodup_iff.mpr s.p.G.darts.unique
theorem mem (e : s.p.D) : e ∈ s.list := s.perm.mem_iff.mpr (s.p.G.darts.all e)
theorem length : s.list.length = s.p.h := s.perm.length_eq.trans s.p.G.darts.length
theorem marks : s.a.marks.length = s.p.G.vertices.count s.p.active :=
  (s.p.G.vertices.count_list s.a.unique s.a.active).symm

def raw (w : s.Weight) := sparse s.dart (fun e => nat (w e)) s.list

theorem raw_read (w : s.Weight) (e : s.p.D) : Trie.get (s.raw w) (s.dart e) = nat (w e) :=
  sparse.entry s.one (s.mem e) _

noncomputable def change (w : s.Weight) (e : s.p.D) (v : Nat) : s.Weight := set w e v

theorem safe {w : s.Weight} (h : s.legal w) (e : s.p.D) {v} (a : v ≤ s.fee) :
    s.legal (s.change w e v) := by
  intro x;unfold change set;split
  · exact a
  exact h _

theorem raw_set (w : s.Weight) (e : s.p.D) (v) :
    Trie.set (s.raw w) (s.dart e) (nat v) = s.raw (s.change w e v) := by
  have q := sparse.edit (f:=fun x => nat (w x)) (g:=fun x => nat (s.change w e v x))
    s.one s.unique (s.mem e) (by intro x _ ne;simp [change,set,ne])
  simpa only [change,set,↓reduceIte] using! q

end Site

/-- A division plus the actual names and enumeration orders used by the program. -/
structure Branch (s : Site) where
  C : Division s.p
  a : ∀ i, Atlas (C.child i)
  names : ∀ i x, (a i).v x = s.a.v ((C.atChild i).v x)
  darts : ∀ i, List (C.D i)
  order : ∀ i, (darts i).Perm (C.child i).G.darts.list
  tag : C.I → Nat
  inj : ∀ i j, tag i = tag j → i = j
  children : List C.I
  perm : children.Perm C.idx.list
  loc : s.p.V → C.I
  hit : ∀ x, ∃ y, (C.atChild (loc x)).v y = x

namespace Branch
variable {s : Site} (q : Branch s) (W : Nat)

def sub (i : q.C.I) : Site where
  p := q.C.child i
  a := q.a i
  dart e := s.dart ((q.C.atChild i).d e)
  one _ _ h := (q.C.atChild i).one _ _ (s.one _ _ h)
  list := q.darts i
  perm := q.order i
  pad := enlarge s.pad s.p.h (W*W)
  cap := s.cap
  c := (q.C.atChild i).code (s.high W)
  fee := s.fee

noncomputable def price (w : s.Weight) := q.C.localPrice s.fee w
def deck (w : s.Weight) (h : s.legal w) : Deck :=
  ⟨s.large W w,q.C,q.a,q.names,q.tag,q.children,q.perm,q.loc,q.hit,q.inj,s.fee,h⟩

theorem visible (w : s.Weight) (h : s.legal w) (i : q.C.I) :
    (q.deck W w h).child i = (q.sub W i).pane (q.price w i) := rfl

theorem legal {w : s.Weight} (h : s.legal w) (i : q.C.I) :
    (q.sub W i).legal (q.price w i) := q.C.bound h _

theorem unique : q.children.Nodup := q.perm.nodup_iff.mpr q.C.idx.unique
theorem mem (i) : i ∈ q.children := q.perm.mem_iff.mpr (q.C.idx.all i)
theorem length : q.children.length = q.C.len := q.perm.length_eq.trans q.C.idx.length

abbrev owner := q.C.host
noncomputable abbrev edge := q.C.localDart

theorem site (e : s.p.D) : (q.sub W (q.owner e)).dart (q.edge e) = s.dart e :=
  congrArg _ (q.C.place _)

theorem edit (w : s.Weight) (e : s.p.D) (v) :
    q.price (s.change w e v) (q.owner e) =
      (q.sub W (q.owner e)).change (q.price w (q.owner e)) (q.edge e) v :=
  q.C.edit _ _ _ _

abbrev Storage (q : Branch s) := ∀ i, (q.C.D i → Nat) → Cell
noncomputable def childrenAt (B : q.Storage) (w : s.Weight) :=
  sparse q.tag (fun i => B i (q.price w i)) q.children

theorem read (B : q.Storage) (w : s.Weight) (i) :
    Trie.get (q.childrenAt B w) (q.tag i) = B i (q.price w i) :=
  sparse.entry q.inj (q.mem _) _

theorem update (B : q.Storage) (w : s.Weight) (e : s.p.D) (v) :
    Trie.set (q.childrenAt B w) (q.tag (q.owner e))
      (B (q.owner e) ((q.sub W (q.owner e)).change (q.price w (q.owner e)) (q.edge e) v)) =
      q.childrenAt B (s.change w e v) := by
  rw [←q.edit W]
  apply sparse.edit (g:=fun i => B i (q.price (s.change w e v) i)) q.inj q.unique (q.mem _)
  intro i _ ne
  exact congrArg (B i) (q.C.untouched _ _ _ _ _ (Ne.symm ne)).symm

end Branch
end Planar.SCPU
