module

public import Interval.RegisterCells

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Registers

open Storage (after entry Account Banks Sees Pathway valid)

structure PairFit (m d : Nat) (t : Two τ) : Prop where
  mask : Pointer m d t.mask
  full : Pointer m d t.full

structure SourceFit (m d : Nat) (s : Sources τ) : Prop where
  old : PairFit m d s.old
  base : Pointer m d s.base

structure WindowFit (m d : Nat) (w : Window τ) : Prop where
  table : PairFit m d w.table
  starts : Pointer m d w.starts
  ends : Pointer m d w.ends

def PriorFit (m d : Nat) : Option (Ptr τ × Point τ) → Prop
  | none => True
  | some (p,x) => Pointer m d p ∧ Pos d x

structure TestFit (m d : Nat) (t : Test τ) : Prop where
  left : WindowFit m d t.u
  right : WindowFit m d t.v
  old : PriorFit m d t.prior

variable {u : Scale} {h : Heap τ} {m d : Nat}

theorem PairFit.wide {p : Two τ} (r : PairFit m d p) : PairFit (2*m) d p :=
  ⟨r.mask.wide,r.full.wide⟩

theorem blank (m d : Nat) : PairFit m d (Phys.blankPair τ) :=
  ⟨trivial,trivial⟩

theorem array_initial {p : Ptr τ} (fit : Pointer m d p) :
    SourceFit m d (Phys.initial p) := ⟨blank ..,fit⟩

theorem ArrayFit.top (ok : ArrayFit u h) (low : 2 ≤ d) (p : Ptr τ) :
    Pointer u.cap d (Phys.topPage h p) := by
  cases p with
  | addr i => exact (ok.read low (.addr i)).c
  | _ => trivial

theorem ArrayFit.page (ok : ArrayFit u h) (low : 2 ≤ d) (b : Base τ) :
    Pointer u.cap d (b.page h) := ok.top low _

theorem ArrayFit.view (ok : ArrayFit u h) (low : 2 ≤ d) {q : Rgn τ}
    (fit : RegionFit u.cap d q) : WindowFit u.cap d (q.view h) :=
  ⟨⟨ok.top low _,ok.page low _⟩,fit.main.starts,fit.ends⟩

theorem ArrayFit.baseL (ok : ArrayFit u h) (low : 2 ≤ d) (p : Base τ) :
    BaseFit u.cap d (p.left h) :=
  ⟨(ok.read low _).a,(ok.read low _).a⟩

theorem ArrayFit.baseR (ok : ArrayFit u h) (low : 2 ≤ d) (p : Base τ) :
    BaseFit u.cap d (p.right h) :=
  ⟨(ok.read low _).b,(ok.read low _).b⟩

theorem ArrayFit.left (ok : ArrayFit u h) (low : 2 ≤ d) (q : Rgn τ) :
    RegionFit u.cap d (q.left h) :=
  ⟨ok.baseL low _,(ok.read low _).a,(ok.read low _).a,(ok.read low _).a⟩

theorem ArrayFit.right (ok : ArrayFit u h) (low : 2 ≤ d) (q : Rgn τ) :
    RegionFit u.cap d (q.right h) :=
  ⟨ok.baseR low _,(ok.read low _).b,(ok.read low _).b,(ok.read low _).b⟩

theorem base_empty (m d : Nat) : BaseFit m d (Base.empty τ) := ⟨trivial,trivial⟩

theorem BaseFit.borrow {s : Base τ} (a : BaseFit m d s) :
    RegionFit m d (.borrow s) := ⟨a,trivial,trivial,trivial⟩

theorem single {i : J τ} (low : 2 ≤ d) (key : i.key ≤ m) :
    RegionFit m d (.single i) :=
  ⟨⟨trivial,⟨low,center low _⟩⟩,trivial,⟨low,center low _⟩,key⟩

end Registers
end Engine
end Interval.Live
