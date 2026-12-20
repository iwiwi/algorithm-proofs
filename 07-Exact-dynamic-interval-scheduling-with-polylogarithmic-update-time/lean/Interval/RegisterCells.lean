module

public import Interval.RegisterArray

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

def LocatorFit (m d : Nat) : BranchD τ → Prop
  | .blank => True
  | .job x y => Pos d x ∧ Pos d y
  | .node x y l r => Pos d x ∧ Pos d y ∧ Pointer m d l ∧ Pointer m d r

def CargoFit (m d : Nat) : Phys.Cargo τ → Prop
  | .empty => True
  | .one i => i.key ≤ m
  | .node n l r => n ≤ m ∧ Pointer m d l ∧ Pointer m d r

structure BaseFit (m d : Nat) (s : Base τ) : Prop where
  tree : Pointer m d s.tree
  starts : Pointer m d s.starts

structure RegionFit (m d : Nat) (s : Rgn τ) : Prop where
  main : BaseFit m d s.main
  mask : Pointer m d s.mask
  ends : Pointer m d s.ends
  bag : Pointer m d s.bag

def LayerFit (m d : Nat) : Option (Phys.LayerRef τ) → Prop
  | none => True
  | some b => b.rank ≤ m ∧ RegionFit m d b.patch ∧ Pointer m d b.next

variable {u : Scale} {h : Heap τ} {m d : Nat} {p : Ptr τ}

theorem ArrayFit.locator (ok : ArrayFit u h) (low : 2 ≤ d) (fit : Pointer u.cap d p) :
    LocatorFit u.cap d (Phys.peekD h p) := by
  cases p with
  | hit => exact fit
  | addr i =>
    rw [Phys.peekD]
    split
    · rename_i x y r get
      obtain ⟨hdr,l⟩ := ok.atCell low get
      exact ⟨pos_side low hdr.1,pos_side low hdr.2,l.a,l.b⟩
    · trivial
  | _ => trivial

theorem ArrayFit.fence (ok : ArrayFit u h) (low : 2 ≤ d) (fit : Pointer u.cap d p) :
    Pos d (Phys.limit h p) := by
  have r := ok.locator low fit
  unfold Phys.limit
  generalize Phys.peekD h p = b at r ⊢
  cases b with
  | blank => trivial
  | job | node => exact r.1

theorem ArrayFit.owner (ok : ArrayFit u h) (low : 2 ≤ d) (fit : Pointer u.cap d p) :
    CargoFit u.cap d (Phys.cargo h p) := by
  cases p with
  | localJob => exact fit
  | addr i =>
    rw [Phys.cargo]
    split
    · rename_i n s get
      obtain ⟨hdr,l⟩ := ok.atCell low get
      exact ⟨Nat.le_trans hdr u.data,l.a,l.b⟩
    · trivial
  | _ => trivial

theorem ArrayFit.layer (ok : ArrayFit u h) (low : 2 ≤ d) (p : Ptr τ) :
    LayerFit u.cap d (Phys.peekF h p) := by
  cases p with
  | addr i =>
    rw [Phys.peekF]
    split
    · rename_i n s get
      obtain ⟨hdr,l⟩ := ok.atCell low get
      exact ⟨Nat.le_trans hdr u.data,⟨⟨l.a,l.b⟩,l.c,l.dfit,l.e⟩,l.f⟩
    · trivial
  | _ => trivial

theorem ArrayFit.current (ok : ArrayFit u h) (low : 2 ≤ d) (p : Ptr τ) :
    BaseFit u.cap d (Phys.current h p) := by
  have r := ok.layer low p
  unfold Phys.current
  generalize Phys.peekF h p = b at r ⊢
  cases b with
  | none => exact ⟨trivial,trivial⟩
  | some => exact r.2.1.main

end Registers
end Engine
end Interval.Live
