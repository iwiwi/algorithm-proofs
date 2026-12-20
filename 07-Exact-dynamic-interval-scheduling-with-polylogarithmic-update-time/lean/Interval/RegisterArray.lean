module

public import Interval.RegisterRange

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

structure LinksFit (m d : Nat) (v : Links τ) : Prop where
  a : Pointer m d v.a
  b : Pointer m d v.b
  c : Pointer m d v.c
  dfit : Pointer m d v.d
  e : Pointer m d v.e
  f : Pointer m d v.f

variable {u : Scale} {h : Heap τ} {m d i : Nat} {x : Cell τ} {p : Ptr τ}

theorem ArrayFit.atCell (ok : ArrayFit u h) (low : 2 ≤ d) (get : h[i]? = some x) :
    Phys.Field (boundFor u.n) i x.head ∧ LinksFit u.cap d x.refs := by
  have lt := (List.getElem?_eq_some_iff.mp get).choose
  have lim : i ≤ u.cap := by have := ok.limit; omega
  obtain ⟨head,a,b,c,y,e,f⟩ := ok.clean.size _ _ get
  obtain ⟨pa,pb,pc,py,pe,pf⟩ := ok.clean.order _ _ get
  exact ⟨head,ptr low u.data a pa lim,ptr low u.data b pb lim,
    ptr low u.data c pc lim,ptr low u.data y py lim,ptr low u.data e pe lim,
    ptr low u.data f pf lim⟩

theorem ArrayFit.read (ok : ArrayFit u h) (low : 2 ≤ d) (p : Ptr τ) :
    LinksFit u.cap d (RAM.load h p) := by
  have empty : LinksFit u.cap d ({} : Links τ) :=
    ⟨trivial,trivial,trivial,trivial,trivial,trivial⟩
  cases p with
  | addr i =>
    rw [RAM.load]
    split
    · exact (ok.atCell low (by assumption)).2
    · exact empty
  | _ => exact empty

def BranchFit (m d len : Nat) : Phys.Branch τ → Prop
  | .run v => Label m d v
  | .node n e s k l r => n ≤ len ∧ Label m d e ∧ Label m d s ∧
     Pos d k ∧ Pointer m d l ∧ Pointer m d r

theorem ArrayFit.branch (ok : ArrayFit u h) (low : 2 ≤ d) (le : u.cap ≤ m)
    (pfit : Pointer m d p) : BranchFit m d h.length (Phys.peek h p) := by
  cases p with
  | flat => exact pfit
  | addr i =>
    rw [Phys.peek]
    split
    · rename_i n a b y r get
      obtain ⟨hdr,l⟩ := ok.atCell low get
      change n ≤ i+1 ∧ Width.Mark _ a ∧ Width.Mark _ b ∧ Width.Side y at hdr
      have lt := (List.getElem?_eq_some_iff.mp get).choose
      have k := Nat.le_trans u.data le
      exact ⟨Nat.le_trans hdr.1 lt,mark low k hdr.2.1,mark low k hdr.2.2.1,
        pos_side low hdr.2.2.2,l.a.up le,l.b.up le⟩
    · trivial
  | _ => trivial

theorem ArrayFit.ht (ok : ArrayFit u h) (p : Ptr τ) : Phys.ht h p ≤ h.length := by
  cases p with
  | addr i =>
    change (match Phys.peek h (.addr i) with
      | .run _ => 0 | .node n .. => n) ≤ h.length
    cases get : h[i]? with
    | none => simp only [Phys.peek,get]; exact Nat.zero_le _
    | some c =>
      obtain ⟨header,r⟩ := c
      cases header <;> simp only [Phys.peek,get] <;> try exact Nat.zero_le _
      rename_i n a b y
      have lt := (List.getElem?_eq_some_iff.mp get).choose
      have hdr := (ok.clean.size _ _ get).1
      exact Nat.le_trans (show n ≤ i+1 from hdr.1) lt
  | _ => exact Nat.zero_le _

theorem ArrayFit.edge (ok : ArrayFit u h) (low : 2 ≤ d) (le : u.cap ≤ m)
    (pfit : Pointer m d p) : Label m d (Phys.edge h p) ∧ Label m d (Phys.sample h p) := by
  have r := ok.branch low le pfit
  unfold Phys.edge Phys.sample
  generalize Phys.peek h p = b at r ⊢
  cases b with
  | run => exact ⟨r,r⟩
  | node => exact ⟨r.2.1,r.2.2.1⟩

end Registers
end Engine
end Interval.Live
