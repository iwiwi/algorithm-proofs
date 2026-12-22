module
public import Reach.HubBlock

@[expose] public section

/-! Double covering graph for equal and opposite constraints. A link transmits a bit in either direction. -/
namespace Reach.Hub
open Alg Word
variable {I J K X Y Z : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {n i j x y z k : Nat}
abbrev Lit := Nat × Bool
variable {G H : Wiring} {a b c : Lit} {s : Nat → Bool} {l r : Bool}

def bit (q : Lit) := pair q.1 (if q.2 then 1 else 0)

def flip (q : Lit) : Lit := (q.1,!q.2)

theorem bit_inj (e : bit a = bit b) : a=b := by
  obtain ⟨h,d⟩ := pair_inj e
  exact Prod.ext h (by split at d <;> split at d <;> grind)

theorem twice (a : Lit) : flip (flip a) = a := by simp [flip]

def channel (l r : Bool) (W : Wiring) : Wiring :=
  (W.1.map (fun z => (bit (z.1,l),z.2)),W.2.map (fun z => (bit (z.1,r),z.2)))

theorem in_channel (l r : Bool) (W : Wiring) :
    link (channel l r W) x y ↔ ∃ u v, bit (u,l) = x ∧ bit (v,r) = y ∧ link W u v := by
  simp only [link,channel,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨i,⟨⟨u,j⟩,p,k,h⟩,⟨v,m⟩,q,w,d⟩
    exact ⟨u,v,k,w,i,h ▸ p,d ▸ q⟩
  rintro ⟨u,v,h,d,i,p,q⟩
  exact ⟨i,⟨_,p,h,rfl⟩,_,q,d,rfl⟩

def direct (G H : Wiring) : Wiring := plus
  (plus (channel false false G) (channel true true G))
  (plus (channel false true H) (channel true false H))

def wire (G H : Wiring) : Wiring := plus (direct G H) (reverse (direct G H))

def rule (G H : Wiring) (a b : Lit) :=
  a.2 = b.2 ∧ link G a.1 b.1 ∨ a.2 ≠ b.2 ∧ link H a.1 b.1

def rule2 (G H : Wiring) (a b : Lit) := rule G H a b ∨ rule G H b a

theorem direct_link (G H : Wiring) :
    link (direct G H) x y ↔ ∃ a b, bit a = x ∧ bit b = y ∧ rule G H a b := by
  simp only [direct,link_plus,in_channel]
  constructor
  · rintro ((⟨u,v,k,d,p⟩|⟨u,v,k,d,p⟩)|(⟨u,v,k,d,p⟩|⟨u,v,k,d,p⟩))
    · exact ⟨_,_,k,d,.inl ⟨rfl,p⟩⟩
    · exact ⟨_,_,k,d,.inl ⟨rfl,p⟩⟩
    · exact ⟨_,_,k,d,.inr ⟨by simp,p⟩⟩
    exact ⟨_,_,k,d,.inr ⟨by simp,p⟩⟩
  rintro ⟨⟨u,l⟩,⟨v,r⟩,rfl,rfl,p⟩
  cases l <;> cases r <;> simp [rule] at p
  · exact .inl (.inl ⟨u,v,rfl,rfl,p⟩)
  · exact .inr (.inl ⟨u,v,rfl,rfl,p⟩)
  · exact .inr (.inr ⟨u,v,rfl,rfl,p⟩)
  exact .inl (.inr ⟨u,v,rfl,rfl,p⟩)

theorem wire_link (G H : Wiring) :
    link (wire G H) x y ↔ ∃ a b, bit a = x ∧ bit b = y ∧ rule2 G H a b := by
  rw [wire,link_plus,link_reverse,direct_link,direct_link]
  constructor
  · rintro (⟨a,b,k,d,p⟩|⟨a,b,k,d,p⟩)
    · exact ⟨_,_,k,d,.inl p⟩
    exact ⟨_,_,d,k,.inr p⟩
  rintro ⟨_,_,k,d,p|p⟩
  · exact .inl ⟨_,_,k,d,p⟩
  exact .inr ⟨_,_,d,k,p⟩

end Reach.Hub
