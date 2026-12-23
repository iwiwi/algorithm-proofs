module
public import Two.Frontier.WalkBound

@[expose] public section
namespace Two
open Machine Cell Agenda

def Deck.header (P : Int) (b : Bool) (d : Agenda) (x : Deck) :=
  pair (num (d.used x.width)) (row P b d x)

def bundle (P : Int) (b : Bool) (d : Agenda) (x : Deck) (body : Cell) :=
  if d.used x.width=0 then Cell.nil else pair (x.header P b d) body

namespace Orchard

def bytes (c : Zone) (d : Agenda) : Orchard → Cell
  | leaf x t => bundle c.P c.tag d x (pins d t)
  | node x l r => bundle c.P c.tag d x (pair (bytes (c.kid false) d l) (bytes (c.kid true) d r))

def rest (c : Zone) (d : Agenda) : Orchard → Cell
  | leaf _ t => pins d t
  | node _ l r => pair (bytes (c.kid false) d l) (bytes (c.kid true) d r)

theorem store (c : Zone) (d : Agenda) (f : Orchard) :
    f.bytes c d=bundle c.P c.tag d f.head (f.rest c d) := by
  cases f <;> rw [bytes] <;> rfl

variable {c : Zone} {d : Agenda} {f : Orchard} {x : Deck} {l r : Orchard}

theorem unused (c : Zone) (q : d.used f.head.width=0) : f.bytes c d=Cell.nil := by
  rw [store,bundle,ite_eq_left q]

theorem test (c : Zone) (d : Agenda) (f : Orchard) :
    f.bytes c d=Cell.nil ↔ d.used f.head.width=0 := by
  rw [store,bundle]
  split <;> simp_all

theorem Crown.zero (v : (node x l r).Crown c d) (q : d.used x.width=0) :
    d.used l.head.width=0 ∧ d.used r.head.width=0 := by
  have a (w : Agenda.Sizes) (u : ∀ i, 1≤i → i ≤ d.len → w i≤x.width i) :
      d.used w=0 := by
    by_cases z : d.used w=0
    · exact z
    have h : 0<w (d.used w) := (Agenda.last_high w d.len).resolve_left z
    have b := Nat.lt_of_lt_of_le h (u _ (Nat.pos_of_ne_zero z) (used_le ..))
    have e := nonzero_before (used_le d w) b
    change d.used w≤d.used x.width at e
    omega
  exact ⟨a _ (fun i h u => Nat.le_trans (Nat.le_add_right ..) (v.loc.state.charge i h u)),
    a _ (fun i h u => Nat.le_trans (Nat.le_add_left ..) (v.loc.state.charge i h u))⟩

theorem Good.nilRest (v : f.Good c d) (q : d.used f.head.width=0) :
    f.rest c d = if c.h=0 then pins d Token.blank else pair Cell.nil Cell.nil := by
  cases f with
  | leaf x t =>
    rw [Good] at v
    have y : d.used t.width=0 := v.2.2.2.2.symm ▸ (show d.used x.width=0 from q)
    rw [rest,ite_eq_left v.2.1,pins,pins,y,show Token.blank.width=fun _ => 0 from rfl,
      d.used_zero,rack,rack,pin,v.2.2.1.zero,v.2.2.1.empty]
    rfl
  | node x l r =>
    have g := v.crown.zero q
    rw [Good] at v
    rw [rest,ite_eq_right (Nat.ne_of_gt v.2.1),unused _ g.1,unused _ g.2]

end Orchard
end Two
