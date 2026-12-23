module
public import Two.Frontier.Accuracy

@[expose] public section
namespace Two
open Agenda

/-- The full binary tree is used to specify invariants. Only vertices with
a positive stored prefix are represented in memory. -/
inductive Orchard where
  | leaf (x : Deck) (t : Token)
  | node (x : Deck) (l r : Orchard)

namespace Orchard

def head : Orchard → Deck
  | leaf x _ | node x _ _ => x

def twig : Orchard → Token
  | leaf _ t => t
  | node .. => Token.blank

def kid (b : Bool) : Orchard → Orchard
  | leaf .. => leaf Deck.empty Token.blank
  | node _ l r => if b then r else l

def showTo (c : Zone) (f : Orchard) := f.head.ribbon c.P c.tag
def here (c : Zone) (d : Agenda) (f : Orchard) := (f.showTo c).last d

def left (c : Zone) (d : Agenda) : Orchard → Ribbon
  | leaf _ t => t.tape c.P d
  | node _ l _ => l.showTo (c.kid false)

def right (c : Zone) (_d : Agenda) : Orchard → Ribbon
  | leaf .. => Ribbon.nil
  | node _ _ r => r.showTo (c.kid true)

def own (c : Zone) (d : Agenda) (f : Orchard) :=
  f.head.score c.P c.tag c.H c.level d (f.left c d) (f.right c d)

def score (c : Zone) (d : Agenda) : Orchard → Nat
  | leaf x t => (leaf x t).own c d
  | node x l r => (node x l r).own c d + score (c.kid false) d l + score (c.kid true) d r

structure Crown (c : Zone) (d : Agenda) (f : Orchard) : Prop where
  loc : f.head.Local c.P c.tag c.H c.depth c.rank d (f.left c d) (f.right c d)
  safe : f.head.Clean c.P d
  exact : Accurate c (f.here c d)
  pulseAt : 0<d.after f.head.width 0 → (f.head.site d.len).base.onSet =
    pulse c.P (Duo.ofJobs c.P c.jobs).f (active c.tag c.p)

def Good (c : Zone) (d : Agenda) : Orchard → Prop
  | leaf x t => (leaf x t).Crown c d ∧ c.h=0 ∧ t.Live c.P c.H d c.jobs ∧
      t.Small d ∧ t.width=x.width
  | node x l r => (node x l r).Crown c d ∧ 0<c.h ∧
      Good (c.kid false) d l ∧ Good (c.kid true) d r

variable {c : Zone} {d : Agenda} {f : Orchard}

theorem Good.crown (v : f.Good c d) : f.Crown c d := by
  cases f <;> rw [Good] at v <;> exact v.1

theorem Good.leaf (v : f.Good c d) (h : c.h=0) :
    f=Orchard.leaf f.head f.twig ∧ f.twig.Live c.P c.H d c.jobs ∧
    f.twig.Small d ∧ f.twig.width=f.head.width := by
  cases f with
  | leaf => rw [Good] at v; exact ⟨rfl,v.2.2⟩
  | node => rw [Good] at v; have := v.2.1; omega

theorem Good.branch (v : f.Good c d) (h : 0<c.h) :
    f=node f.head (f.kid false) (f.kid true) := by
  cases f with
  | leaf => rw [Good] at v; have := v.2.1; omega
  | node => rfl

theorem Good.child (v : f.Good c d) (h : 0<c.h) (b : Bool) :
    (f.kid b).Good (c.kid b) d := by
  cases f with
  | leaf => rw [Good] at v; have := v.2.1; omega
  | node =>
    rw [Good] at v
    cases b
    · exact v.2.2.1
    exact v.2.2.2

theorem Crown.below (v : f.Crown (c.kid b) d) (h : 0<c.h) :
    (f.showTo (c.kid b)).Valid c.P c.H c.depth c.rank d := by
  have a := v.loc.output rfl
  change (f.showTo (c.kid b)).Valid c.P c.H ((c.kid b).h+1+1) (c.kid b).level d at a
  rw [Zone.height h,Zone.kidRank h] at a
  exact a

theorem Good.form (v : f.Good c d) (u : c.Ok) :
    Combine c ((f.left c d).last d) ((f.right c d).last d) := by
  cases f with
  | leaf x t => rw [Good] at v; exact Combine.leaf u v.2.1 v.2.2.1
  | node x l r =>
    rw [Good] at v
    exact Accurate.join u v.2.1 v.2.2.1.crown.exact v.2.2.2.crown.exact

end Orchard
end Two
