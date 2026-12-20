module

public import Interval.FormatAtoms

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Format

variable {α : Type}

def previous : Codec τ (Option (Ptr τ × Point τ)) :=
  maybe (pair pointer point) (fun _ => rfl)

def item : Codec τ (Option (J τ)) := maybe job (fun _ => rfl)
def fence : Codec τ (Fence τ) := maybe token (fun _ => rfl)
def maybeKey : Codec τ (Option (Point τ)) := maybe point (fun _ => rfl)

def two : Codec τ (Two τ) :=
  (pair pointer pointer).via
    (fun x => (x.mask,x.full))
    (by intro x y; cases x; cases y; simp)

def sources : Codec τ (Sources τ) :=
  (pair two pointer).via
    (fun x => (x.old,x.base))
    (by intro x y; cases x; cases y; simp)

def base : Codec τ (Base τ) :=
  (pair pointer pointer).via
    (fun x => (x.tree,x.starts))
    (by intro x y; cases x; cases y; simp)

def region : Codec τ (Rgn τ) :=
  (pair base (pair pointer (pair pointer pointer))).via
    (fun x => (x.main,x.mask,x.ends,x.bag))
    (by intro x y; cases x; cases y; simp)

def window : Codec τ (Window τ) :=
  (pair two (pair pointer pointer)).via
    (fun x => (x.table,x.starts,x.ends))
    (by intro x y; cases x; cases y; simp)

def test : Codec τ (Test τ) :=
  (pair window (pair window previous)).via
    (fun x => (x.u,x.v,x.prior))
    (by intro x y; cases x; cases y; simp)

def batch : Codec τ (Batch τ) :=
  (pair cmds (pair count count)).via
    (fun x => (x.actions,x.leaves,x.time))
    (by intro x y; cases x; cases y; simp)

def median : Codec τ (Median τ) :=
  (pair plan (pair cmds count)).via
    (fun x => (x.plan,x.rest,x.ticks))
    (by intro x y; cases x; cases y; simp)

def ctl : Codec τ (Ctl τ) :=
  (pair tree (pair pointer dict)).via
    (fun x => (x.tree,x.stack,x.slots))
    (by intro x y; cases x; cases y; simp)

def state : Codec τ (Phys.State τ) :=
  (pair bank (pair ctl (pair count (pair count (pair count count))))).via
    (fun x => (x.mem,x.ctl,x.age,x.seed,x.delta,x.cached))
    (by intro x y; cases x; cases y; simp)

def done : Codec τ (Done τ) :=
  (pair state (pair count (pair ctl flag))).via
    (fun x => (x.state,x.dropped,x.middle,x.retireHost))
    (by intro x y; cases x; cases y; simp)

def stamp (c : Codec τ α) : Codec τ (Stamped τ α) :=
  (pair bank (pair c count)).via
    (fun x => (x.mem,x.value,x.bill))
    (by intro x y; cases x; cases y; simp)

def packet (c : Codec τ α) : Codec τ (Packet α) :=
  (pair c count).via
    (fun x => (x.out,x.heap))
    (by intro x y; cases x; cases y; simp)

def built (c : Codec τ α) : Codec τ (Built τ α) :=
  (pair bank c).via
    (fun x => (x.mem,x.value))
    (by intro x y; cases x; cases y; simp)

def links : Codec τ (Links τ) :=
  (pair pointer (pair pointer (pair pointer (pair pointer (pair pointer pointer))))).via
    (fun x => (x.a,x.b,x.c,x.d,x.e,x.f))
    (by intro x y; cases x; cases y; simp)

def cmdFields : Live.Action τ → Sum Bool (Value τ)
  | .clear => .inl false
  | .keep => .inl true
  | .paint v => .inr v

def command : Codec τ (Live.Action τ) :=
  ((either flag value).via cmdFields
    (by intro x y; cases x <;> cases y <;> simp [cmdFields])).inline
    (by intro x; cases x <;> rfl)

def choiceFields : Choice τ → Sum (Live.Action τ) (Point τ)
  | .use c => .inl c
  | .cut p => .inr p

def decision : Codec τ (Choice τ) :=
  ((either command point).via choiceFields
    (by intro x y; cases x <;> cases y <;> simp [choiceFields])).inline
    (by intro x; cases x <;> rfl)

abbrev Head (τ : Domain) := Sum (Nat × Tag τ × Tag τ × Point τ)
  (Sum Unit (Sum (Point τ × Point τ) (Bool × Nat)))

def headFields : Header τ → Head τ
  | .rope n e s k => .inl (n,e,s,k)
  | .index => .inr (.inl ())
  | .locator x y => .inr (.inr (.inl (x,y)))
  | .owner n => .inr (.inr (.inr (false,n)))
  | .frame r => .inr (.inr (.inr (true,r)))

def head : Codec τ (Header τ) :=
  ((either (pair count (pair tag (pair tag point)))
      (either nil (either (pair point point) (pair flag count)))).via headFields
    (by intro x y; cases x <;> cases y <;> simp [headFields])).inline
    (by intro x; cases x <;> rfl)

def cell : Codec τ (Cell τ) :=
  (pair head links).via (fun x => (x.head,x.refs)) (by intro x y; cases x; cases y; simp)

end Format
end Engine
end Interval.Live
