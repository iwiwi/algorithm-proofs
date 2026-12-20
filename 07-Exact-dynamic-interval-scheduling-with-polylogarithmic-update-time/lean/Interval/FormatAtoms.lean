module

public import Interval.FormatCodec

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Format

variable {α β : Type}

def Codec.inline (c : Codec τ α) (h : ∀ x, c.rent x = 0) : Codec τ α :=
  {c with rent := fun _ => 0, exactRent := fun x => (c.exactRent x).trans (h x)}

def nil : Codec τ Unit where
  put _ := []
  size := 0
  rent _ := 0
  fits _ := Nat.le_refl _
  exactRent _ := rfl
  cancel _ _ _ _ e := ⟨rfl,e⟩

def count : Codec τ Nat := atom .scalar (fun _ _ h => Field.scalar.inj h)
def key : Codec τ τ.T := atom .endpoint (fun _ _ h => Field.endpoint.inj h)
def bank : Codec τ (Heap τ) := atom .bank (fun _ _ h => Field.bank.inj h)
def tree : Codec τ (Tree τ) := atom .spatial (fun _ _ h => Field.spatial.inj h)
def dict : Codec τ (Slots τ) := atom .slots (fun _ _ h => Field.slots.inj h)
def jobs : Codec τ (Jobs τ) := atom .jobs (fun _ _ h => Field.jobs.inj h)
def tokens : Codec τ (Toks τ) := atom .tokens (fun _ _ h => Field.tokens.inj h)
def cmds : Codec τ (Commands τ) := atom .commands (fun _ _ h => Field.commands.inj h)
def plan : Codec τ (Plan τ) := atom .plan (fun _ _ h => Field.plan.inj h)
def path (keep : Bool) : Codec τ Path :=
  atom (.path keep) (fun _ _ h => (Field.path.inj h).2)
def flag : Codec τ Bool := count.via Bool.toNat (by
  intro x y e; cases x <;> cases y <;> trivial)

def token : Codec τ (Token τ) :=
  (pair key (pair count count)).via (fun x => (x.time,x.role,x.slot))
    (by intro x y; cases x; cases y; simp)

def job : Codec τ (J τ) :=
  (pair count (pair key key)).via (fun x => (x.key,x.l,x.r))
    (by intro x y; cases x; cases y; simp)

def param : Codec τ Params :=
  (pair count count).via (fun x => (x.n,x.w))
    (by intro x y; cases x; cases y; simp)

def optIn : Option α → Sum Unit α
  | .none => .inl ()
  | .some x => .inr x

def maybe (c : Codec τ α) (h : ∀ x, c.rent x = 0) : Codec τ (Option α) :=
  ((either nil c).via optIn
    (by intro x y; cases x <;> cases y <;> simp [optIn])).inline
    (by intro x; cases x with
        | none => rfl
        | some x => exact h x)

def pointField : Point τ → Option (τ.T × Nat)
  | .bot => .none
  | .atKey x i => some (x,i)

def point : Codec τ (Point τ) :=
  (maybe (pair key count) (fun _ => rfl)).via (pointField (τ:=τ))
    (by intro x y; cases x <;> cases y <;> simp [pointField])

def value : Codec τ (Value τ) :=
  (pair count point).via (fun x => (x.count,x.last))
    (by intro x y; cases x; cases y; simp)

def tag : Codec τ (Tag τ) := maybe value (fun _ => rfl)

abbrev PointerFields (τ : Domain) :=
  Sum Unit (Sum Nat (Sum (Tag τ) (Sum (Point τ × Point τ) (J τ))))

def ptrFields : Ptr τ → PointerFields τ
  | .nil => .inl ()
  | .addr k => .inr (.inl k)
  | .flat v => .inr (.inr (.inl v))
  | .hit a b => .inr (.inr (.inr (.inl (a,b))))
  | .localJob j => .inr (.inr (.inr (.inr j)))

def pointer : Codec τ (Ptr τ) :=
  ((either nil (either count (either tag (either (pair point point) job)))).via ptrFields
    (by intro x y; cases x <;> cases y <;> simp [ptrFields])).inline
    (by intro x; cases x <;> rfl)

def changes : Edit τ.T → Sum (J τ) Nat
  | .put i => .inl i
  | .del k => .inr k

def edit : Codec τ (Edit τ.T) :=
  ((either job count).via (changes (τ:=τ))
    (by intro x y; cases x <;> cases y <;> simp [changes])).inline
    (by intro x; cases x <;> rfl)

end Format
end Engine
end Interval.Live
