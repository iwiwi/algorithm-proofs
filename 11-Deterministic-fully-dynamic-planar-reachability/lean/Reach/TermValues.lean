module
public import Reach.SoftCost

@[expose] public section

/-! Canonical representations of scalar words, product records and tagged lists. All intermediate words in certified executions remain polynomially bounded. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}

class Store (X : Type) where
  put : X → Data

export Store (put)

instance instData : Store Data := ⟨id⟩
instance instNat : Store Nat := ⟨Data.atom⟩
instance instBool : Store Bool := ⟨fun b => .atom (if b then 1 else 0)⟩
instance instFin : Store (Fin n) := ⟨fun v => .atom v.val⟩
instance instPair [Store X] [Store Y] : Store (X × Y) :=
  ⟨fun z => .pair (put z.1) (put z.2)⟩

def chain [Store X] : List X → Data
  | [] => .pair (.atom 0) (.atom 0)
  | a::l => .pair (.atom 1) (.pair (put a) (chain l))

instance instList [Store X] : Store (List X) := ⟨chain⟩
instance instOption [Store X] : Store (Option X) :=
  ⟨fun o => match o with
    | none => .pair (.atom 0) (.atom 0)
    | some x => .pair (.atom 1) (put x)⟩

def valid (b : Nat) : Data → Prop
  | .atom n => n < b
  | .pair x y => valid b x ∧ valid b y

theorem valid.up {p : Data} (a : valid c p) (l : c ≤ d) : valid d p := by
  induction p with
  | atom => exact Nat.lt_of_lt_of_le a l
  | pair _ _ u v => exact ⟨u a.1,v a.2⟩

theorem preserved {f : Term} {a b : Data} (e : Eval c f a t b) (h : valid c a) :
    valid c b := by
  induction e with
  | pass => exact h
  | lit l => exact l
  | fst => exact h.1
  | snd => exact h.2
  | math _ l => exact l
  | seq _ _ p q => exact q (p h)
  | both _ _ p q => exact ⟨p h,q h⟩
  | yes _ _ p | no _ _ p => exact p h.2.2
  | stop _ _ p => exact (p h).2.2
  | again _ _ _ p q => exact q (p h).2.2

def bounded [Store X] (n : I → Nat) (f : I → X) :=
  ∃ c, ∀ i, valid (words (n i) c) (put (f i))

structure Env (I : Type) where
  size : I → Nat
  input : I → Data
  small : bounded size input

variable {Γ : Env I}

def Env.atMap (Γ : Env I) (f : J → I) : Env J :=
  ⟨Γ.size ∘ f,Γ.input ∘ f,⟨Γ.small.choose,fun j => Γ.small.choose_spec (f j)⟩⟩

def Env.on (Γ : Env I) (P : PredV I) := Γ.atMap (Subtype.val (p:=P))

theorem bounded.pair [Store X] [Store Y] {s : I → Nat} {f : I → X} {g : I → Y}
    (a : bounded s f) (b : bounded s g) : bounded s (fun i => (f i,g i)) := by
  obtain ⟨c,h⟩ := a
  obtain ⟨d,k⟩ := b
  exact ⟨max c d, fun i => ⟨(h i).up (words_mono _ (Nat.le_max_left ..)),
    (k i).up (words_mono _ (Nat.le_max_right ..))⟩⟩

def Env.ext (Γ : Env I) {f : I → X} [Store X] (h : bounded Γ.size f) : Env I :=
  ⟨Γ.size,fun i => .pair (Γ.input i) (put (f i)),Γ.small.pair h⟩

end Reach.Alg
