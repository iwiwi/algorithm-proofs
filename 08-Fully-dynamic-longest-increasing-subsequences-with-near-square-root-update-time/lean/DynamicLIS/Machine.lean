module

public import DynamicLIS.Spec

@[expose] public section

/-! A uniform comparison machine with persistent pairs. Programs are
finite trees. Every instruction has a fixed set of operands. An integer
operation cannot return a result outside the stated word limit. -/
set_option autoImplicit false
namespace DynamicLIS.Machine

inductive Value (K : Type) where
  | num : Int → Value K
  | key : K → Value K
  | pair : Value K → Value K → Value K

variable {K : Type}

def Value.ofBool (b : Bool) : Value K := .num (if b then 1 else 0)

def Value.word (W : Nat) : Value K → Prop
  | .num x => x.natAbs≤W
  | .key _ => True
  | .pair _ _ => True

def Fits (W : Nat) : Value K → Prop
  | .num x => x.natAbs≤W
  | .key _ => True
  | .pair a b => Fits W a ∧ Fits W b

def Value.truth : Value K → Bool
  | .num z => decide (z≠0)
  | _ => true

inductive Op where
  | copy | zero | one | left | right | isPair | isKey
  | add | sub | mul | half | le | lt | eq | lessKey
  deriving DecidableEq, Repr

variable [LT K] [DecidableLT K]

def Op.apply (op : Op) (v : Value K) : Value K :=
  match op,v with
  | .copy,x => x
  | .zero,_ => .num 0
  | .one,_ => .num 1
  | .left,.pair a _ => a
  | .right,.pair _ b => b
  | .isPair,.pair .. => .num 1
  | .isKey,.key _ => .num 1
  | .add,.pair (.num a) (.num b) => .num (a+b)
  | .sub,.pair (.num a) (.num b) => .num (a-b)
  | .mul,.pair (.num a) (.num b) => .num (a*b)
  | .half,.num a => .num (a/2)
  | .le,.pair (.num a) (.num b) => .ofBool (decide (a≤b))
  | .lt,.pair (.num a) (.num b) => .ofBool (decide (a<b))
  | .eq,.pair (.num a) (.num b) => .ofBool (decide (a=b))
  | .lessKey,.pair (.key a) (.key b) => .ofBool (decide (a<b))
  | _,_ => .num 0

/-- An instruction copying an existing register creates no integer.
All other results are checked against the same numerical bound. -/
def Op.guard (op : Op) (W : Nat) (v : Value K) : Prop :=
  match op with
  | .copy | .left | .right => True
  | _ => (op.apply v).word W

inductive Code where
  | op : Op → Code
  | thenDo : Code → Code → Code
  | pair : Code → Code → Code
  | branch : Code → Code → Code → Code
  | fix : Code → Code
  | again : Code
  deriving DecidableEq, Repr

/-- The second code parameter is the current procedure body. Each
node descent and control-stack return is charged once. -/
inductive Exec (W : Nat) : Code → Code → Value K → Value K → Nat → Prop where
  | op {self x} (o : Op) : o.guard W x → Exec W self (.op o) x (o.apply x) 1
  | seq {self a b x y z t u} :
    Exec W self a x y t → Exec W self b y z u → Exec W self (.thenDo a b) x z (t+u+2)
  | pair {self a b x y z t u} :
    Exec W self a x y t → Exec W self b x z u →
    Exec W self (.pair a b) x (.pair y z) (t+u+3)
  | yes {self a b c x y z t u} :
    Exec W self a x y t → y.truth=true → Exec W self b x z u →
    Exec W self (.branch a b c) x z (t+u+2)
  | no {self a b c x y z t u} :
    Exec W self a x y t → y.truth=false → Exec W self c x z u →
    Exec W self (.branch a b c) x z (t+u+2)
  | fix {self a x y t} : Exec W a a x y t → Exec W self (.fix a) x y (t+1)
  | again {self x y t} : Exec W self self x y t → Exec W self .again x y (t+1)

variable {W t u : Nat} {self a b c : Code} {x y z : Value K}

theorem Exec.pos (h : Exec W self a x y t) : 0<t := by cases h <;> omega

omit [LT K] [DecidableLT K] in
theorem Fits.word (h : Fits W x) : x.word W := by
  cases x <;> simp_all [Fits,Value.word]

theorem Op.ok (op : Op) (h : Fits W x) (hw : op.guard W x) :
    Fits W (op.apply x) := by
  cases op <;> cases x <;> simp_all [Op.guard,Op.apply,Fits,Value.word]
  all_goals
    rename_i a b
    cases a <;> cases b <;> simp_all [Fits,Value.ofBool]

theorem Exec.safe (h : Exec W self a x y t) (hx : Fits W x) : Fits W y := by
  induction h with
  | op o hw => exact o.ok hx hw
  | seq _ _ ih ij => exact ij (ih hx)
  | pair _ _ ih ij => exact ⟨ih hx,ij hx⟩
  | yes _ _ _ _ ih | no _ _ _ _ ih => exact ih hx
  | fix _ ih | again _ ih => exact ih hx

def Runs (W : Nat) (self a : Code) (x y : Value K) (budget : Nat) :=
  ∃ t,Exec W self a x y t ∧ t≤budget

theorem Runs.weaken (h : Runs W self a x y t) (hle : t≤u) : Runs W self a x y u := by
  obtain ⟨k,hk,he⟩ := h
  exact ⟨k,hk,Nat.le_trans he hle⟩

theorem Runs.seq (ha : Runs W self a x y t) (hb : Runs W self b y z u) :
    Runs W self (.thenDo a b) x z (t+u+2) := by
  obtain ⟨k,hk,he⟩ := ha
  obtain ⟨l,hl,hf⟩ := hb
  exact ⟨_,.seq hk hl,by omega⟩

theorem Runs.pair (ha : Runs W self a x y t) (hb : Runs W self b x z u) :
    Runs W self (.pair a b) x (.pair y z) (t+u+3) := by
  obtain ⟨k,hk,he⟩ := ha
  obtain ⟨l,hl,hf⟩ := hb
  exact ⟨_,.pair hk hl,by omega⟩

theorem Runs.yes (ha : Runs W self a x y t) (ht : y.truth=true) (hb : Runs W self b x z u) :
    Runs W self (.branch a b c) x z (t+u+2) := by
  obtain ⟨k,hk,he⟩ := ha
  obtain ⟨l,hl,hf⟩ := hb
  exact ⟨_,.yes hk ht hl,by omega⟩

theorem Runs.no (ha : Runs W self a x y t) (ht : y.truth=false) (hc : Runs W self c x z u) :
    Runs W self (.branch a b c) x z (t+u+2) := by
  obtain ⟨k,hk,he⟩ := ha
  obtain ⟨l,hl,hf⟩ := hc
  exact ⟨_,.no hk ht hl,by omega⟩

end DynamicLIS.Machine
