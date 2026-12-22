module

public import DynamicLIS.Machine

@[expose] public section

/-! A pair is one immutable two-word allocation. A register holds a
tagged integer, a key atom, or an address. The unused part of a
region is arbitrary and need not be initialized. -/
set_option autoImplicit false
namespace DynamicLIS.Machine

variable {K : Type}

def Heap.push (h : Heap K) (p q : Ref K) : Heap K :=
  ⟨h.used+1,fun i => if i=h.used then (p,q) else h.read i⟩

def Keeps (h h' : Heap K) := h.used≤h'.used ∧ ∀ i,i<h.used → h'.read i=h.read i

inductive At (h : Heap K) : Ref K → Value K → Prop where
  | num (x) : At h (.num x) (.num x)
  | key (x) : At h (.key x) (.key x)
  | pair {i p q a b} : i<h.used → h.read i=(p,q) → At h p a → At h q b →
      At h (.ptr i) (.pair a b)

variable {h g l : Heap K} {p q : Ref K} {a b : Value K}

theorem Keeps.refl (h : Heap K) : Keeps h h := ⟨Nat.le_refl _,fun _ _ => rfl⟩

theorem Keeps.trans (e : Keeps h g) (e' : Keeps g l) : Keeps h l :=
  ⟨Nat.le_trans e.1 e'.1,fun i hi =>
    (e'.2 i (Nat.lt_of_lt_of_le hi e.1)).trans (e.2 i hi)⟩

theorem Heap.keeps (h : Heap K) (p q : Ref K) : Keeps h (h.push p q) := by
  refine ⟨Nat.le_succ _,?_⟩
  intro i hi
  simp [push,Nat.ne_of_lt hi]

theorem At.keep (ha : At h p a) (e : Keeps h g) : At g p a := by
  induction ha with
  | num => exact .num _
  | key => exact .key _
  | pair hi he _ _ ih ij =>
    exact .pair (Nat.lt_of_lt_of_le hi e.1) ((e.2 _ hi).trans he) ih ij

theorem At.push (ha : At h p a) (hb : At h q b) :
    At (h.push p q) (.ptr h.used) (.pair a b) :=
  .pair (Nat.lt_succ_self _) (by simp [Heap.push])
    (ha.keep (h.keeps p q)) (hb.keep (h.keeps p q))

theorem At.truth (ha : At h p a) : p.truth=a.truth := by cases ha <;> rfl

theorem At.unique (ha : At h p a) (hb : At h p b) : a=b := by
  induction ha generalizing b with
  | num | key => cases hb;rfl
  | pair _ he _ _ ih ij =>
    cases hb with
    | pair _ hf hu hv =>
      rw [he] at hf
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hf
      rw [ih hu,ij hv]

theorem At.bounded {W : Nat} (ha : At h p a) (hw : Fits W a) :
    match p with
    | .num x => x.natAbs≤W
    | .key _ => True
    | .ptr i => i<h.used := by
  cases ha with
  | num => exact hw
  | key => trivial
  | pair hi => exact hi

variable [LT K] [DecidableLT K]

omit [LT K] [DecidableLT K] in
theorem reg_bool (h : Heap K) (v : Bool) : At h (.ofBool v) (.ofBool v) := .num _

theorem Op.refines (op : Op) (ha : At h p a) :
    At h (op.register h p) (op.apply a) := by
  cases ha with
  | num | key => cases op <;> first | exact .num _ | exact .key _
  | @pair i p q a b hi he hp hq =>
    cases op
    · exact .pair hi he hp hq
    · exact .num _
    · exact .num _
    · simp only [register,he,regPair];exact hp
    · simp only [register,he,regPair];exact hq
    · exact .num _
    · exact .num _
    all_goals
      simp only [register,he]
      cases hp <;> cases hq <;> exact .num _

end DynamicLIS.Machine
