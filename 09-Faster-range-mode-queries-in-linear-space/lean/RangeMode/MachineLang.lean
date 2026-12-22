module

public import RangeMode.MachinePath

@[expose] public section

namespace RangeMode.Machine
open RAM

def user (i : Nat) := if i < 4 then i else 2*i

def temp (k : Nat) := 2*k+5

theorem split_reg (i k : Nat) : user i ≠ temp k := by
  unfold user temp
  split <;> omega

theorem user_inj {i j : Nat} : user i = user j ↔ i = j := by
  unfold user
  split <;> split <;> omega

theorem temp_ne {i j : Nat} (h : i < j) : temp i ≠ temp j := by
  unfold temp; omega

def Same (r m : Tape) (s : State) : Prop := (∀ i, s.reg (user i) = r i) ∧ s.mem = m

theorem Same.init (xs : List Nat) (m : Tape) (h : xs.length ≤ 4) :
    Same (RAM.init xs m).reg m (RAM.init xs m) := by
  refine ⟨?_,rfl⟩
  intro j
  dsimp only [RAM.init,user]
  split
  · rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem Same.aux {r m s} (h : Same r m s) (pc k x : Nat) :
    Same r m ⟨pc,put s.reg (temp k) x,s.mem⟩ := by
  exact ⟨fun i => by simp only [put,ite_eq_right (split_reg i k), h.1],h.2⟩

theorem Same.dest {r m s} (h : Same r m s) (pc i x : Nat) :
    Same (put r i x) m ⟨pc,put s.reg (user i) x,s.mem⟩ := by
  exact ⟨fun j => by simp only [put,user_inj,h.1],h.2⟩

theorem Same.branch {r m s} (h : Same r m s) (pc : Nat) :
    Same r m ⟨pc,s.reg,s.mem⟩ := h

inductive Bin where
  | add | sub | mul | div | rem | shift

def Bin.value : Bin → Nat → Nat → Nat
  | .add => fun x y => x+y
  | .sub => fun x y => x-y
  | .mul => fun x y => x*y
  | .div => fun x y => x/y
  | .rem => fun x y => x%y
  | .shift => fun x y => x/2^y

def Bin.op : Bin → Op
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .rem => .rem
  | .shift => .shr

def Bin.good (M : Nat) (a : Bin) (x y : Nat) :=
  (a ≠ .shift → a.value x y < M) ∧ (a = .sub → y ≤ x)

theorem Bin.sound {M w a x y} (hg : Bin.good M a x y) (hw : M ≤ 2^w) (hx : x < 2^w) :
    a.op.apply w x y = a.value x y := by
  obtain ⟨hb,h⟩ := hg
  by_cases hs : a = .shift
  · subst a
    change (if y < w then x >>> y else 0) % 2^w = x / 2^y
    split
    · rw [Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt
        (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)]
    · rename_i hge
      rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hge))),Nat.zero_mod]
  have ht := Nat.lt_of_lt_of_le (hb hs) hw
  cases a
  · exact Nat.mod_eq_of_lt ht
  · have ha := h rfl
    change x-y < 2^w at ht
    change (x+2^w-y) % 2^w = x-y
    rw [show x+2^w-y = (x-y)+2^w by omega,Nat.add_mod_right,Nat.mod_eq_of_lt ht]
  · exact Nat.mod_eq_of_lt ht
  · exact Nat.mod_eq_of_lt ht
  · exact Nat.mod_eq_of_lt ht
  · exact False.elim (hs rfl)

inductive Exp where
  | lit (a : Nat)
  | reg (i : Nat)
  | read (a : Exp)
  | calc (a : Bin) (x y : Exp)

def Exp.val (r m : Tape) : Exp → Nat
  | .lit x => x
  | .reg i => r i
  | .read a => m (a.val r m)
  | .calc a x y => a.value (x.val r m) (y.val r m)

def Exp.ok (M : Nat) (r m : Tape) : Exp → Prop
  | .lit x => x < M
  | .reg _ => True
  | .read a => a.ok M r m ∧ a.val r m < M
  | .calc a x y => x.ok M r m ∧ y.ok M r m ∧ a.good M (x.val r m) (y.val r m)

/-- Copy via bitwise OR. It works even for a key using the full word. -/
def copy (d i : Nat) := Instr.binary .bor d i i

theorem copy_eq {w s} (v : Valid w s) (d i : Nat) :
    exec w s (copy d i) = ⟨s.pc+1,put s.reg d (s.reg i),s.mem⟩ := by
  simp [copy,exec,Op.apply,Nat.mod_eq_of_lt (v.1 i)]

def Exp.code (k : Nat) : Exp → Program
  | .lit x => [.const (temp k) x]
  | .reg i => [copy (temp k) (user i)]
  | .read x => x.code k ++ [.load (temp k) (temp k)]
  | .calc b x y => x.code k ++ (y.code (k+1) ++
      [.binary b.op (temp k) (temp k) (temp (k+1))])

end RangeMode.Machine
