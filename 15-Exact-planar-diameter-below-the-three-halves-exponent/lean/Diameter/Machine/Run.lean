module

public import Diameter.Machine.Program

@[expose] public section

/-!
# Uniform execution on the entire class

The cutoff is used in a proof about constants. The driver only tests
a quotient of the binary logarithm. The finite maximum below the
cutoff is over triples of dimensions, independent of the map and the
lengths. Neither constant is stored in the program.
-/

namespace Diameter.Instance
open Machine Analysis

variable {n h f : Nat} (g : Instance n h f) (l : g.Legal)

def pack : Code :=
  .op .pair (.op .left .env (.lit 0))
    (.op .join (.op .right .env (.lit 0)) (.lit 0))

def answer (d : Int) (xs : List Int) := Word.pair (.int d) (.seq (xs.map Word.int))

theorem list_eq {xs : List Int} {ws : List Word} {k : Nat}
    (p : Rows (Shape.int.atGrade k) xs ws) : ws = xs.map Word.int := by
  induction p with
  | nil => rfl
  | @cons x w _ _ e _ ih =>
    change w = Word.int x at e
    rw [List.map_cons,e,ih]

theorem packed {v : Word} {x : Int × List Int} {k : Nat}
    (z : (Shape.int.prod Shape.int.list).atGrade k x v) :
    Machine.Runs pack v (answer x.1 x.2) 9 := by
  have e : v.left = .int x.1 := z.1
  have w : v.right.list = x.2.map Word.int := list_eq (k:=k) z.2
  have l : Machine.Runs (.op .left .env (.lit 0)) v v.left 3 := .op .env .lit
  have r : Machine.Runs (.op .right .env (.lit 0)) v v.right 3 := .op .env .lit
  have j : Machine.Runs (.op .join (.op .right .env (.lit 0)) (.lit 0))
      v (.seq (v.right.list ++ [])) 5 := .op r .lit
  have a : Machine.Runs pack v (.pair v.left (.seq (v.right.list ++ []))) 9 := .op l j
  rw [e,w,List.append_nil] at a
  exact a

def program : Code := .enter (.enter parse.machineCode solve.machineCode) pack

def rate : Nat := plus (parse.machineRate 0) (solve.machineRate (parse.machineRate 0))+10

theorem time_empty (r w : Nat) : time r w (emptyBill + emptyBill) = (r+1)*(w+1) := rfl

def Solves (p : Code) (r : Nat) :=
  ∀ {n h f : Nat} (g : Instance n h f) (l : g.Legal),
    let a := g.solve l
    Machine.Runs p g.input (answer a.out.1 a.out.2) ((r+1)*(a.work+1))

theorem join (p : Code) (r : Nat)
    (pass : ∀ {n h f : Nat} (g : Instance n h f) (l : g.Legal) (s : Word),
      Shape.nat.atGrade (parse.machineRate 0) n (s.atPos 0) →
      Shape.nat.atGrade (parse.machineRate 0) h (s.atPos 1) →
      Shape.nat.atGrade (parse.machineRate 0) f (s.atPos 2) →
      (Instance.machineShape n h f).atGrade (parse.machineRate 0) g (s.atPos 3) →
      Paid (Shape.int.prod Shape.int.list).meter (g.solve l)
        r p s (g.solve l).work emptyBill) :
    Solves (.enter (.enter parse.machineCode p) pack) (plus (parse.machineRate 0) r+10) := by
  intro n h f g l
  have t := g.parse_input.enter (Shape.int.prod Shape.int.list).meter (g.solve l)
    (l:=r) (u:=p) (r:=(g.solve l).work) (e:=emptyBill) (fun s a =>
      pass g l s a.1 a.2.1 a.2.2.1 a.2.2.2.1)
  rw [Nat.zero_max] at t
  obtain ⟨v,m,z⟩ := t rfl
  rw [time_empty] at m
  refine .more (.enter m (packed z)) ?_
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  omega

theorem executes :
    Solves program (plus (parse.machineRate 0) (solve.machineRate (parse.machineRate 0))+10) :=
  join solve.machineCode (solve.machineRate (parse.machineRate 0))
    (fun g l => solve.machinePaid g l (parse.machineRate 0))

def peakUpTo (w : Nat → Nat) : Nat → Nat
  | 0 => w 0
  | i+1 => max (w (i+1)) (peakUpTo w i)

theorem covers (w : Nat → Nat) {i j : Nat} (h : i ≤ j) : w i ≤ peakUpTo w j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero h
    exact Nat.le_refl _
  | succ j ih =>
    rw [peakUpTo]
    by_cases e : i = j+1
    · rw [e]; exact Nat.le_max_left ..
    exact Nat.le_trans (ih (by omega)) (Nat.le_max_right ..)

def finiteBound (N : Nat) :=
  peakUpTo (fun i => peakUpTo (fun j => peakUpTo
    (fun t => startup i j t + basicFee i j) (6*N+1)) (6*N)) N

include l

theorem positive : 0 < n := by
  by_cases p : h = 0
  · rw [(l.embedding p).1]; decide
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) (g.map.vertex ⟨0,Nat.pos_of_ne_zero p⟩).isLt

theorem bounded {N : Nat} (a : n ≤ N) :
    startup n h f + basicFee n h ≤ finiteBound N := by
  have j : h ≤ 6*N := by
    by_cases p : h = 0
    · rw [p]; exact Nat.zero_le _
    exact Nat.le_trans (g.few l (Nat.pos_of_ne_zero p)) (Nat.mul_le_mul_left _ a)
  have t : f ≤ 6*N+1 := by have := l.euler; have := g.positive l; omega
  let row := fun i j => peakUpTo (fun x => startup i j x + basicFee i j) (6*N+1)
  exact Nat.le_trans (covers (fun x => startup n h x + basicFee n h) t)
    (Nat.le_trans (covers (row n) j) (covers (fun i => peakUpTo (row i) (6*N)) a))


omit l

theorem absorb {x n a b r p q : Nat} (pos : 0 < n) (row : 0 < b)
    (cost : x^p ≤ b^p*n^q) (access : a = (r+1)*(x+1)) :
    a^p ≤ ((r+1)*2*b)^p*n^q := by
  have cap : max x 1 ^ p ≤ b^p*n^q := by
    by_cases z : x = 0
    · rw [z,Nat.zero_max,Nat.one_pow]
      exact Nat.mul_pos (Nat.pow_pos row) (Nat.pow_pos pos)
    rwa [Nat.max_eq_left (Nat.pos_of_ne_zero z)]
  have one : x+1 ≤ 2*max x 1 := by omega
  have bound : a ≤ (r+1)*2*max x 1 := by
    rw [access,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ one
  refine Nat.le_trans (Nat.pow_le_pow_left bound p) ?_
  rw [Nat.mul_pow,Nat.mul_pow ((r+1)*2) b,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ cap


/-- Compiling the resource inequality for each of the three ranges.
The large constant is never constructed inside the program. -/
def constant (r F : Nat) :=
  let c := (r+1)*2*(F+1)
  max (c^6784) (max (c^3328) (c^2176))

set_option exponentiation.threshold 11000 in
theorem positive_constant (r F : Nat) : 0 < constant r F :=
  Nat.lt_of_lt_of_le (Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos r)
    (by decide)) (Nat.succ_pos F))) (Nat.le_max_left ..)

set_option exponentiation.threshold 11000 in
theorem bounds {F x n W : Nat} (r : Nat) (pos : 0 < n)
    (big : enough n → Power (base n) x (timeBudget n W))
    (small : ¬enough n → x ≤ F) :
    Within n W (constant r F) ((r+1)*(x+1)) := by
  let c := (r+1)*2*(F+1)
  have one {a b : Nat} (cap : c^a ≤ constant r F)
      (rate : enough n → timeBudget n W*a ≤ E*b) :
      ((r+1)*(x+1))^a ≤ constant r F*n^b := by
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ cap)
    apply absorb (r:=r) (b:=F+1) pos (Nat.succ_pos F) _ rfl
    by_cases t : enough n
    · apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos F)))
      apply Nat.le_trans (Nat.pow_le_pow_left (big t).out a)
      apply Nat.le_trans _ (Nat.pow_le_pow_left (lower t) b)
      rw [←Nat.pow_mul,←Nat.pow_mul]
      exact Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide) (capacious t).two) (rate t)
    exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_trans (small t) (Nat.le_succ F)) a)
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos pos))
  refine ⟨one (Nat.le_max_left ..) ?_,?_,?_⟩
  · intro
    unfold timeBudget
    scale_cases (base n) W <;> decide
  · intro cost
    apply one (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..))
    intro t
    have h := loss_middle t cost
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (Nat.add_le_add_left h solverBudget) 26800))
    decide
  intro cost
  apply one (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
  intro t
  rw [timeBudget,loss_zero t cost]
  decide

theorem uniform {p : Code} {r : Nat} (ev : Solves p r)
    (N : Nat) (cut : ∀ {i}, N ≤ i → enough i) :
    ∃ (C : Nat), 0 < C ∧
      ∀ {n h f : Nat} (g : Instance n h f), g.Legal →
        ∃ (d : Int) (xs : List Int) (t : Nat),
          Machine.Runs p g.input (.pair (.int d) (.seq (xs.map Word.int))) t ∧
          IsDiameter g.graph (some d) ∧ IsReport g.graph d xs ∧
          Within n g.ceiling C t := by
  refine ⟨constant r (finiteBound N),positive_constant ..,?_⟩
  intro n h f g l
  refine ⟨_,_,_,ev g l,(g.correct l).1,(g.correct l).2,bounds r (g.positive l) ?_ ?_⟩
  · intro b
    exact (g.large_bound l b).lift (capacious b).two (Nat.add_le_add_left (by decide) _)
  intro b
  have small : n ≤ N := Nat.le_of_lt (Nat.lt_of_not_ge (fun p => b (cut p)))
  exact Nat.le_trans (g.small_bound l b) (g.bounded l small)

end Diameter.Instance
