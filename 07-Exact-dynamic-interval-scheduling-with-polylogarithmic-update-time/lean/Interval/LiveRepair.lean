module

public import Interval.LiveAssemble

@[expose] public section

namespace Interval.Live
open Direct
open Direct.Rope Retention Score
variable {τ : Domain}


/-- Scratch command and recursion records are charged even when never
retained. Ticks for read-only searches use one reusable path stack. -/
structure Patch (τ : Domain) where
  page : Table τ
  work : Nat
  heap : Nat

def compile (s : Input τ) (bc : Batch τ) : Patch τ :=
  let m := gather bc.leaves bc.leaves bc.actions
  let res := assemble m.plan s
  ⟨res.out,1+bc.time+m.ticks+res.steps,1+2*m.ticks+res.steps⟩

def repair (w : Params) (b : Point τ) (test : DecideAt τ) (clock : Tick.Price τ)
    (s : Input τ) := compile s (emit test clock (fuel w) .bot b [])

variable {X : Times τ} {a b n r B z : Nat} {p q : Pool} {f : Fresh} {A : List Nat}
  {F M : Picture} {s : Input τ} {plan : Plan τ} {t : Rope τ} {w : Params}
  {test : DecideAt τ} {clock : Tick.Price τ} {why : Nat → Prop}
  {batch : Batch τ} {x : Point τ}

theorem divides_count (h : Divides X p f A F M a b n plan) : a+n ≤ b := by
  induction h <;> omega

theorem count_width (h : Shows X F a b t) : a+runs t ≤ b := by
  induction h with
  | run ab => exact ab
  | fork _ _ _ _ il ir => simp only [Rope.fork,runs]; omega

theorem enough (h : Bulk n r z) : n ≤ z := by
  induction h <;> omega

theorem linear_bill (h : Bulk n r z) (range : r + 4*n ≤ 7*(B+1))
    (small : B+1 < 2^depth w) : z ≤ n*(14*line w) := by
  have price := h.by_height _ range
  have bound : (7*(B+1)+2).log2 ≤ depth w+3 := by
    have a : 7*(B+1)+2 ≤ 2^(depth w + 3) := by rw [Nat.pow_add]; omega
    have b := Nat.log2_self_le (show 7*(B+1)+2 ≠ 0 by omega)
    exact Nat.le_of_not_gt (fun gt => Nat.not_lt_of_ge (Nat.le_trans b a)
      (Nat.pow_lt_pow_of_lt (by decide) gt))
  have lim : 1+((7*(B+1)+2).log2+2) ≤ 14*line w := by unfold line depth at *; omega
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right ..) price) (Nat.mul_le_mul_left n lim)

structure Compiled (X : Times τ) (p : Pool) (f : Fresh) (A : List Nat)
    (B n r : Nat) (before : Nat) (out : Patch τ) : Prop where
  good : Sheet X p f A 0 (B+1) out.page
  charge : ∃ z, Bulk n r z ∧ out.heap ≤ 4096*z ∧ out.work ≤ before + 4096*z

theorem compile_ok (ord : Sorted p) (src : Source X p f F M 0 (B+1) s)
    (span : Spans X p f A F M 0 (B+1) batch.actions)
    (len : batch.actions.length = batch.leaves) (pos : 0 < batch.leaves) :
    Compiled X p f A B batch.leaves s.size batch.time (compile s batch) := by
  have res := span.median len pos (Nat.le_refl _) []
  rw [List.append_nil] at res
  obtain ⟨d,_,work⟩ := res
  obtain ⟨good,_,z,alg,pay⟩ := d.assemble_ok ord src
  have := enough alg
  refine ⟨good,z,alg,?_,?_⟩ <;> simp only [compile] <;> omega

structure Repaired (X : Times τ) (w : Params) (p : Pool) (f : Fresh) (A : List Nat)
    (B r : Nat) (why : Nat → Prop) (v : Patch τ) : Prop where
  good : Sheet X p f A 0 (B+1) v.page
  charged : ∃ n z, n ≤ 1 + tally why 0 B ∧ Bulk n r z ∧
    v.heap ≤ 4096*z ∧ v.work ≤ 60000*line w*n

theorem Correct.repair_ok (world : World w X) (ok : x.Ok X) (ord : Sorted p)
    (src : Source X p f F M 0 (x.val X+1) s)
    (cert : Correct X (x.val X) p f A F M why test) (price : Priced w clock) :
    Repaired X w p f A (x.val X) s.size why (repair w x test clock s) := by
  obtain ⟨small,room⟩ := world.width ok
  have o := cert.emit_ok price (x:=.bot) True.intro ok (Nat.zero_le _) (Nat.le_refl _)
    (by simpa [Point.val] using! room : x.val X < (Point.bot (τ:=τ)).val X + fuel w) []
  let bc := emit test clock (fuel w) .bot x []
  obtain ⟨xs,span,len,e⟩ := o.body
  rw [List.append_nil] at e
  subst xs
  obtain ⟨good,z,alg,hp,pay⟩ := compile_ok ord src span len o.pos
  have c := o.cuts
  rw [Point.val] at c
  refine ⟨good,_,z,c,alg,hp,?_⟩
  have size : s.size ≤ 3*(x.val X+1) := by
    have := count_width src.mask.valid
    have := count_width src.full.valid
    have := count_width src.base.valid
    unfold Input.size cells
    omega
  have ne := span.median len o.pos (Nat.le_refl _) []
  have leaves : bc.leaves ≤ x.val X+1 := by
    have := divides_count ne.1
    rw [Point.val,Nat.zero_add] at this
    exact this
  have h := linear_bill alg (by change s.size+4*bc.leaves ≤ _; omega) small
  have := o.work
  have hp : 1*bc.leaves ≤ line w * bc.leaves :=
    Nat.mul_le_mul_right _ (Nat.succ_pos _)
  rw [Nat.mul_comm _ (14*line w),Nat.mul_assoc] at h
  rw [Nat.mul_comm _ (2*_)] at this
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc] at this hp
  unfold bc at hp
  unfold repair
  rw [Nat.mul_assoc]
  omega

end Interval.Live
