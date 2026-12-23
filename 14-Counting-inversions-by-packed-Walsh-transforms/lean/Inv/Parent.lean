module

public import Inv.Copy

@[expose] public section
namespace Inv.RAM
open E

def parentCode : Code :=
  .bind 17 (4*(reg 16 * reg 15)) <|
  .bind 18 (reg 17 + 2*reg 15) rowCode

def levelCode : Code := .repeat 16 (reg 3 / reg 15) parentCode

structure LevelArgs (q : Scale) (b a : Nat) (r : Tape) : Prop extends Config q r where
  threshold : r 14 = a
  size : r 15 = b*(a*2)

variable {q : Scale} {m v u : Heap} {r : Tape} {b a p t i j : Nat}
  {xs : List Nat}

theorem child_size (b a : Nat) : b*(a*2) = 2*(b*a) := by
  rw [← Nat.mul_assoc, Nat.mul_comm _ 2]

theorem parent_area (lay : Level q b (a*2) p) (hi : i < p) :
    Area q (place i (b*(a*2))) (b*a) := by
  refine ⟨lay.next.sp,(child_size b a) ▸ lay.size,?_⟩
  have h := lay.limit hi
  rw [show 4*(b*(a*2)) = 8*(b*a) by rw [child_size]; omega] at h
  exact h

theorem parent_portion (lay : Level q b (a*2) p) (hi : i < p)
    (hp : xs.Perm (List.range q.N)) : Portion q a (b*a) (row xs b (a*2) i) := by
  refine ⟨lay.digits _ _,?_,?_⟩
  · rw [child_low _ _ _ _ lay.next.ap,lay.next.length hp (by omega)]; exact Nat.le_refl _
  · rw [← upper_length,child_high _ _ _ _ lay.next.ap,lay.next.length hp (by omega)]; exact Nat.le_refl _

theorem runParent (args : LevelArgs q b a r) (lay : Level q b (a*2) p)
    (hi : i < p) (ri : r 16 = i) (hp : xs.Perm (List.range q.N))
    (hc : Holds q.R q.L (m 3) (place i (b*(a*2))) (row xs b (a*2) i))
    (ht : Table q m) (hb : m 1 0 ≤ q.N*q.N) :
    ∃ v, Run q.w q.s parentCode r m v (240*(b*(a*2)/q.L+1)) ∧
      Stable q m v ∧
      Region m v (place i (b*(a*2))) (place (i+1) (b*(a*2))) ∧
      Splitting q a (place i (b*(a*2))) (b*a) (m 1 0) v (row xs b (a*2) i) := by
  let base := place i (b*(a*2))
  have ar := parent_area lay hi
  have hd := lay.digit
  have ha := lay.next.ap
  have ei : Eval q.w q.s r m (reg 16) i := .regEq ri (q.small (Nat.le_trans (by omega) lay.pn))
  have eb := placeEval lay hi ei (.regEq args.size (q.small lay.size))
  have left : base < q.s := by have := ar.left; unfold base; omega
  have right : base+4*(b*a) < q.s := by have := ar.right; unfold base; omega
  have er : Eval q.w q.s (put r 17 base) m (reg 17 + 2*reg 15) (base+4*(b*a)) := by
    have es : Eval q.w q.s (put r 17 base) m (reg 15) (b*(a*2)) :=
      .regEq (by simp +decide [args.size]) (q.small lay.size)
    have e4 := ((Eval.two (q:=q)).mul es (by
      rw [Nat.two_mul]; exact Scale.addN q lay.size lay.size))
    have e4' := e4.change (show 2*(b*(a*2)) = 4*(b*a) by rw [child_size]; omega)
    exact (Eval.regEq put_eq (q.addr left)).add e4' (q.addr right)
  have hrow : RowArgs q a base (b*a) (put (put r 17 base) 18 (base+4*(b*a))) := by
    refine ⟨(args.toConfig.extend 17 _ (by decide)).extend 18 _ (by decide),?_,?_,?_,?_⟩
      <;> simp +decide [args.threshold,args.size,child_size]
  obtain ⟨v,hv,hs,hr,hf⟩ := runRow hrow ar (by omega)
    ((lay.length hp hi).trans (child_size b a)) (parent_portion lay hi hp) hc ht hb
  refine ⟨v, (Run.bind eb (.bind er hv)).more ?_,hs,?_,hf⟩
  · change 5 + (5 + 220*(2*(b*a)/q.L+1) + 1) + 1 ≤ _
    rw [child_size]
    generalize 2*(b*a)/q.L = y
    omega
  · rw [place_next,show 4*(b*(a*2)) = 8*(b*a) by rw [child_size]; omega]
    exact hr

end Inv.RAM
