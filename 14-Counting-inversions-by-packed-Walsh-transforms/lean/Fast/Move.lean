module

public import Fast.Window

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

theorem packet_in (before x after : List ℕ) (i B : ℕ) (he : i*B ≤ x.length) :
    (((before++x++after).drop (before.length+i*B)).take
      (B-(B-(x.length-i*B)))) = packet B x i := by
  rw [List.append_assoc,← List.drop_drop,List.drop_left,List.drop_append_of_le_length he,
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  have t : (x.drop (i*B)).take (x.drop (i*B)).length = x.drop (i*B) := List.take_length
  conv => rhs; rw [packet,← t,List.take_take,List.length_drop]
  rw [show B-(B-(x.length-i*B))=min B (x.length-i*B) by omega]

theorem pieces (f g : ℕ → ℕ) (xs : List ℕ) {d k : ℕ} (hd : d < k) :
    ∃ rest, route f g xs k = route f g xs d ++ project f g xs d ++ rest := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [route_succ]
    by_cases h : d=k
    · subst k; exact ⟨[],by simp⟩
    obtain ⟨a,e⟩ := ih (by omega)
    exact ⟨_,by rw [e,List.append_assoc]⟩

def fragPos : E := E.reg 37 * E.reg 13
def fragSize : E := E.reg 13 - (E.reg 13 - (E.reg 34 - fragPos))
def fragOp := append (.reg 36) (E.reg 35 + fragPos) (window (E.reg 33 + fragPos) fragSize)
def move := Code.repeat 37 (E.reg 34 / E.reg 13 + 1) fragOp

/-- Only the target stream and its trailing spare cell can change. -/
structure Moved (q : Modulus) (m u : Heap) (base : ℕ) (xs : List ℕ) : Prop where
  only : Only 3 m u
  holds : Holds q.R q.B (u 3) base xs
  away : ∀ j, j < base ∨ base+xs.length+1 < j → u 3 j=m 3 j

variable {q : Modulus} {a : Inv.Scale} {r : Tape} {m v : Heap}
  {base i : ℕ} {before xs ys after : List ℕ}

structure MoveArgs (base : ℕ) (before xs ys : List ℕ) (r : Tape) : Prop where
  start : r 33 = before.length
  len : r 34 = ys.length
  old : r 35 = xs.length
  dst : r 36 = base

theorem frag_run (h : Fits a q) (f : Setup a q r) (args : MoveArgs base before xs ys r)
    (buf : Buffer q v (before++ys++after)) (hx : Digits q.R xs)
    (hy : Digits q.R (before++ys++after)) (sz : (before++ys++after).length=q.M)
    (room : base+(xs++ys).length+1 < a.s)
    (prev : Moved q m v base (xs++ys.take (i*q.B))) (hi : i*q.B ≤ ys.length) :
    ∃ u, Run a.w a.s fragOp (put r 37 i) v u 200 ∧
      Moved q m u base (xs++ys.take ((i+1)*q.B)) := by
  let prevXs := xs++ys.take (i*q.B)
  let w := packet q.B ys i
  have hh : Digits q.R ys := fun x e => hy x (by simp [e])
  have he : Digits q.R w := (hh.drop _).take _
  have hs : Digits q.R prevXs := hx.append (hh.take _)
  have hl : prevXs.length = xs.length+i*q.B := by simp [prevXs, min_eq_left hi]
  rw [List.length_append,List.length_append] at sz
  rw [List.length_append] at room
  have hM : q.M ≤ a.N := (q.elt_lt (le_refl _)).le.trans h.up
  have hn : i ≤ a.N := (Nat.le_mul_of_pos_right _ q.Bp).trans (by omega)
  have hr : base+prevXs.length+1 < a.s := by omega
  have mode := (f.extend 37 i (by decide)).mode h
  let r1 := put (put r 37 i) 45 base
  let r2 := put r1 46 prevXs.length
  have eb : Eval a.w a.s (put r 37 i) v (.reg 36) base :=
    .regEq (by simp +decide [args.dst]) (a.addr (by omega))
  have et (s : Tape) (ei : s 37 = i) (ef : Mode a q.L q.B s) :
      Eval a.w a.s s v fragPos (i*q.B) :=
    (Eval.regEq ei (a.small hn)).mul ef.eb (a.small (by omega))
  have eg : Eval a.w a.s r1 v (E.reg 35 + fragPos) prevXs.length :=
    ((Eval.regEq (by simp +decide [args.old]) (a.addr (show xs.length < a.s by omega))).add
      (et _ (by simp) (mode.set 45 _ (by decide))) (a.addr (by omega))).change hl.symm
  have ef := (mode.set 45 base (by decide)).set 46 prevXs.length (by decide)
  have ei := et r2 (by simp [r2,r1]) ef
  have ep : Eval a.w a.s r2 v (E.reg 33 + fragPos) (before.length+i*q.B) :=
    (Eval.regEq (by simp +decide [r2,r1,args.start]) (a.small (by omega))).add ei (a.small (by omega))
  have el : Eval a.w a.s r2 v (.reg 34) ys.length :=
    .regEq (by simp +decide [r2,r1,args.len]) (a.small (by omega))
  have ec := ef.eb.sub (ef.eb.sub (el.sub ei))
  have ez := ef.window_eval h buf hy ep ec (by omega) (Nat.sub_le _ _)
  rw [packet_in _ _ _ _ _ hi] at ez
  have run := append_run (t:=200) mode prev.holds hs he (packet_le _ _ _) hr eb eg ez (by decide)
  rw [packet_step,← List.append_assoc]
  refine ⟨_,run,prev.only.thenOf (spilled_only _ _ _ _ _ _),
    spilled_holds prev.holds q.Bp hs he (packet_le _ _ _),?_⟩
  intro j hj
  have hj' : j < base ∨ base+prevXs.length+1 < j := by
    rw [List.length_append] at hj
    exact hj.imp id (fun e => lt_of_le_of_lt (by dsimp [prevXs]; omega) e)
  rw [spilled_out hj',prev.away j hj']

theorem move_run (h : Fits a q) (f : Setup a q r) (args : MoveArgs base before xs ys r)
    (buf : Buffer q m (before++ys++after)) (hx : Digits q.R xs)
    (hy : Digits q.R (before++ys++after)) (sz : (before++ys++after).length=q.M)
    (room : base+(xs++ys).length+1 < a.s) (hc : Holds q.R q.B (m 3) base xs) :
    ∃ u, Run a.w a.s move r m u ((ys.length/q.B+1)*210) ∧ Moved q m u base (xs++ys) := by
  have hn : ys.length ≤ a.N := by
    rw [List.length_append,List.length_append] at sz
    exact le_trans (by omega) ((q.elt_lt (le_refl _)).le.trans h.up)
  have el : Eval a.w a.s r m (.reg 34) ys.length := .regEq args.len (a.small hn)
  have ee := (el.div (f.eb h) q.Bp).add .one (a.linear (by
    have := Nat.div_le_self ys.length q.B; have := a.npos; omega))
  let P (j : ℕ) (v : Heap) := Moved q m v base (xs++ys.take (j*q.B))
  have h0 : P 0 m := by
    simp only [P,zero_mul,List.take_zero,List.append_nil]
    exact ⟨Only.same _ _,hc,fun _ _ => rfl⟩
  obtain ⟨v,hv,p⟩ := Run.loopState (i:=37) (p:=fragOp) P 200 ee h0
    (fun j hj u hu => frag_run h f args (buf.keep (hu.only 5 (by decide))) hx hy sz room hu
      ((Nat.le_div_iff_mul_le q.Bp).mp (by omega)))
    (t:=(ys.length/q.B+1)*210) (by change 5+2+2*(ys.length/q.B+1)+(ys.length/q.B+1)*200 ≤ _; linarith [Nat.zero_le (ys.length/q.B)])
  have e : ys.length ≤ (ys.length/q.B+1)*q.B :=
    ((Nat.div_lt_iff_lt_mul q.Bp).mp (Nat.lt_succ_self _)).le
  simp only [P,List.take_of_length_le e] at p
  exact ⟨_,hv,p⟩

end Fast.Tab
