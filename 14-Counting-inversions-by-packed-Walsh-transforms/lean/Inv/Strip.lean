module

public import Inv.LevelLoop

@[expose] public section
namespace Inv.RAM
open E

def bitCode : Code :=
  .bind 14 (pow2 (reg 9 - (reg 13 + 1))) <|
  .bind 15 (reg 8 * (reg 14 * 2)) levelCode

def stripCode : Code := groupCode ▷ .repeat 13 (reg 9) bitCode

variable {q : Scale} {m v u : Heap} {r : Tape} {b a p i d : Nat}
  {xs ys : List Nat}

theorem geo (d : Nat) : total d (fun i => 2^i) + 1 = 2^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [total_succ, Nat.pow_succ]
    omega

theorem budget (lay : Level q b (2^d) p) (hd : d ≤ q.L) :
    (reg 9).cost + 2 + 2*d + total d (fun i => (2^i*p + q.N/q.L)*280) ≤ 570*q.N := by
  rw [total_pull,total_add,total_pull d (fun i => 2^i) p,total_const]
  have h1 : (total d (fun i => 2^i))*p ≤ q.N := by
    have h := geo d
    have ha : 2^d ≤ b*2^d := Nat.le_mul_of_pos_left _ lay.bp
    rw [Nat.mul_comm, ← lay.cover]
    exact Nat.mul_le_mul_left _ (by omega)
  have h2 : d*(q.N/q.L) ≤ q.N :=
    Nat.le_trans (Nat.mul_le_mul_right _ hd) (Nat.mul_div_le _ _)
  have := q.lkn
  change 1 + 2 + 2*d + _ ≤ _
  omega

/-- A row layout after the first i bits of a strip of width d. The fixed
reference heap is the one just after grouping. -/
structure AtBit (q : Scale) (b d p : Nat) (m : Heap) (xs : List Nat)
    (i : Nat) (u : Heap) : Prop extends Stable q m u where
  lay : Level q b (2^(d-i)) (2^i*p)
  words : Rows q u xs b (2^(d-i)) (2^i*p)
  balance : u 1 0 + pending xs b (2^(d-i)) (2^i*p) = m 1 0 + pending xs b (2^d) p

theorem runBit (g : Groups q b (2^d) p r) (rd : r 9 = d)
    (hp : xs.Perm (List.range q.N)) (hd : d ≤ q.L)
    (hb : m 1 0 + pending xs b (2^d) p ≤ q.N*q.N)
    (hi : i < d) (h : AtBit q b d p m xs i u) :
    ∃ v, Run q.w q.s bitCode (put r 13 i) u v ((2^i*p + q.N/q.L)*280) ∧
      AtBit q b d p m xs (i+1) v := by
  let a := 2^(d-(i+1))
  have hsize : 2^(d-i) = a*2 := by
    rw [show d-i = (d-(i+1))+1 by omega,Nat.pow_succ]
  have hrows : 2^(i+1)*p = 2*(2^i*p) := by rw [Nat.pow_succ',Nat.mul_assoc]
  have lay := h.lay
  have data := h.words
  have acc := h.balance
  rw [hsize] at lay data acc
  have hbn := lay.bn
  have han := Nat.le_trans lay.digit q.rn
  have hdn := q.lkn
  let r' := put r 13 i
  have ed : Eval q.w q.s r' u (reg 9) d :=
    .regEq (by simp +decide [r',rd]) (q.small (by omega))
  have ei : Eval q.w q.s r' u (reg 13) i := .regEq put_eq (q.small (by omega))
  have ea := (ed.sub (ei.add (.one (q:=q)) (q.small (by omega)))).pow
    (q.shift (Nat.le_trans (by omega) q.lle))
  have eb : Eval q.w q.s (put r' 14 a) u (reg 8) b :=
    .regEq (by simp +decide [r',g.rb]) (q.small hbn)
  have eh : Eval q.w q.s (put r' 14 a) u (reg 14) a := .regEq put_eq (q.small (by omega))
  have es := eb.mul (eh.mul (.two (q:=q)) (q.small han)) (q.small lay.size)
  have args : LevelArgs q b a (put (put r' 14 a) 15 (b*(a*2))) :=
    ⟨((g.toConfig.extend 13 i (by decide)).extend 14 a (by decide)).extend _ _ (by decide),
      by simp +decide,put_eq⟩
  obtain ⟨v,hv,hs,hf,he⟩ := runLevel args lay hp data h.table (by rw [acc]; exact hb)
  refine ⟨v,(Run.bind ea (.bind es hv)).more ?_,h.toStable.trans hs,?_,?_,?_⟩
  · change 7 + (5 + 250*(2^i*p+q.N/q.L) + 1) + 1 ≤ _
    have := lay.pp
    generalize q.N/q.L = y
    omega
  · rw [hrows]; exact lay.next
  · rw [hrows]; exact hf
  · rw [hrows,he,acc]

theorem runBits (g : Groups q b (2^d) p r) (rd : r 9 = d)
    (hp : xs.Perm (List.range q.N)) (hd : d ≤ q.L)
    (lay : Level q b (2^d) p) (ht : Table q m) (hc : Rows q m xs b (2^d) p)
    (hb : m 1 0 + pending xs b (2^d) p ≤ q.N*q.N) :
    ∃ v, Run q.w q.s (.repeat 13 (reg 9) bitCode) r m v (570*q.N) ∧
      Stable q m v ∧ v 1 0 = m 1 0 + pending xs b (2^d) p := by
  have h0 : AtBit q b d p m xs 0 m :=
    ⟨⟨rfl,ht⟩,by simpa using lay,by simpa using hc,by simp⟩
  have ed : Eval q.w q.s r m (reg 9) d :=
    .regEq rd (q.small (Nat.le_trans hd (Scale.ll q)))
  have step := fun (i : Nat) (hi : i < d) (u : Heap) (hu : AtBit q b d p m xs i u) =>
    runBit g rd hp hd hb hi hu
  obtain ⟨v,hv,hf⟩ := Run.loopVary (AtBit q b d p m xs)
    (fun i => (2^i*p+q.N/q.L)*280) ed h0 step (budget lay hd)
  exact ⟨v,hv,hf.toStable,by simpa using hf.balance⟩

theorem runStrip (g : Groups q b (2^d) p r) (rd : r 9 = d)
    (lay : Level q b (2^d) p) (hd : d ≤ q.L)
    (hp : (padded ys q.N).Perm (List.range q.N)) (hy : ys.length ≤ q.N)
    (input : m 0 = start ys 0) (rn : r 0 = ys.length) (ht : Table q m)
    (hb : m 1 0 + pending (padded ys q.N) b (2^d) p ≤ q.N*q.N) :
    ∃ v, Run q.w q.s stripCode r m v (681*q.N) ∧ Stable q m v ∧
      v 1 0 = m 1 0 + pending (padded ys q.N) b (2^d) p := by
  obtain ⟨u,hu,hg⟩ := runGroup g lay hp hy input rn ht
  obtain ⟨v,hv,hs,he⟩ := runBits g rd hp hd lay hg.stable.table hg.words
    (by rw [hg.total]; exact hb)
  rw [hg.total] at he
  exact ⟨v,(hu.seq hv).more (by have := q.npos; omega),hg.stable.trans hs,he⟩

end Inv.RAM
