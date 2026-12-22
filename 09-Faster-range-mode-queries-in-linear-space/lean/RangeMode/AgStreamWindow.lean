module

public import RangeMode.AgSiftInitial

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Ladder Probe

def Ends (n : Nat) (v : Mem) : Prop := ∀ i, n≤i → v i=0

theorem Ends.saved {n : Nat} {v : Mem} (h : Ends n v) :
    Fine.read (Fine.saveArray n v)=v := by
  funext i
  by_cases hh : i<n
  · exact Fine.reads _ _ i hh
  rw [Fine.read,Array.getElem?_eq_none (by simp [Fine.saveArray]; omega),h i (by omega)]
  rfl

theorem Ends.record (xs : List Nat) : Ends (1+xs.length) (Packed.Plan.record xs) := by
  intro i hi; rw [← record_length,listCells,beyond_list (by simp [recode]; omega)]; rfl

theorem Ends.assembled {n : Nat} {w : Tape} {f : Nat → Mem}
    (h : ∀ i<n, Ends (w i) (f i)) :
    Ends (storage n w) (Ladder.assemble n w f) := by
  intro i hi; unfold storage at hi
  rw [Ladder.assemble,Thin.append,ite_eq_right (by omega)]
  cases n with
  | zero => rfl
  | succ n =>
    rw [total] at hi
    rw [Ladder.concat,Thin.append,ite_eq_right (by omega)]
    exact h n (by omega) _ (by omega)

theorem stream_end (n : Nat) (v : Sift.Stream) :
    Ends (storage n (Sift.width v)) (Sift.write n v) :=
  Ends.assembled (fun _ _ => Ends.record _)

theorem sift_length (n : Nat) (p : Sift.Format) (S : Deep.Mask) :
    siftLength n p S≤2*n+n*p.n := by
  have ht : total n (Sift.width (Sift.initial p S))≤n*(1+p.n) :=
    total_bound (fun j _ => Nat.add_le_add_left (Nat.le_trans
      (cut_count p (Sift.row p.n S j)) (row_short ..)) _)
  unfold siftLength storage; rw [Nat.mul_add,Nat.mul_one] at ht; omega

variable {I : Type} {e : Env I} {n m t s z : I → Nat} {v : I → Mem}

theorem Writes.window (h : Writes e n v t s) (he : Room e) (hm : Know e m)
    (tail : ∀ i, Ends (n i) (v i))
    (hp : ∀ i, 2*n i+s i≤2*m i+z i) (hq : ∀ i, 2*n i+1≤z i)
    (hn : ∀ i, n i≤t i) (ht : ∀ i, m i≤t i) :
    Writes e m v t z := by
  apply h.usingTable (b:=fun _ => 0) hp hq hn ht
  intro J g f hf hc
  apply (Writes.batch (t:=fun _ => 0) (hm.pull hf) _).mono
  · intro i; simp only [steps,Nat.zero_add,Nat.mul_one]; exact ht _
  intro K l y j hy hj _
  apply ((hc.reader.get hy hj).congr _).signed (he.pull (hf.trans hy))
  intro i; rw [(tail _).saved]

theorem Bits.resize {S : I → Deep.Mask} (h : Bits e n S) (hi : ∀ i, m i≤n i) :
    Bits e m S :=
  ⟨fun hf hx hj => h.get hf hx (fun i => Nat.lt_of_lt_of_le (hj i) (hi _))⟩

theorem Bits.congr {S V : I → Deep.Mask} (h : Bits e n S)
    (hi : ∀ i k, k<n i → S i k=V i k) : Bits e n V :=
  ⟨fun hf hx hj => (h.get hf hx hj).congr (fun i => hi _ _ (hj i))⟩

end RangeMode.AG
