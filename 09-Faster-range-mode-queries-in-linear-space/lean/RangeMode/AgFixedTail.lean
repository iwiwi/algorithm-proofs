module

public import RangeMode.AgCompactWrite

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Thin Ladder

def TailAt (n : Nat) (v : Mem) (a : Nat) := ∀ i, n≤i → v i=(a : Int)

theorem TailAt.append {n m a : Nat} {v w : Mem} (h : TailAt n w a) :
    TailAt (m+n) (Thin.append m v w) a := by
  intro i hi; rw [Thin.append,ite_eq_right (by omega)]; exact h _ (by omega)

theorem TailAt.assembled {n a : Nat} {w : Tape} {v : Nat → Mem} (hn : 0<n)
    (h : TailAt (w (n-1)) (v (n-1)) a) :
    TailAt (storage n w) (Ladder.assemble n w v) a := by
  cases n with
  | zero => omega
  | succ n =>
    rw [storage,Ladder.assemble,total,Ladder.concat]
    exact h.append.append

theorem panel_empty (z : Clip.Panel) (S : Deep.Mask) {j : Nat} (hj : z.count S≤j) :
    z.members S j=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro k hk
  have hh := Clip.Panel.belongs.mp hk
  exact Nat.not_lt_of_ge hj (hh.2.2 ▸ z.group_lt S hh.1)

theorem panel_tail (z : Clip.Panel) (S : Deep.Mask) :
    TailAt (z.listWords S) (z.writeList S) (z.q.code []) := by
  apply TailAt.append
  apply TailAt.append
  intro j hj
  simp [Clip.Panel.encode,Clip.Panel.offsets,Clip.Panel.base,panel_empty z S hj,Digits.pair]

def tailCode (z : Clip.Index) (l : Meet.Items) := (z.tileF l).box.q.code []

theorem compact_tail (z : Clip.Index) (l : Meet.Items) (s : Nat) :
    TailAt (z.short l s) (z.compact l s) (tailCode z l) :=
  (panel_tail _ _).append

def tapePad (p : Clip.Kit) (f : Meet.Lists) := tailCode p.z (f (p.groups-1))

theorem tape_tail (p : Clip.Kit) (f : Meet.Lists) (s : Tape) :
    TailAt (Tint.used p f s) (Tint.tape p f s) (tapePad p f) :=
  TailAt.assembled p.gp (compact_tail _ _ _)

variable {I : Type} {e : Env I} {m n a s t z : I → Nat} {v : I → Mem}

theorem Writes.fixedTail (h : Writes e n v t s) (he : Room e) (hm : Know e m)
    (ha : Eval e a t) (tail : ∀ i, TailAt (n i) (v i) (a i))
    (hp : ∀ i, 2*n i+s i≤2*m i+z i) (hq : ∀ i, 2*n i+1≤z i)
    (hn : ∀ i, n i≤t i) (ht : ∀ i, m i≤t i) :
    Writes e m v t z := by
  apply h.usingTable (b:=fun _ => 0) hp hq hn ht
  intro J g f hf hc
  apply Writes.pin (ha.pull hf)
  intro K r w hw hx
  have hh := hf.trans hw
  apply (Writes.batch (t:=fun _ => 0) (hm.pull hh) _).mono
  · intro i; simp only [steps,Nat.zero_add,Nat.mul_one]; exact ht _
  intro L q b k hb hk _
  have hv := hc.pull (hw.trans hb)
  apply Integer.signed _ (he.pull (hh.trans hb))
  apply Integer.casesLE hv.length hk
  · exact (Integer.ofNat ((hx.pull hb).cut _)).congr
      (fun i => (tail _ _ i.property).symm)
  have hu := q.on_refines (Subtype.val (p:=fun i => k i<n (f (w (b i)))))
  exact (hv.pull hu).cell (hk.pull hu) (fun i => i.property)

end RangeMode.AG
