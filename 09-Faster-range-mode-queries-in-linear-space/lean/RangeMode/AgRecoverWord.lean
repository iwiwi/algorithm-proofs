module

public import RangeMode.AgColumnStep

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Bulk

theorem neg_residue {x : Int} {w : Nat} (hn : x<0) (hx : x.natAbs<2^w) :
    residue w x=2^w-x.natAbs := by
  have h : 0≤x+(↑(2^w : Nat) : Int) := by omega
  have hh : x+(↑(2^w : Nat) : Int)<(↑(2^w : Nat) : Int) := by omega
  have he := residue_eq w x
  rw [← Int.add_emod_right,Int.emod_eq_of_lt h hh] at he
  omega

theorem abs_residue {x : Int} {w : Nat} (hx : 2*x.natAbs<2^w) :
    min (residue w x) (residue w (-x))=x.natAbs ∧
      (if residue w (-x)<residue w x then 1 else 0)=sign x := by
  unfold sign
  rcases Int.lt_trichotomy x 0 with h|h|h
  · rw [neg_residue h (by omega : x.natAbs<2^w),residue_small (by omega : 0≤-x) (by omega)]
    split <;> omega
  · subst x; simp [residue]
  rw [residue_small (by omega : 0≤x) (by omega),neg_residue (by omega : -x<0) (by omega)]
  split <;> split <;> omega

variable {I : Type} {e : Env I} {x : I → Int} {t : I → Nat} {a : I → Band.Params}

theorem RingKnow.signed (h : RingKnow e x) (hr : Room e)
    (hx : ∀ i, 2*(x i).natAbs<2^(e.a i).w) : Signed e x t := by
  have hn : RingKnow e (fun i => -x i) :=
    ((RingKnow.zero _).sub h).congr (fun i => Int.zero_sub _)
  exact ⟨((Know.min h hn).eval _).congr (fun i => (abs_residue (hx i)).1),
    ((Know.ltIf hn h hr.one (Know.zero _)).eval _).congr (fun i => (abs_residue (hx i)).2)⟩

theorem RingEval.signed (h : RingEval e x t) (hr : Room e)
    (hx : ∀ i, 2*(x i).natAbs<2^(e.a i).w) : Signed e x t := by
  constructor
  · apply Eval.letVal h
    intro g hf hu
    exact (RingKnow.signed (e:=g) (x:=x) (Know.congr hu (fun _ => by rw [hf.same]; rfl))
      (hr.pull hf) (fun i => by rw [hf.same]; exact hx _)).abs
  apply Eval.letVal h
  intro g hf hu
  exact (RingKnow.signed (e:=g) (x:=x) (Know.congr hu (fun _ => by rw [hf.same]; rfl))
    (hr.pull hf) (fun i => by rw [hf.same]; exact hx _)).neg

def Tight (a : Band.Params) (n : Nat) (v : Mem) := ∀ i<n, 2*(v i).natAbs<lim a

theorem product_tight (a : Band.Params) {X Y : Matrix} (hx : Mat X 1) (hy : Mat Y 1) :
    Tight a a.H.body (a.H.build X Y) := by
  intro i hi
  have hb := dense_magnitude a.c hx hy a.q (innerSize a) i hi
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hb)
  rw [← Nat.pow_succ']
  exact within (by have := inner_small a; have := large a; omega)

variable {p : Band.Params} {n m r : Nat} {v u : Mem}

theorem Tight.first (h : Tight p (n+m) (Thin.append n v u)) : Tight p n v := by
  intro i hi
  have hh := h i (Nat.lt_of_lt_of_le hi (Nat.le_add_right ..))
  rwa [Thin.append,ite_eq_left hi] at hh

theorem Tight.last (h : Tight p (n+m) (Thin.append n v u)) : Tight p m u := by
  intro i hi
  have hh := h (n+i) (Nat.add_lt_add_left hi n)
  rwa [Thin.append,ite_eq_right (by omega : ¬n+i<n),Nat.add_sub_cancel_left] at hh

theorem Tight.row {f : Nat → Mem} (h : Tight p (n*m) (pack m f)) (hr : r<n) : Tight p m (f r) := by
  intro i hi
  have hh := h _ (Digits.pair_lt hr hi)
  rwa [pack,Digits.pair_fst hi,Digits.pair_snd hi] at hh

end RangeMode.AG
