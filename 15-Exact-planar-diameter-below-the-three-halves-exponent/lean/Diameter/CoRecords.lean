module

public import Diameter.Clip

@[expose] public section

/-!
# Convert intervals of primal darts to intervals of dual stars
-/

namespace Diameter.Masks

open Cluster Climb TimeLine

variable {D F : Type} {K : D → Nat} {k l r i h j : Nat}
  {xs : List (Row D F)} {jobs : List (Span D)}

def intervals (l r : Nat) (xs : List (Row D F)) :=
  xs.map (fun x => Span.mk l r x)

abbrev Stream (D F : Type) := List (Span (Row D F))

theorem displayed (xs : List (Row D F)) :
    now i (intervals l r xs) = if l ≤ i ∧ i < r then xs else [] := by
  induction xs with
  | nil => simp [intervals,now]
  | cons x xs ih =>
    rw [show intervals l r (x::xs) = ⟨l,r,x⟩::intervals l r xs from rfl,now_cons,ih]
    split <;> rfl

theorem joined (ys zs : Stream D F) (i : Nat) :
    now i (ys++zs) = now i ys ++ now i zs := by simp [now]

def clip (K : D → Nat) (l r : Nat) (xs : List (Row D F)) (jobs : List (Span D)) :=
  let z := split K l r xs jobs
  Meter.mk (intervals l r z.out.here) (z.work+z.out.here.length+2)

def convert (K : D → Nat) :
    Nat → Nat → Nat → List (Row D F) → List (Span D) → Meter (Stream D F)
  | 0, l, r, xs, jobs => clip K l r xs jobs
  | h+1, l, r, xs, jobs =>
    if r ≤ l+1 then (clip K l r xs jobs).add 1 else
      let z := split K l r xs jobs
      let more := moving l r jobs
      let j := (l+r)/2
      let a := convert K h l j z.out.below more
      let b := convert K h j r z.out.below more
      ⟨intervals l r z.out.here ++ (a.out++b.out),
        z.work+2*z.out.here.length+jobs.length+4+a.work+b.work+a.out.length⟩

def Data (K : D → Nat) (l r : Nat) (xs : List (Row D F))
    (jobs : List (Span D)) (a : Stream D F) :=
  (∀ i, i < l ∨ r ≤ i → now i a = []) ∧
  ∀ i, l ≤ i → i < r → (now i a).Perm (remove K xs (now i jobs))

def cost (k h : Nat) := 9*k+32+h

def Ready (K : D → Nat) (k h l r : Nat) (xs : List (Row D F))
    (jobs : List (Span D)) (z : Meter (Stream D F)) :=
  Data K l r xs jobs z.out ∧ z.out.length ≤ units h l r xs.length jobs ∧
  z.work ≤ units h l r xs.length jobs * cost k h

theorem local_cost (key : Keys K k) (u : Small xs) (jobs : List (Span D)) (l r h : Nat) :
    let z := split K l r xs jobs
    z.work+2*z.out.here.length+jobs.length+4 ≤ (xs.length+jobs.length+1)*cost k h := by
  have := split_cost key u jobs l r
  have := (split_small key u jobs l r).2.2
  have rate : cost k h = 9*k+26+(6+h) := by unfold cost; omega
  rw [rate,Nat.mul_add,Nat.mul_add _ 6]
  omega

theorem final_clip (key : Keys K k) (u : Small xs) (jobs : List (Span D)) (l h : Nat) :
    Ready K k h l (l+1) xs jobs ((clip K l (l+1) xs jobs).add 1) := by
  obtain ⟨_,_,few⟩ := split_small key u jobs l (l+1)
  have w := Nat.le_trans (local_cost key u jobs l (l+1) h) (Nat.mul_le_mul_right _
    (alone (show l < l+1 by omega) jobs h xs.length))
  have total := alone (show l < l+1 by omega) jobs h xs.length
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i outside
    exact (displayed _).trans (ite_eq_right (by omega))
  · intro i lo hi
    have eq := split_spec key lo hi xs jobs
    have empty : (split K l (l+1) xs jobs).out.below = [] := by
      have t : (split K l (l+1) xs jobs).out.below.length ≤ 0 := by
        have q := charge key (u.mask (bit K (stable l (l+1) jobs)))
          ((moving l (l+1) jobs).map Span.data)
        rw [List.length_map,show (moving l (l+1) jobs).length = 0 by rw [TimeLine.unit]; rfl] at q
        exact q
      exact List.length_eq_zero_iff.mp (by omega)
    dsimp only at eq
    rw [empty,remove,List.map_nil,List.append_nil] at eq
    dsimp only [clip,Meter.add_out]
    rw [displayed,ite_eq_left ⟨lo,hi⟩]
    exact eq
  · simp only [clip,Meter.add_out,intervals,List.length_map]
    omega
  dsimp only [clip,Meter.add_work]
  omega

theorem combine (key : Keys K k) (lj : l < j) (jr : j < r) {a b : Stream D F}
    (left : Data K l j (split K l r xs jobs).out.below (moving l r jobs) a)
    (right : Data K j r (split K l r xs jobs).out.below (moving l r jobs) b) :
    Data K l r xs jobs (intervals l r (split K l r xs jobs).out.here ++ (a++b)) := by
  constructor
  · intro i outside
    rw [joined,joined,displayed,ite_eq_right (by omega),left.1 _ (by omega),right.1 _ (by omega)]
    rfl
  intro i lo hi
  rw [joined,joined,displayed,ite_eq_left ⟨lo,hi⟩]
  apply List.Perm.trans _ (split_spec key lo hi xs jobs)
  apply List.Perm.append_left
  by_cases t : i < j
  · rw [right.1 _ (.inl t),List.append_nil]
    exact left.2 _ lo t
  rw [left.1 _ (.inr (by omega)),List.nil_append]
  exact right.2 _ (by omega) hi

theorem convert_spec (key : Keys K k) (u : Small xs) (jobs : List (Span D))
    (lr : l < r) (height : r-l ≤ 2^h) :
    Ready K k h l r xs jobs (convert K h l r xs jobs) := by
  induction h generalizing l r xs jobs with
  | zero =>
    rw [Nat.pow_zero] at height
    rw [show r = l+1 by omega,convert]
    obtain ⟨a,c,w⟩ := final_clip key u jobs l 0
    exact ⟨a,c,by rw [Meter.add_work] at w; omega⟩
  | succ h ih =>
    rw [convert]
    split
    next small =>
      rw [show r = l+1 by omega]
      exact final_clip key u jobs l _
    next big =>
      rw [Nat.pow_succ] at height
      let j := (l+r)/2
      have lj : l < j := by unfold j; omega
      have jr : j < r := by unfold j; omega
      obtain ⟨down,cap,stay⟩ := split_small key u jobs l r
      have time := local_cost key u jobs l r h
      obtain ⟨left,nl,wl⟩ := ih down (moving l r jobs) lj (by unfold j; omega)
      obtain ⟨right,nr,wr⟩ := ih down (moving l r jobs) jr (by unfold j; omega)
      have c := children (a:=xs.length) (h:=h) lj jr (jobs:=jobs)
        (b:=(split K l r xs jobs).out.below.length) (by omega)
      have pay := Nat.mul_le_mul_right (cost k h) c
      rw [Nat.add_mul,Nat.add_mul] at pay
      refine ⟨combine key lj jr left right,?_,?_⟩
      · simp only [intervals,List.length_append,List.length_map]
        unfold j at *
        omega
      dsimp only
      rw [show cost k (h+1) = cost k h + 1 by unfold cost; omega,Nat.mul_succ]
      unfold j at *
      omega

end Diameter.Masks
