module

public import RangeMode.AgScreenBuild
public import RangeMode.AgSort

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Thin
open Concrete (Before)

theorem filter_end {k : Tape} {xs : List Nat}
    (hp : xs.Pairwise (Before k)) {j : Nat} (hj : j<xs.length) (x : Nat) :
    ((xs.filter (fun a => decide (k a≤x))).length≤j ↔ x<k (nth xs j)) := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a xs ih =>
    obtain ⟨ha,hr⟩ := List.pairwise_cons.mp hp
    by_cases hh : k a≤x
    · rw [List.filter_cons_of_pos (p:=fun b => decide (k b≤x)) (by simpa using hh),List.length_cons]
      cases j with
      | zero => simp [nth,Nat.not_lt.mpr hh]
      | succ j => simpa [nth] using ih hr (j:=j) (by simpa using hj)
    have h : ∀ b∈xs, ¬k b≤x := by
      intro b hb
      have hc := ha b hb; unfold Before at hc; omega
    have he : xs.filter (fun a => decide (k a≤x))=[] :=
      List.filter_eq_nil_iff.mpr (by simp; exact fun b hb => Nat.lt_of_not_ge (h b hb))
    rw [List.filter_cons_of_neg (by simpa using hh),he,List.length_nil]
    simp only [Nat.zero_le,true_iff]
    cases j with
    | zero => simpa [nth] using Nat.lt_of_not_ge hh
    | succ j =>
      have ht : j<xs.length := by simpa using hj
      simpa [nth,ht] using Nat.lt_of_not_ge (h xs[j] (List.getElem_mem ht))

def upto (n : Nat) (k : Tape) (x : Nat) := Deep.weight n (fun a => decide (k a≤x))

theorem upto_spec {k : Tape} {n d j : Nat} (hk : ∀ i<n, k i<2^d)
    (hj : j<n) (x : Nat) :
    upto n k x≤j ↔ x<k (nth (sortedIdx n k d) j) := by
  have hp := sorted_perm n k d
  rw [upto,←Sift.list_count,←(hp.filter _).length_eq]
  exact filter_end (sorted_before hk) (by simpa [hp.length_eq] using hj) x

theorem nth_sorted_lt {n j d : Nat} {k : Tape} (hj : j<n) :
    nth (sortedIdx n k d) j<n := by
  have hh : j<(sortedIdx n k d).length := by
    simpa [(sorted_perm n k d).length_eq] using hj
  simpa [nth,hh] using sorted_bound (List.getElem_mem hh)

theorem sorted_length (n d : Nat) (k : Tape) : (sortedIdx n k d).length=n :=
  (sorted_perm ..).length_eq.trans List.length_range

def orderDepth (a : Band.Params) := 5*a.L

theorem order_limit (a : Band.Params) : 2^orderDepth a=a.N^5 := by
  rw [orderDepth,Nat.mul_comm,Nat.pow_mul]; rfl

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I} {n x : I → Nat}
  {k : I → Tape} {a : I → Band.Params}

structure Ordered (e : Env I) (a : I → Band.Params) (n : I → Nat) (k : I → Tape) : Prop
    extends Scalars e a where
  size : Know e n
  bound : ∀ i, n i≤(a i).N
  key : Access e n k (fun _ => 0)
  limit : ∀ i j, j<n i → k i j<(a i).N^5
  sorted : RandomList e (fun i => sortedIdx (n i) (k i) (orderDepth (a i)))

theorem Ordered.pull (p : Ordered e a n k) (hf : Refines e g f) :
    Ordered g (fun i => a (f i)) (fun i => n (f i)) (fun i => k (f i)) :=
  ⟨p.toScalars.pull hf,p.size.pull hf,fun _ => p.bound _,p.key.pull hf,
    fun _ => p.limit _,p.sorted.pull hf⟩

theorem Ordered.upto (p : Ordered e a n k) (hx : Know e x) :
    Eval e (fun i => AG.upto (n i) (k i) (x i)) (fun i => (a i).Z^2) := by
  apply (bisection (t:=fun _ => 0) p.room p.L p.logBits
    (fun i => Nat.le_trans (weight_length ..) (p.bound i)) _).mono
  · intro i; rw [steps,Nat.mul_one]; exact depth_cost _
  intro J g f y hf hy hp
  have hh := p.pull hf
  apply Eval.casesLE hy hh.size
  · let P := fun i => y i≤n (f i)
    have hj (i : Subtype P) : y i.val-1<n (f i.val) := by
      have := i.property; have := hp i.val; unfold P at *; omega
    have hz := (hh.sorted.pull (g.on_refines _)).cell
      ((hy.sub hh.room.one).cut P) (by simpa only [sorted_length] using hj)
    have hv := hh.key.get (g.on_refines _) hz (fun i => nth_sorted_lt (hj i))
    apply Eval.congr (Flag.lt (hh.room.cut _) ((hx.pull hf).cut P) hv)
    intro i; apply congrArg Probe.bit
    have hu : ∀ j<n (f i.val), k (f i.val) j<2^orderDepth (a (f i.val)) := by
      rw [order_limit]; exact p.limit _
    simp only [decide_eq_decide,←upto_spec hu (hj i)]
    simp only [AG.upto]; have := hp i.val; omega
  apply ((hh.room.one.cut _).eval _).congr
  intro i
  have he : AG.upto (n (f i.val)) (k (f i.val)) (x (f i.val))<y i.val :=
    Nat.lt_of_le_of_lt (weight_length ..) i.property
  exact (bit_eq (decide_eq_true he)).symm

end RangeMode.AG
