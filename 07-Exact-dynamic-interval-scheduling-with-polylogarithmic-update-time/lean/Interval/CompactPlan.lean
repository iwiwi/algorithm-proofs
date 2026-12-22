module

public import Interval.CompactDelete

@[expose] public section

namespace Interval.Compact
open Retention Fast Score
variable {a b B C x y : Nat} {l r p q : Pool} {f : Fresh} {A D G : List Nat}
  {u v old : Panel} {g : Transition} {m : Mask}

structure Plan where
  result : Mask
  breaks : List Nat
  visits : Nat

def plan (test : Rule) : Nat → Nat → Nat → Plan
  | 0, _, _ => ⟨fun _ => none,[],0⟩
  | n+1, a, b =>
    match test a b with
    | .finish z => ⟨z,[],1⟩
    | .cut k =>
      let s := plan test n a k
      let t := plan test n (k+1) b
      ⟨fun x => if x ≤ k then s.result x else t.result x,
       s.breaks ++ (k+1)::t.breaks, 1+s.visits+t.visits⟩

structure Emitted (p : Pool) (f : Fresh) (ks : List Nat) (why : Nat → Prop)
    (a b : Nat) (s : Plan) : Prop where
  good : ∀ x, a ≤ x → x ≤ b → Good p f ks x (s.result x)
  inside : ∀ x ∈ s.breaks, a < x ∧ x ≤ b
  sorted : s.breaks.Pairwise (· < ·)
  visits : s.visits = 1 + 2*s.breaks.length
  bill : s.breaks.length ≤ tally why a b

variable {why : Nat → Prop} {test : Rule} {n : Nat} {s : Plan}

theorem emit (h : Certified B p f G why test)
    (ab : a ≤ b) (bb : b ≤ B) (fuel : b < a+n) :
    Emitted p f G why a b (plan test n a b) := by
  induction n generalizing a b with
  | zero => omega
  | succ n ih =>
    have step := h a b ab bb
    rw [plan]
    cases e : test a b <;> rw [e,RightStep] at step
    case finish => exact ⟨step,by simp, by simp,rfl,Nat.zero_le _⟩
    case cut k =>
      obtain ⟨ak,kb,whyK⟩ := step
      have left := ih ak (by omega) (by omega)
      have right := ih (a := k+1) kb bb (by omega)
      have cuts := use_cut ak kb whyK
      refine ⟨?_,?_,?_,?_,?_⟩
      · intro x ax xb
        dsimp only
        split
        · exact left.good x ax (by assumption)
        · exact right.good x (by omega) xb
      · intro x hx
        rcases List.mem_append.mp hx with ls|rs
        · have := left.inside x ls; omega
        · rcases List.mem_cons.mp rs with rfl|rs
          · omega
          · have := right.inside x rs; omega
      · refine List.pairwise_append.mpr ⟨left.sorted,
          List.pairwise_cons.mpr ⟨fun i hi => (right.inside i hi).1,right.sorted⟩,?_⟩
        intro x hx y hy
        have := left.inside x hx
        rcases List.mem_cons.mp hy with rfl|hy
        · omega
        · have := right.inside y hy; omega
      · simp only [List.length_append,List.length_cons,left.visits,right.visits]; omega
      · simp only [List.length_append,List.length_cons]
        have := left.bill
        have := right.bill
        omega

def doPlan (test : Rule) (B : Nat) := plan test (B+1) 0 B

def assemble (B : Nat) (p : Pool) (base : Mask) (s : Plan) : Panel :=
  let u : Panel := ⟨fun x => (s.result x).or (base x),s.result⟩
  let tag := fun x =>
    if (List.range (B+1)).any (fun y =>
      decide (u.get p x = u.get p y) && (s.result y).isSome) then some (u.get p x)
    else none
  ⟨u.full,tag⟩

def Closed (B : Nat) (p : Pool) (f : Fresh) (G : List Nat) (u : Panel) :=
  Represents B p f G u ∧
  ∃ z, ValidMask B p f G z ∧ ∀ x, x ≤ B → u.mark x = saturate B p z x

theorem assembled (ord : Sorted p)
    (src : ∀ x, x ≤ B → m x = packed (scan (baseOf f p) x))
    (e : Emitted p f (imageOf p G) why 0 B s) :
    Closed B p f G (assemble B p m s) := by
  let u : Panel := ⟨fun x => (s.result x).or (m x),s.result⟩
  have valid : ValidMask B p f G s.result := fun x le => e.good x (Nat.zero_le _) le
  have repr : Represents B p f G u := by
    refine ⟨?_,valid⟩
    intro x le
    simp only [u,src x le]
    exact inherit_packed ord (valid x le)
  have eq (x : Nat) (le : x ≤ B) :
      (assemble B p m s).mark x = saturate B p s.result x := by
    have check : (List.range (B+1)).any (fun y =>
        decide (u.get p x = u.get p y) && (s.result y).isSome) = true ↔
        Retention.Covered B p s.result x := by
      simp only [List.any_eq_true,List.mem_range,Nat.lt_succ_iff,Bool.and_eq_true,
        decide_eq_true_eq,Option.isSome_iff_ne_none,Retention.Covered]
      exact exists_congr fun i => and_congr_right fun h => by rw [repr.get h,repr.get le]
    change (if _ then some (u.get p x) else none) = _
    simp only [repr.get le,saturate]
    split
    next hit => rw [ite_eq_left (check.mp hit)]
    next miss => rw [ite_eq_right (mt check.mpr miss)]
  refine ⟨⟨repr.full,?_⟩,s.result,valid,eq⟩
  intro x le
  rw [eq x le]
  exact saturate_good valid x le

end Interval.Compact
