module

public import Diameter.Bisection

@[expose] public section

/-!
# Metered comparison sorting

A stable merge works with any total preorder on the records occurring
in the input. Comparisons need only be correct and bounded there.
-/

namespace Diameter.Sort

variable {X : Type}

abbrev Compare (X : Type) := X → X → Meter Bool

structure Ordered (p : Compare X) (R : X → X → Prop) (xs : List X) (d : Nat) : Prop where
  total : ∀ x ∈ xs, ∀ y ∈ xs, R x y ∨ R y x
  trans : ∀ x ∈ xs, ∀ y ∈ xs, ∀ z ∈ xs, R x y → R y z → R x z
  correct : ∀ x ∈ xs, ∀ y ∈ xs, ((p x y).out = true ↔ R x y) ∧ (p x y).work ≤ d

def merge (p : Compare X) : List X → List X → Meter (List X)
  | [],ys => ⟨ys,1⟩
  | x::xs, [] => ⟨x::xs,1⟩
  | x::xs, y::ys =>
    let c := p x y
    if c.out then
      let t := merge p xs (y::ys)
      ⟨x::t.out,c.work+t.work+1⟩
    else
      let t := merge p (x::xs) ys
      ⟨y::t.out,c.work+t.work+1⟩
termination_by xs ys => xs.length + ys.length
decreasing_by all_goals simp <;> omega

def sort (p : Compare X) : Nat → List X → Meter (List X)
  | 0, xs => ⟨xs,1⟩
  | _+1, [] => ⟨[],1⟩
  | _+1, [x] => ⟨[x],1⟩
  | h+1, x::y::xs =>
    let rows := x::y::xs
    let k := rows.length / 2
    let u := sort p h (rows.take k)
    let v := sort p h (rows.drop k)
    (merge p u.out v.out).add (u.work+v.work+3*rows.length+1)

def order (p : Compare X) (xs : List X) :=
  (sort p (depth xs.length) xs).add (2*xs.length+1)

variable {p : Compare X} {R : X → X → Prop} {xs ys zs : List X} {d h : Nat}

theorem Ordered.sub (ok : Ordered p R xs d) (sub : ys ⊆ xs) : Ordered p R ys d where
  total x a y b := ok.total x (sub a) y (sub b)
  trans x a y b z c := ok.trans x (sub a) y (sub b) z (sub c)
  correct x a y b := ok.correct x (sub a) y (sub b)

theorem merge_spec (ok : Ordered p R zs d)
    (a : xs ⊆ zs) (b : ys ⊆ zs) (u : xs.Pairwise R) (v : ys.Pairwise R) :
    let r := merge p xs ys
    r.out.Perm (xs++ys) ∧ r.out.Pairwise R ∧
      r.work ≤ 1 + (d+1)*(xs.length+ys.length) := by
  induction xs generalizing ys with
  | nil => simp [merge,v]
  | cons x xs ih =>
    obtain ⟨xall,rest⟩ := List.pairwise_cons.mp u
    have mx := a (List.mem_cons_self ..)
    have ax : xs ⊆ zs := fun _ m => a (List.mem_cons_of_mem _ m)
    induction ys with
    | nil => simp [merge,u]
    | cons y ys jh =>
      obtain ⟨yall,more⟩ := List.pairwise_cons.mp v
      have my := b (List.mem_cons_self ..)
      have bys : ys ⊆ zs := fun _ m => b (List.mem_cons_of_mem _ m)
      obtain ⟨correct,cost⟩ := ok.correct x mx y my
      rw [merge]
      dsimp only
      split
      next win =>
        have xy := correct.mp win
        obtain ⟨perm,sorted,time⟩ := ih ax b rest v
        refine ⟨.cons _ perm,List.pairwise_cons.mpr ⟨?_,sorted⟩,?_⟩
        · intro z m
          rcases List.mem_append.mp (perm.mem_iff.mp m) with old|new
          · exact xall z old
          rcases List.mem_cons.mp new with e|later
          · subst z; exact xy
          exact ok.trans x mx y my z (bys later) xy (yall z later)
        · dsimp only
          rw [show (x::xs).length+(y::ys).length = xs.length+(y::ys).length+1 by
            simp; omega,Nat.mul_succ]
          omega
      next lose =>
        have yx := (ok.total x mx y my).resolve_left (fun h => lose (correct.mpr h))
        obtain ⟨perm,sorted,time⟩ := jh bys more
        refine ⟨(List.Perm.cons y perm).trans ?_,List.pairwise_cons.mpr ⟨?_,sorted⟩,?_⟩
        · exact List.perm_middle.symm
        · intro z m
          rcases List.mem_append.mp (perm.mem_iff.mp m) with old|new
          · rcases List.mem_cons.mp old with e|later
            · subst z; exact yx
            exact ok.trans y my x mx z (ax later) yx (xall z later)
          exact yall z new
        · dsimp only
          rw [show (x::xs).length+(y::ys).length = (x::xs).length+ys.length+1 by
            simp; omega,Nat.mul_succ]
          omega

def budget (d h : Nat) := 1+(d+7)*h

theorem sort_spec (ok : Ordered p R xs d) (len : xs.length ≤ 2^h) :
    let r := sort p h xs
    r.out.Perm xs ∧ r.out.Pairwise R ∧ r.work ≤ 1 + budget d h * xs.length := by
  induction h generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [sort]
    | cons x xs =>
      have : xs = [] := by simpa using len
      subst xs; simp [sort]
  | succ h ih =>
    cases xs with
    | nil => simp [sort]
    | cons x xs =>
      cases xs with
      | nil => simp [sort]
      | cons y ys =>
        let zs := x::y::ys
        let k := zs.length/2
        let l := zs.take k
        let r := zs.drop k
        have combine : l++r = zs := List.take_append_drop _ _
        have small : zs.length ≤ 2^h * 2 := by rwa [Nat.pow_succ] at len
        have pos : 2 ≤ zs.length := by simp [zs]
        have sl : l ⊆ zs := (List.take_sublist _ _).subset
        have sr : r ⊆ zs := (List.drop_sublist _ _).subset
        obtain ⟨pl,ol,cl⟩ := ih (ok.sub sl) (by simp only [l,k,List.length_take]; omega)
        obtain ⟨pr,orr,cr⟩ := ih (ok.sub sr) (by simp only [r,k,List.length_drop]; omega)
        have lp : l.length + r.length = zs.length := by rw [←List.length_append,combine]
        obtain ⟨perm,ordered,cost⟩ := merge_spec ok (xs:=(sort p h l).out)
          (ys:=(sort p h r).out) (fun _ m => sl (pl.mem_iff.mp m))
          (fun _ m => sr (pr.mem_iff.mp m)) ol orr
        rw [pl.length_eq,pr.length_eq,lp] at cost
        have total := Nat.add_le_add cl cr
        rw [Nat.add_add_add_comm,←Nat.mul_add,lp] at total
        have id : ((sort p h l).out ++ (sort p h r).out).Perm zs := by
          simpa only [combine] using pl.append pr
        refine ⟨perm.trans id,ordered,?_⟩
        change (sort p h l).work+(sort p h r).work+3*zs.length+1+
          (merge p (sort p h l).out (sort p h r).out).work ≤ 1+budget d (h+1)*zs.length
        rw [show budget d (h+1) = budget d h + (d+7) by
          unfold budget; rw [Nat.mul_succ]; omega,Nat.add_mul (budget d h),Nat.add_mul d 7]
        rw [Nat.add_mul d 1,Nat.one_mul] at cost
        omega

theorem order_spec (ok : Ordered p R xs d) :
    let r := order p xs
    r.out.Perm xs ∧ r.out.Pairwise R ∧
      r.work ≤ 2+(budget d (depth xs.length)+2)*xs.length := by
  obtain ⟨perm,sorted,time⟩ := sort_spec ok (Nat.le_of_lt (depth_lt xs.length))
  refine ⟨perm,sorted,?_⟩
  simp only [order,Meter.add_work]
  rw [Nat.add_mul]
  omega

end Diameter.Sort
