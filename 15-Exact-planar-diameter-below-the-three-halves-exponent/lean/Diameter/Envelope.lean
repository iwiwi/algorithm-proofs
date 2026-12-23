module

public import Diameter.Merge
public import Diameter.BoxQuery

@[expose] public section

/-!
# The balanced envelope with two range constraints

The common height h can be chosen as the bit width of the ranks. The
constructor charges for measuring the row list and splitting it at each
level, and for every payload built in the two range trees.
-/

namespace Diameter.Envelope

variable {X A Q : Type} [Inhabited X]

def build (s : Service X A Q) (n : Nat) : Nat → List X → Meter (Tree X A)
  | 0, xs => ⟨.leaf (xs.headD default),1⟩
  | h+1, xs =>
    match xs with
    | [] => ⟨.leaf default,1⟩
    | [x] => ⟨.leaf x,1⟩
    | x::y::zs =>
      let rows := x::y::zs
      let m := rows.length/2
      let a := build s n h (rows.take m)
      let b := build s n h (rows.drop m)
      (join s n rows a.out b.out).add (a.work+b.work+3*rows.length+1)

def rate (n h c d : Nat) := 1 + (extra n h c d+4)*h

variable {f : X → Nat → Int} {n d h c : Nat} {xs : List X}
  {S : Service X A Q} {req : Request X Q}

theorem rate_step (n h c d : Nat) :
    rate n h c d + extra n h c d + 4 ≤ rate n (h+1) c d := by
  have e : extra n h c d ≤ extra n (h+1) c d := by
    exact Nat.add_le_add_left (Nat.mul_le_mul_right (depth n) (by omega)) (c+2)
  have up := Nat.mul_le_mul_right h (Nat.add_le_add_right e 4)
  unfold rate
  rw [Nat.mul_succ (extra n (h+1) c d+4)]
  omega

theorem build_spec (p : Local S f n req xs c d) (ord : xs.Pairwise (Step f n))
    (ne : xs ≠ []) (len : xs.length ≤ 2^h) :
    Ready S f n req xs (build S n h xs).out h d ∧
      (build S n h xs).work ≤ rate n h c d * xs.length := by
  induction h generalizing xs with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      have empty : xs = [] := by simpa using len
      subst xs
      exact ⟨.leaf 0 p,by simp [build,rate]⟩
  | succ h ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases xs with
      | nil => exact ⟨.leaf (h+1) p,by simp [build,rate]⟩
      | cons y zs =>
        let rows := x::y::zs
        let k := rows.length/2
        let l := rows.take k
        let r := rows.drop k
        have split : l++r = rows := List.take_append_drop k rows
        have many : 2 ≤ rows.length := by simp [rows]
        have small : rows.length ≤ 2^h * 2 := by rwa [Nat.pow_succ] at len
        have ll : 1 ≤ l.length ∧ l.length ≤ 2^h := by
          simp only [l,k,List.length_take]; omega
        have rr : 1 ≤ r.length ∧ r.length ≤ 2^h := by
          simp only [r,k,List.length_drop]; omega
        have op : (l++r).Pairwise (Step f n) := split.symm ▸ (show rows.Pairwise _ from ord)
        obtain ⟨o1,o2,sep⟩ := List.pairwise_append.mp op
        obtain ⟨a,la⟩ := ih (p.sub (List.take_sublist k rows))
          o1 (List.length_pos_iff.mp ll.1) ll.2
        obtain ⟨b,lb⟩ := ih (p.sub (List.drop_sublist k rows))
          o2 (List.length_pos_iff.mp rr.1) rr.2
        have pl : Local S f n req (l++r) c d := by rw [split]; exact p
        have res := a.join_ok b sep pl
        change Ready S f n req (l++r) (join S n (l++r) _ _).out _ _ ∧ _ at res
        rw [split] at res
        obtain ⟨root,fee⟩ := res
        refine ⟨root,?_⟩
        let A := build S n h l
        let B := build S n h r
        change A.work+B.work+3*rows.length+1+(join S n rows A.out B.out).work ≤
          rate n (h+1) c d * rows.length
        have sub := Nat.add_le_add la lb
        rw [←Nat.mul_add,←List.length_append,split] at sub
        have step := Nat.mul_le_mul_right rows.length (rate_step n h c d)
        rw [Nat.add_mul,Nat.add_mul] at step
        apply Nat.le_trans _ step
        unfold A B l r
        omega

/-- All constructor fees and stored query fees, before inspecting the
particular subset selected by a range decomposition. -/
theorem range_linear (p : Local S f n req xs c d) (ord : xs.Pairwise (Step f n))
    (len : xs.length ≤ 2^h) :
    Range.Linear (build S n h) xs (rate n h c d) :=
  fun _ sub ne => (build_spec (p.sub sub) (ord.sublist sub) ne
    (Nat.le_trans sub.length_le len)).2

theorem range_uniform (p : Local S f n req xs c d) (ord : xs.Pairwise (Step f n))
    (len : xs.length ≤ 2^h) {q : Q} (v : req.valid q) :
    Range.Uniform (build S n h) xs (test S q) (d+1+h) :=
  fun _ sub ne => ((build_spec (p.sub sub) (ord.sublist sub) ne
    (Nat.le_trans sub.length_le len)).1.query q v).2

theorem range_answers (p : Local S f n req xs c d) (ord : xs.Pairwise (Step f n))
    (len : xs.length ≤ 2^h) {q : Q} (v : req.valid q) :
    Range.Answers (build S n h) xs (test S q) (req.pass q) :=
  fun _ sub ne => ((build_spec (p.sub sub) (ord.sublist sub) ne
    (Nat.le_trans sub.length_le len)).1.query q v).1

open Range

/-- A complete range index for a fixed normalization. -/
abbrev Index (X A : Type) := Range.Tree (Range.Tree (Tree X A))

def index (r t : Axis X) (s : Service X A Q) (n h : Nat) (xs : List X) :
    Meter (Index X A) := two r t (build s n h) xs

def check (r t : Axis X) (s : Service X A Q) (b : Index X A) (q : Q)
    (v l k : Nat) : Meter Bool := Range.test r t (test s q) l k v (2^t.bits) b

def select (r t : Axis X) (s : Service X A Q) (b : Index X A) (q : Q)
    (v l k : Nat) : Meter Nat :=
  selectLast (fun i => check r t s b q v i k) l k

theorem index_work (r t : Axis X) (p : Local S f n req xs c d)
    (ord : xs.Pairwise (Step f n)) (len : xs.length ≤ 2^h) :
    (index r t S n h xs).work ≤
      1 + (line (rate n h c d) t.bits+4)*(r.bits+1)*xs.length :=
  build_two r t (range_linear p ord len)

def qualified (r t : Axis X) (req : Request X Q) (xs : List X) (q : Q) (v j : Nat) :=
  ∃ x ∈ xs, r.coord x = j ∧ v ≤ t.coord x ∧ req.pass q x

theorem select_spec {r t : Axis X} (r1 : r.valid xs) (r2 : t.valid xs)
    (p : Local S f n req xs c d) (ord : xs.Pairwise (Step f n)) (len : xs.length ≤ 2^h)
    {q : Q} (ok : req.valid q) {l k : Nat} (le : l ≤ k) (v : Nat) {pass : Nat → Bool}
    (eq : ∀ j, l ≤ j → j < k → (pass j = true ↔ qualified r t req xs q v j)) :
    let ans := select r t S (index r t S n h xs).out q v l k
    Rightmost pass l k ans.out ∧
      ans.work ≤ 2 + (fee (fee (d+1+h) t.bits) r.bits+1)*depth (k-l) := by
  apply selectLast_spec le
  intro i li ik
  refine ⟨?_,work_two r t i k v (2^t.bits) (range_uniform p ord len ok)⟩
  apply (spec_two r1 r2 i k v (2^t.bits) (range_answers p ord len ok)).trans
  constructor
  · rintro ⟨x,m,jx,xk,vx,_,px⟩
    exact ⟨_,jx,xk,(eq _ (by omega) xk).mpr ⟨x,m,rfl,vx,px⟩⟩
  · rintro ⟨j,ij,jk,pj⟩
    obtain ⟨x,m,rfl,vx,px⟩ := (eq j (by omega) jk).mp pj
    have := (r2 x m).2
    exact ⟨x,m,ij,jk,vx,by omega,px⟩

end Diameter.Envelope
