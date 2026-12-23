module

public import Convolution.Semantics

@[expose] public section
set_option autoImplicit false

/-! Bounds and correctness of the binary trie implementation. -/

namespace MSSC.Datum

theorem get_items (l : List Datum) : (store l).items = l := by
  induction l <;> simp [store,items, *]

theorem store_zip (l r : List Datum) :
    (store l).zip (store r) = store (l.zipWith Datum.pair r) := by
  induction l generalizing r with
  | nil => rfl
  | cons x l ih => cases r <;> simp [zip,store,ih]

theorem digits_unique (n m : Nat) (u v : List Bool) :
    digits n u = digits m v → n=m ∧ u=v := by
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
    rw [digits]
    conv => lhs; rhs; rw [digits]
    split
    · split <;> simp_all
    next hn =>
      split
      · simp
      next hm =>
        intro h
        obtain ⟨p,e⟩ := List.cons.inj (List.cons.inj h).2
        obtain ⟨h₁,h₂⟩ := ih (n/2) (Nat.div_lt_self (by omega) (by decide)) (m/2) e
        by_cases h : n%2=1
        · simp [h] at p; exact ⟨by omega,h₂⟩
        · simp [h] at p; exact ⟨by omega,h₂⟩

theorem digits_bound (n b : Nat) (l : List Bool) (h : n < 2^b) :
    (digits n l).length ≤ 2*b + 1 + l.length := by
  induction b generalizing n with
  | zero =>
    rw [show n=0 by omega,digits]
    simp; omega
  | succ b ih =>
    rw [digits]
    split
    · simp; omega
    · rw [Nat.pow_succ] at h
      have := ih (n/2) (by omega)
      simp only [List.length_cons]
      omega

theorem path_length (x : Datum) (u : List Bool) :
    (x.path u).length ≤ 5*x.width + u.length := by
  induction x generalizing u with
  | flag _ | nil => simp [path,width] <;> omega
  | num n =>
    have := digits_bound n (n.log2+1) u Nat.lt_log2_self
    simp only [path,width,bits,List.length_cons]
    omega
  | signed i =>
    have := digits_bound i.natAbs (i.natAbs.log2+1) u Nat.lt_log2_self
    simp only [path,width,bits,List.length_cons]
    omega
  | pair x y ih ig | cons x y ih ig =>
    have := ih (y.path u)
    have := ig u
    simp only [path,width,List.length_cons]
    omega
  | node v x y iw ih ig =>
    have := iw (x.path (y.path u))
    have := ih (y.path u)
    have := ig u
    simp only [path,width,List.length_cons]
    omega

theorem path_unique {x y : Datum} {u v : List Bool} : x.path u = y.path v → x=y ∧ u=v := by
  induction x generalizing y u v with
  | flag | nil => cases y <;> simp [path]
  | num n =>
    cases y <;> simp [path]
    exact digits_unique _ _ _ _
  | signed i =>
    cases y <;> simp [path]
    intro hp h
    obtain ⟨he,e⟩ := digits_unique _ _ _ _ h
    exact ⟨by omega,e⟩
  | pair _ _ ih ig | cons _ _ ih ig =>
    cases y <;> simp [path]
    intro h
    obtain ⟨e,h⟩ := ih h
    obtain ⟨e',h⟩ := ig h
    exact ⟨⟨e,e'⟩,h⟩
  | node _ _ _ iw ih ig =>
    cases y <;> simp [path]
    intro h
    obtain ⟨e,h⟩ := iw h
    obtain ⟨e',h⟩ := ih h
    obtain ⟨e'',h⟩ := ig h
    exact ⟨⟨e,e',e''⟩,h⟩

theorem find_put (d v t : Datum) (s k : List Bool) :
    find d s (put d v k t) = if s=k then v else find d s t := by
  induction s generalizing k t with
  | nil =>
    cases k with
    | nil => rfl
    | cons b k => cases b <;> rfl
  | cons b s ih =>
    cases k with
    | nil => cases b <;> rfl
    | cons a k => cases a <;> cases b <;> simp [put,find,left,right,ih]

theorem find_empty (d : Datum) (k : List Bool) : find d k .nil = d := by
  induction k with
  | nil => rfl
  | cons b k ih => cases b <;> exact ih

theorem lookup_empty (a : Bool) (k : Datum) :
    (build a []).lookup k = if a then .signed 0 else .nil := by
  exact find_empty _ _

theorem lookup_step (a : Bool) (u v : Datum) (l : List Datum) (k : Datum) :
    (build a (.pair u v :: l)).lookup k =
      if k.path [] = u.path [] then
        let old := (build a l).lookup k
        if a then .signed (v.integer+old.integer) else .cons v old
      else (build a l).lookup k := by
  simp only [lookup,build,List.foldr_cons,insert,fst,snd,find_put]
  split
  · rename_i e; rw [e]
  · rfl

end MSSC.Datum
