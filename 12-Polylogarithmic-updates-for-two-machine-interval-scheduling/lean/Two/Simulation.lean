module
public import Two.BoundedSearch
public import Two.Execution

@[expose] public section
namespace Two.RAM

open Machine

variable {a : Value} {x y : Cell} {s : Nat} {c : Code}

theorem bill_math {μ width j : Nat} (r : j ≤ μ) (e : j ≤ width) (b : Nat) :
    j * arithmetic width b ≤ 16*(μ*b+b^2) := by
  have := Nat.mul_le_mul_right b r
  have := Nat.le_trans (Nat.mul_le_mul_right _ e) (Nat.mul_div_le (b^2) width)
  unfold arithmetic
  rcases Nat.le_total b (b^2/width) with h|h
  · rw [Nat.max_eq_right h]; omega
  rw [Nat.max_eq_left h]; omega

theorem bill_path {μ j t u : Nat} (r : j ≤ μ) (g : t ≤ 16*u) : j*t ≤ 16*(μ*u) := by
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul r g

/-- Every charged extensional execution on a represented input is
implemented by the same code on immutable finite records. -/
theorem simulate {μ width j : Nat} (scale : j ≤ μ) (fit : j ≤ width)
    (e : Machine.Run μ c x y s) (r : Represents a x) :
    ∃ b t, Run width c a b t ∧ Represents b y ∧ j*t ≤ 16*s := by
  induction e generalizing a with
  | copy => exact ⟨_,_,.copy,r,by rw [Nat.mul_one]; omega⟩
  | nil => exact ⟨_,_,.nil,.nil,by rw [Nat.mul_one]; omega⟩
  | lit => exact ⟨_,_,.lit,.num _,bill_path scale (by omega)⟩
  | left =>
    obtain ⟨_,_,rfl,f,_⟩ := r.split
    exact ⟨_,_,.left,f,by rw [Nat.mul_one]; omega⟩
  | right =>
    obtain ⟨_,_,rfl,_,f⟩ := r.split
    exact ⟨_,_,.right,f,by rw [Nat.mul_one]; omega⟩
  | nullYes =>
    rw [r.isNil.mpr rfl]
    exact ⟨_,_,.nullYes,.num _,by rw [Nat.mul_one]; omega⟩
  | nullNo h =>
    exact ⟨_,_,.nullNo (fun q => h (r.isNil.mp q)),.num _,by rw [Nat.mul_one]; omega⟩
  | order =>
    obtain ⟨_,_,rfl,f,g⟩ := r.split
    cases f; cases g
    exact ⟨_,_,.order,.num _,by rw [Nat.mul_one]; omega⟩
  | math =>
    obtain ⟨_,_,rfl,f,g⟩ := r.split
    cases f; cases g
    exact ⟨_,_,.math,.num _,bill_math scale fit _⟩
  | empty => exact ⟨_,_,.empty,.empty,by rw [Nat.mul_one]; omega⟩
  | get =>
    obtain ⟨_,_,rfl,f,g⟩ := r.split
    cases g; cases f with
    | dict _ z => exact ⟨_,_,.get,z _,bill_path scale (get_bound ..)⟩
  | set =>
    obtain ⟨_,_,rfl,f,g⟩ := r.split
    obtain ⟨_,_,rfl,j,k⟩ := g.split
    cases j; cases f with
    | dict p q => exact ⟨_,_,.set,(Represents.dict p q).change _ k,bill_path scale (set_bound ..)⟩
  | seek h =>
    obtain ⟨_,_,rfl,f,g⟩ := r.split
    obtain ⟨_,_,rfl,j,k⟩ := g.split
    cases j; cases k; cases f with
    | dict p q => exact ⟨_,_,.seek,(Represents.dict p q).seek h,bill_path scale (seek_bound ..)⟩
  | both _ _ l u =>
    obtain ⟨_,_,g,b,s⟩ := l r
    obtain ⟨_,_,h,d,t⟩ := u r
    exact ⟨_,_,.both g h,.pair b d,by simp only [Nat.mul_add,Nat.mul_one]; omega⟩
  | seq _ _ l u =>
    obtain ⟨_,_,g,b,s⟩ := l r
    obtain ⟨_,_,h,d,t⟩ := u b
    exact ⟨_,_,.seq g h,d,by simp only [Nat.mul_add,Nat.mul_one]; omega⟩
  | yes _ _ l u =>
    obtain ⟨_,_,g,b,s⟩ := l r
    obtain ⟨_,_,h,d,t⟩ := u r
    rw [b.isNum] at g
    exact ⟨_,_,.yes g h,d,by simp only [Nat.mul_add,Nat.mul_one]; omega⟩
  | no _ _ l u =>
    obtain ⟨_,_,g,b,s⟩ := l r
    obtain ⟨_,_,h,d,t⟩ := u r
    rw [b.isNum] at g
    exact ⟨_,_,.no g h,d,by simp only [Nat.mul_add,Nat.mul_one]; omega⟩
  | stop _ l =>
    obtain ⟨_,_,g,b,s⟩ := l r
    obtain ⟨_,_,rfl,k,y⟩ := b.split
    rw [k.isNum] at g
    exact ⟨_,_,.stop g,y,by simp only [Nat.mul_add,Nat.mul_one]; omega⟩
  | more _ _ l u =>
    obtain ⟨_,_,g,b,s⟩ := l r
    obtain ⟨_,_,rfl,k,y⟩ := b.split
    obtain ⟨_,_,h,d,t⟩ := u y
    rw [k.isNum] at g
    exact ⟨_,_,.more g h,d,by simp only [Nat.mul_add,Nat.mul_one]; omega⟩
  | pathDone _ _ l u =>
    obtain ⟨_,_,g,b,s⟩ := l r
    obtain ⟨_,_,h,d,t⟩ := u r
    rw [b.isNum] at g
    exact ⟨_,_,.pathDone g h,d,by simp only [Nat.mul_add,Nat.mul_one]; omega⟩
  | pathStep _ _ _ _ l u w j =>
    obtain ⟨_,_,g,b,s⟩ := l r
    obtain ⟨_,_,h,d,t⟩ := u r
    obtain ⟨_,_,m,p,o⟩ := w d
    obtain ⟨_,_,q,v,i⟩ := j (.pair r p)
    rw [b.isNum] at g
    exact ⟨_,_,.pathStep g h m q,v,by simp only [Nat.mul_add,Nat.mul_one]; omega⟩
  | forkDone _ _ l u =>
    obtain ⟨_,_,g,b,s⟩ := l r
    obtain ⟨_,_,h,d,t⟩ := u r
    rw [b.isNum] at g
    exact ⟨_,_,.forkDone g h,d,by simp only [Nat.mul_add,Nat.mul_one]; omega⟩
  | forkStep _ _ _ _ _ l u w j i =>
    obtain ⟨_,_,g,b,s⟩ := l r
    obtain ⟨_,_,h,d,t⟩ := u r
    obtain ⟨_,_,rfl,z,y⟩ := d.split
    obtain ⟨_,_,m,p,o⟩ := w z
    obtain ⟨_,_,q,v,k⟩ := j y
    obtain ⟨_,_,f,a,sl⟩ := i (.pair r (.pair p v))
    rw [b.isNum] at g
    exact ⟨_,_,.forkStep g h m q f,a,by simp only [Nat.mul_add,Nat.mul_one]; omega⟩

end Two.RAM
