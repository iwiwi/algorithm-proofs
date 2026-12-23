module

public import Convolution.Digits.Linear

@[expose] public section
set_option autoImplicit false

/-! Sparse tests of long-integer equations. The machine only computes
the restrictions of these rows to the first m coordinates. -/

namespace MSSC.Pivot

abbrev Vec := Nat → Int
abbrev Basis := List (Nat × Vec)

def dot (m : Nat) (v x : Vec) : Int := total (List.range m) fun j => v j * x j

def lin (b : Basis) (c : Vec) : Vec :=
  fun i => total b fun r => c r.1 * r.2 i

def price (b : Basis) (i : Nat) : Nat := mass b fun r => (r.2 i).natAbs

def limit (u : Nat) := 8*2^(2*u)

def bounded (m z : Nat) (v : Vec) := ∀ i < m, (v i).natAbs ≤ z

def zeros (m : Nat) (b : Basis) (x : Vec) := ∀ r ∈ b, dot m r.2 x = 0

def liftable (m : Nat) (b : Basis) (v : Vec) (d : Int) (z : Vec) :=
  ∃ c : Vec, ∀ i < m, v i = d * z i + lin b c i

variable {u v w x y : Vec} {m n : Nat} {b : Basis} {D E : Int}

theorem dot_congr (h : ∀ i < m, v i = w i) (x : Vec) : dot m v x = dot m w x :=
  total_congr fun i hi => congrArg (· * x i) (h i (List.mem_range.mp hi))

theorem dot_add (m : Nat) (v w x : Vec) :
    dot m (fun i => v i + w i) x = dot m v x + dot m w x := by
  simp only [dot,Int.add_mul,total_add]

theorem dot_sub (m : Nat) (v w x : Vec) :
    dot m (fun i => v i - w i) x = dot m v x - dot m w x := by
  simp only [dot,Int.sub_mul,total_sub]

theorem dot_mul (m : Nat) (k : Int) (v x : Vec) :
    dot m (fun i => k*v i) x = k * dot m v x := by
  simp only [dot,Int.mul_assoc,total_mul_left]

theorem dot_lin (h : zeros m b x) (c : Vec) : dot m (lin b c) x = 0 := by
  induction b with
  | nil => simp [dot,lin]
  | cons r b ih =>
    have e : lin (r::b) c = fun i => c r.1 * r.2 i + lin b c i := by
      funext i; simp only [lin,total_cons]
    rw [e,dot_add,dot_mul,h r (by simp),ih (fun t ht => h t (by simp [ht]))]
    simp

theorem lin_add (b : Basis) (u v : Vec) (i : Nat) :
    lin b (fun j => u j + v j) i = lin b u i + lin b v i := by
  simp only [lin,Int.add_mul,total_add]

theorem lin_mul (b : Basis) (k : Int) (u : Vec) (i : Nat) :
    lin b (fun j => k*u j) i = k * lin b u i := by
  simp only [lin,Int.mul_assoc,total_mul_left]

theorem lin_diff (b : Basis) (u v : Vec) (i : Nat) :
    lin b (fun j => u j - v j) i = lin b u i - lin b v i := by
  simp only [lin,Int.sub_mul,total_sub]

namespace liftable

theorem ident (m : Nat) (b : Basis) (v : Vec) : liftable m b v 1 v :=
  ⟨fun _ => 0,fun i _ => by simp [lin]⟩

theorem trans (h : liftable m b u D v) (g : liftable m b v E w) :
    liftable m b u (D*E) w := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,g⟩ := g
  refine ⟨fun j => D*d j+c j,fun i hi => ?_⟩
  rw [h _ hi,g _ hi,lin_add,lin_mul,Int.mul_add,Int.mul_assoc,Int.add_assoc]

theorem scale (h : liftable m b u D v) (hz : zeros m b x) :
    dot m u x = D*dot m v x := by
  obtain ⟨c,h⟩ := h
  rw [dot_congr (w:=fun i => D*v i+lin b c i) h,dot_add,dot_lin hz,dot_mul,Int.add_zero]

end liftable
end MSSC.Pivot
