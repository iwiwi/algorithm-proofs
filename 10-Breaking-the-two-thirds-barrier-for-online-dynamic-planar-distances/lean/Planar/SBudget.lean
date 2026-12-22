module
public import Planar.STarget

@[expose] public section

namespace Planar.SCPU
open Cell

universe u v
variable {I : Type u} {J : Type v}

structure Ctx (I : Type u) where
  size : I → Nat
  env : I → Cell

namespace Ctx
variable (G : Ctx I)
def use (f : J → I) : Ctx J := ⟨fun j => G.size (f j),fun j => G.env (f j)⟩
def shift (X : I → Cell) : Ctx I := ⟨G.size,X⟩
def extend (X : I → Cell) : Ctx I := G.shift (fun i => .pair (G.env i) (X i))
def log (i : I) := (G.size i).log2+2
def scale (e : Nat) (i : I) := G.log i ^ e

theorem log_pos (i) : 2 ≤ G.log i := by unfold log;omega
theorem pos (e i) : 0 < G.scale e i := Nat.pow_pos (by have := G.log_pos i; omega)
theorem units (e i) : e+1 ≤ G.scale e i := by
  have h := Nat.lt_two_pow_self (n:=e)
  exact Nat.le_trans h (Nat.pow_le_pow_left (G.log_pos i) e)

theorem scale_mono {e f : Nat} (h : e ≤ f) (i) : G.scale e i ≤ G.scale f i :=
  Nat.pow_le_pow_right (by have := G.log_pos i;omega) h

theorem scale_add (a b i) : G.scale a i * G.scale b i = G.scale (a+b) i :=
  (Nat.pow_add _ _ _).symm

theorem join (a b i) : G.scale a i + G.scale b i ≤ G.scale (a+b+1) i := by
  have l := G.scale_mono (Nat.le_add_right a b) i
  have r := G.scale_mono (Nat.le_add_left b a) i
  have v := Nat.mul_le_mul_left (G.scale (a+b) i) (G.log_pos i)
  change _ ≤ G.log i ^ (a+b+1)
  rw [Nat.pow_succ]
  unfold scale at *; omega

def Small (x : I → Nat) := ∃ e, ∀ i, x i ≤ G.scale e i
def Word (x : I → Int) := G.Small (fun i => bits (x i))
def Count (x : I → Nat) := G.Word (fun i => x i)

def Bound (t s : I → Nat) := ∃ e, ∀ i, t i ≤ G.scale e i * (s i + 1)

def Paid (X : I → Cell) (t : I → Nat) :=
  ∃ (p : Cmd) (e : Nat), ∀ i, ∃ k, Run p (G.env i) (X i) k ∧ k ≤ G.scale e i*(t i+1)

def Fast (X : I → Cell) := G.Paid X (fun _ => 0)
def Num (X : I → Int) := G.Fast (fun i => atom (X i)) ∧ G.Word X
def Idx (X : I → Nat) := G.Fast (fun i => nat (X i)) ∧ G.Count X
def Test (X : I → Bool) := G.Fast (fun i => bit (X i))

def Slow (X : I → Cell) := ∃ e, G.Paid X (fun i => (G.size i+2)^e)
def Polynomial (t : I → Nat) := ∃ e, ∀ i, t i ≤ (G.size i+2)^e

variable {G} {s t w : I → Nat} {X Y : I → Cell}

theorem Small.use (a : G.Small s) (f : J → I) : (G.use f).Small (fun j => s (f j)) := by
  obtain ⟨e,k⟩ := a; exact ⟨e,fun j => k (f j)⟩

theorem Small.le (a : G.Small s) (f : ∀ i, t i ≤ s i) : G.Small t := by
  obtain ⟨e,k⟩ := a;exact ⟨e,fun i => Nat.le_trans (f i) (k i)⟩

theorem Small.const (G : Ctx I) (k : Nat) : G.Small (fun _ => k) :=
  ⟨k,fun i => Nat.le_trans (Nat.le_succ _) (G.units k i)⟩

theorem Small.add (a : G.Small s) (b : G.Small t) : G.Small (fun i => s i+t i) := by
  obtain ⟨e,k⟩ := a;obtain ⟨f,l⟩ := b
  exact ⟨e+f+1,fun i => Nat.le_trans (Nat.add_le_add (k i) (l i)) (G.join _ _ i)⟩

theorem Small.mul (a : G.Small s) (b : G.Small t) : G.Small (fun i => s i*t i) := by
  obtain ⟨e,k⟩ := a;obtain ⟨f,l⟩ := b
  exact ⟨e+f,fun i => (G.scale_add _ _ i) ▸ Nat.mul_le_mul (k i) (l i)⟩

theorem small_log (G : Ctx I) : G.Small G.log := ⟨1,by simp [scale]⟩

theorem Bound.le (G : Ctx I) (a : ∀ i, s i ≤ t i) : G.Bound s t := by
  refine ⟨0,fun i => ?_⟩
  have := a i
  simp [scale];omega

theorem Bound.trans (a : G.Bound s t) (b : G.Bound t w) : G.Bound s w := by
  obtain ⟨e,k⟩ := a;obtain ⟨f,l⟩ := b
  refine ⟨e+(f+0+1),fun i => ?_⟩
  rw [←G.scale_add,Nat.mul_assoc]
  refine Nat.le_trans (k i) (Nat.mul_le_mul_left _ ?_)
  have one : 1 ≤ G.scale 0 i * (w i+1) := by simp [scale]
  have h := Nat.mul_le_mul_right (w i+1) (G.join f 0 i)
  rw [Nat.add_mul] at h
  exact Nat.le_trans (Nat.add_le_add (l i) one) h

theorem Paid.weaken (p : G.Paid X s) (b : G.Bound s t) : G.Paid X t := by
  obtain ⟨p,e,h⟩ := p
  obtain ⟨f,hf⟩ := b
  refine ⟨p,e+(f+0+1),fun i => ?_⟩
  obtain ⟨k,u,l⟩ := h i
  refine ⟨k,u,Nat.le_trans l ?_⟩
  rw [←G.scale_add,Nat.mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  have one : 1 ≤ G.scale 0 i * (t i+1) := by simp [scale]
  have z := Nat.mul_le_mul_right (t i+1) (G.join f 0 i)
  rw [Nat.add_mul] at z
  exact Nat.le_trans (Nat.add_le_add (hf i) one) z

theorem Paid.le (p : G.Paid X s) (b : ∀ i, s i ≤ t i) : G.Paid X t :=
  p.weaken (Bound.le G b)

theorem Paid.use (p : G.Paid X s) (f : J → I) :
    (G.use f).Paid (fun j => X (f j)) (fun j => s (f j)) := by
  obtain ⟨p,e,h⟩ := p
  exact ⟨p,e,fun j => h (f j)⟩

theorem Fast.use (p : G.Fast X) (f : J → I) :
    (G.use f).Fast (fun j => X (f j)) := Paid.use p f

theorem Fast.paid (p : G.Fast X) (s : I → Nat) : G.Paid X s :=
  Paid.le p fun _ => Nat.zero_le _

end Ctx
end Planar.SCPU
