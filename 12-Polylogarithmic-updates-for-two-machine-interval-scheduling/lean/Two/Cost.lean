module

public import Two.Machine

@[expose] public section

namespace Two.Machine

open Cell

/-! Bounds closed under the finite combinators of the machine.
An index names a mathematical execution. It is never passed to the code.
The only runtime input is the single value returned by Context.input. -/

variable {I J : Type}

structure Context (I : Type) where
  input : I → Cell
  size : I → Nat
  ample : ∀ i, 2 ≤ size i

def Context.pull (D : Context I) (g : J → I) : Context J :=
  ⟨fun j => D.input (g j),fun j => D.size (g j),fun j => D.ample (g j)⟩

def Context.withInput (D : Context I) (a : I → Cell) : Context I :=
  ⟨a,D.size,D.ample⟩

def Context.plus (D : Context I) (x : I → Cell) : Context I :=
  D.withInput fun i => pair (D.input i) (x i)

/-- A size bound with an explicit degree. Scalars normally use degree one. -/
def Poly (D : Context I) (f : I → Nat) (e : Nat := 1) :=
  ∃ c : Nat, ∀ i, f i ≤ c * D.size i ^ e

/-- Pay two powers for arithmetic before counting additional powers. -/
def scale (D : Context I) (i : I) (d : Nat) := D.size i ^ (d+2)

/-- One code and a single coefficient for all members of this execution family. -/
structure Work (d : Nat) (D : Context I) (m : I → Nat) (f : I → Cell) where
  code : Code
  bound : ∃ c : Nat, ∀ i, Within (D.size i) code (D.input i) (f i) (c * scale D i d * m i)

abbrev Fast (d : Nat) (D : Context I) (f : I → Cell) := Work d D (fun _ => 1) f

/-- Every numerical operand has bit length at most linear in the size parameter. -/
def Short (D : Context I) (f : I → Int) := Poly D (fun i => bits (f i))

structure Word (d : Nat) (D : Context I) (f : I → Int) where
  read : Fast d D (fun i => num (f i))
  small : Short D f

variable {D : Context I} {m n : I → Nat} {a b c : I → Cell} {x y : I → Int}
  {d e j : Nat}

theorem Context.pos (D : Context I) (i : I) : 1 ≤ D.size i :=
  Nat.le_trans (by decide) (D.ample i)

theorem pow_inc (D : Context I) (i : I) {k l : Nat} (e : k ≤ l) :
    D.size i ^ k ≤ D.size i ^ l :=
  Nat.pow_le_pow_right (D.pos i) e

theorem base_one (D : Context I) (i : I) (k : Nat) : 1 ≤ D.size i ^ k :=
  (pow_inc D i (Nat.zero_le k))

theorem scale_one (D : Context I) (i : I) (d : Nat) : 1 ≤ scale D i d :=
  base_one D i _

theorem scale_size (D : Context I) (i : I) (d : Nat) : D.size i ≤ scale D i d := by
  simpa only [scale,Nat.pow_one] using pow_inc D i (show 1 ≤ d+2 by omega)

theorem scale_shift (D : Context I) (i : I) (d e : Nat) :
    scale D i (d+e) = scale D i d * D.size i ^ e := by
  rw [scale,scale,show d+e+2=d+2+e by omega,Nat.pow_add]

theorem Poly.const (D : Context I) (k : Nat) : Poly D (fun _ => k) :=
  ⟨k,fun i => Nat.le_mul_of_pos_right k (base_one D i _)⟩

theorem Poly.fixed (D : Context I) (k : Nat) : Poly D (fun _ => k) 0 :=
  ⟨k,fun _ => by simp⟩

theorem Poly.size (D : Context I) : Poly D D.size := ⟨1,fun _ => by simp⟩

theorem Poly.mono (h : Poly D m e) (l : ∀ i, n i ≤ m i) : Poly D n e := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun i => Nat.le_trans (l i) (hk i)⟩

theorem Poly.pull (h : Poly D m e) (g : J → I) : Poly (D.pull g) (fun j => m (g j)) e := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun j => hk (g j)⟩

theorem Poly.up (h : Poly D m e) (b : e ≤ j) : Poly D m j := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun i => Nat.le_trans (hk i) (Nat.mul_le_mul_left _ (pow_inc D i b))⟩

theorem Poly.add (h : Poly D m e) (t : Poly D n e) : Poly D (fun i => m i + n i) e := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := t
  exact ⟨k+l,fun i => by rw [Nat.add_mul]; exact Nat.add_le_add (hk i) (hl i)⟩

theorem Poly.mul (h : Poly D m e) (t : Poly D n j) : Poly D (fun i => m i * n i) (e+j) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := t
  refine ⟨k*l,fun i => ?_⟩
  apply Nat.le_trans (Nat.mul_le_mul (hk i) (hl i))
  rw [Nat.pow_add]
  exact Nat.le_of_eq (by ac_rfl)

theorem Poly.pow (h : Poly D m e) (k : Nat) : Poly D (fun i => m i ^ k) (e*k) := by
  obtain ⟨l,hl⟩ := h
  refine ⟨l^k,fun i => ?_⟩
  apply Nat.le_trans (Nat.pow_le_pow_left (hl i) k)
  rw [Nat.pow_mul,Nat.mul_pow]
  exact Nat.le_refl _

theorem Within.up {μ p a b i j} (r : Within μ p a b i) (e : i ≤ j) : Within μ p a b j := by
  obtain ⟨t,ht,hl⟩ := r
  exact ⟨t,ht,Nat.le_trans hl e⟩

def Work.pull (h : Work d D m a) (g : J → I) :
    Work d (D.pull g) (fun j => m (g j)) (fun j => a (g j)) := by
  refine ⟨h.code,?_⟩
  obtain ⟨k,hk⟩ := h.bound
  exact ⟨k,fun j => hk (g j)⟩

def Work.raiseTo (h : Work d D m a) (j : Nat) (le : d ≤ j := by decide) : Work j D m a := by
  refine ⟨h.code,?_⟩
  obtain ⟨k,hk⟩ := h.bound
  refine ⟨k,fun i => (hk i).up ?_⟩
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (pow_inc D i (Nat.add_le_add_right le 2)))

def Work.weaken (h : Work d D m a) (l : ∀ i, m i ≤ n i) : Work d D n a := by
  refine ⟨h.code,?_⟩
  obtain ⟨k,hk⟩ := h.bound
  exact ⟨k,fun i => (hk i).up (Nat.mul_le_mul_left _ (l i))⟩

def Work.relax {u : I → Nat} (h : Work d D m a) (p : Poly D u e)
    (l : ∀ i, m i ≤ u i * n i) : Work (d+e) D n a := by
  refine ⟨h.code,?_⟩
  obtain ⟨k,hk⟩ := h.bound
  obtain ⟨r,hr⟩ := p
  refine ⟨k*r,fun i => (hk i).up ?_⟩
  apply Nat.le_trans (Nat.mul_le_mul_left _
    (Nat.le_trans (l i) (Nat.mul_le_mul_right _ (hr i))))
  rw [scale_shift]
  exact Nat.le_of_eq (by ac_rfl)

def Work.fast (h : Work d D m a) (e : Poly D m) : Fast (d+1) D a :=
  h.relax e (fun i => by simp)

def Work.eq (h : Work d D m a) (e : ∀ i, a i = b i) : Work d D m b := by
  rw [← funext e]
  exact h

theorem Run.pos {μ f a b t} (h : Run μ f a b t) : μ ≤ t := by
  cases h <;> first | omega | (apply Nat.le_mul_of_pos_right; unfold bits; omega) |
    (apply Nat.le_trans _ (Nat.le_add_right ..); apply Nat.le_mul_of_pos_right; unfold bits; omega)

theorem Work.pos (h : Work d D m a) (i : I) : 1 ≤ m i := by
  obtain ⟨p,k,hk⟩ := h
  obtain ⟨t,ht,hl⟩ := hk i
  have := Nat.le_trans (D.pos i) ht.pos
  by_cases e : m i = 0
  · simp [e] at hl
    omega
  · omega

theorem glue {i j s μ : Nat} (k l m : Nat) (p : μ ≤ s) (hm : 1 ≤ m)
    (hi : i ≤ k*s*m) (hj : j ≤ l*s*m) : i+j+μ ≤ (k+l+1)*s*m := by
  have q := Nat.le_trans p (Nat.le_mul_of_pos_right _ hm)
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.one_mul]
  omega

def Work.both (ha : Work d D m a) (hb : Work d D m b) :
    Work d D m (fun i => pair (a i) (b i)) := by
  have pos := ha.pos
  refine ⟨.both ha.code hb.code,?_⟩
  obtain ⟨k,hk⟩ := ha.bound
  obtain ⟨l,hl⟩ := hb.bound
  refine ⟨k+l+1,fun i => ?_⟩
  obtain ⟨_,h,u⟩ := hk i
  obtain ⟨_,h',u'⟩ := hl i
  exact ⟨_,.both h h',glue k l (m i) (scale_size D i d) (pos i) u u'⟩

def Work.thenDo (ha : Work d D m a) (hb : Work d (D.withInput a) m b) :
    Work d D m b := by
  have pos := ha.pos
  refine ⟨.seq ha.code hb.code,?_⟩
  obtain ⟨k,hk⟩ := ha.bound
  obtain ⟨l,hl⟩ := hb.bound
  refine ⟨k+l+1,fun i => ?_⟩
  obtain ⟨_,h,u⟩ := hk i
  obtain ⟨_,h',u'⟩ := hl i
  exact ⟨_,.seq h h',glue k l (m i) (scale_size D i d) (pos i) u u'⟩

def Work.bind (ha : Work d D m a) (hb : Work d (D.plus a) m b) :
    Work d D m b := by
  have inD : Fast d D D.input := ⟨.copy,1,fun i => ⟨_,.copy,by simpa using scale_size D i d⟩⟩
  exact ((inD.weaken ha.pos).both ha).thenDo hb

def Fast.input (D : Context I) : Fast d D D.input :=
  ⟨.copy,1,fun i => ⟨_,.copy,by simpa using scale_size D i d⟩⟩

def Fast.nil (D : Context I) : Fast d D (fun _ => .nil) :=
  ⟨.nil,1,fun i => ⟨_,.nil,by simpa using scale_size D i d⟩⟩

def Fast.empty (D : Context I) : Fast d D (fun _ => .dict (fun _ => .nil)) :=
  ⟨.empty,1,fun i => ⟨_,.empty,by simpa using scale_size D i d⟩⟩

def Work.unary (ha : Work d D m a) (p : Code) (u : Poly D n e)
    (r : ∀ i, Run (D.size i) p (a i) (b i) (n i)) (le : e ≤ d+2 := by omega) : Work d D m b := by
  refine ha.thenDo ⟨p,?_⟩
  obtain ⟨k,hk⟩ := u
  exact ⟨k,fun i => ⟨_,r i,Nat.le_trans (Nat.le_trans (hk i) (Nat.mul_le_mul_left _ (pow_inc D i le)))
    (Nat.le_mul_of_pos_right _ (ha.pos i))⟩⟩

def Work.left (h : Work d D m (fun i => pair (a i) (b i))) : Work d D m a :=
  h.unary .left (Poly.size D) (fun _ => .left)

def Work.right (h : Work d D m (fun i => pair (a i) (b i))) : Work d D m b :=
  h.unary .right (Poly.size D) (fun _ => .right)

def Work.plus (ha : Work d D m a) (b : I → Cell) : Work d (D.plus b) m a :=
  (Work.left (a:=D.input) (b:=b) (Fast.input (D.plus b)) |>.weaken ha.pos).thenDo ha

def Fast.last (D : Context I) (a : I → Cell) : Fast d (D.plus a) a :=
  Work.right (a:=D.input) (b:=a) (Fast.input (D.plus a))

end Two.Machine
