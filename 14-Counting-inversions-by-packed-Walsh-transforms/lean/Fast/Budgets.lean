module

public import Fast.Block

@[expose] public section
namespace Fast

/-- Exponent bookkeeping for small integer parameters. -/
structure Dom (b x n : ℕ) : Prop where
  base : 2 ≤ b
  le : x ≤ b^n

namespace Dom
variable {b x y n m : ℕ}

theorem var (h : 2 ≤ b) : Dom b b 1 := ⟨h,by simp⟩
theorem one (h : 2 ≤ b) : Dom b 1 0 := ⟨h,by simp⟩

theorem const (h : 2 ≤ b) (e : x ≤ 2^n) : Dom b x n :=
  ⟨h,e.trans (Nat.pow_le_pow_left h _)⟩

theorem more (h : Dom b x n) (e : n ≤ m) : Dom b x m :=
  ⟨h.base,h.le.trans (Nat.pow_le_pow_right (by have := h.base; omega) e)⟩

theorem grow (h : Dom b x n) (e : b ≤ y) : Dom y x n :=
  ⟨h.base.trans e,h.le.trans (Nat.pow_le_pow_left e _)⟩

theorem less (h : Dom b x n) (e : y ≤ x) : Dom b y n := ⟨h.base,e.trans h.le⟩

theorem times (h : Dom b x n) (k : Dom b y m) : Dom b (x*y) (n+m) :=
  ⟨h.base,by rw [pow_add]; exact Nat.mul_le_mul h.le k.le⟩

theorem plus (h : Dom b x n) (k : Dom b y m) : Dom b (x+y) (max n m + 1) := by
  refine ⟨h.base,?_⟩
  rw [pow_succ]
  calc
    _ ≤ _ := Nat.add_le_add (h.more (le_max_left n m)).le (k.more (le_max_right n m)).le
    _ = _ := (Nat.mul_two _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ h.base

theorem pow (h : Dom b x n) (m : ℕ) : Dom b (x^m) (n*m) :=
  ⟨h.base,by rw [pow_mul]; exact Nat.pow_le_pow_left h.le _⟩

end Dom

def plain (v w m t : ℕ) :=
  (v+1) + m*(w+1) + m + (m+1) + t*(m*v+1) + (t+1) + 1 + 2

def coeffRate (p t : ℕ) := (p+1) + t*2*(p+1)

theorem route_bound {v w m t p c : ℕ} (h : m*w ≤ v) :
    routeCost v w m (p+1) t (c+1) + 2*v ≤
      v * (plain v w m t + coeffRate p t * (c+2)) := by
  unfold routeCost rkcost plain coeffRate
  have h1 := Nat.mul_le_mul_right (v+1) h
  have h2 := Nat.mul_le_mul_right ((p+1)*(c+1)) h
  have h3 := Nat.mul_le_mul_left (v*((p+1)+t*2*(p+1))) (show c+1 ≤ c+2 by omega)
  linear_combination (norm := (apply le_of_eq; ring)) h1 + h2 + h3

def plainTotal (v w m t g : ℕ) :=
  7*((2*g+1)*plain v w m t + 2) + 6*m+10+2+5

def recTotal (p t g : ℕ) := 7*(2*g+1)*coeffRate p t + 6*(1+p)

theorem local_bound {r v w m t p g c : ℕ} (h : m*w ≤ v) (hr : m*m ≤ r) :
    localCost r m v w t p g c ≤ r*v * (plainTotal v w m t g + recTotal p t g * (c+2)) := by
  have hm : m ≤ r := Nat.le_trans (by nlinarith : m ≤ m*m) hr
  have h1 := Nat.mul_le_mul_left (7*r*(2*g+1)) (route_bound (t:=t) (p:=p) (c:=c) h)
  have h2 := Nat.mul_le_mul_left (v*6*(c+2))
    (Nat.add_le_add hr (Nat.mul_le_mul_right p hm))
  have h3 := Nat.mul_le_mul_left (v*10) hm
  have h4 := Nat.mul_le_mul_left (v*2) hr
  unfold localCost batchCost repairCost plainTotal recTotal
  linear_combination (norm := (apply le_of_eq; ring)) h1 + h2 + h3 + h4

variable {u b r m v w t p g c : ℕ}

theorem small_plain (hm : 1 ≤ m) (hv : 1 ≤ v) (hw : m*w ≤ v)
    (ht : 1 ≤ t) (hg : 1 ≤ g) : plainTotal v w m t g ≤ 512*g*m*v*t := by
  have x1 : m ≤ m*v := Nat.le_mul_of_pos_right _ hv
  have x2 : v ≤ m*v := Nat.le_mul_of_pos_left _ hm
  have x3 : m*v ≤ m*v*t := Nat.le_mul_of_pos_right _ ht
  have x4 : t ≤ m*v*t := Nat.le_mul_of_pos_left _ (hm.trans x1)
  have bound : plain v w m t ≤ 16*(m*v*t) := by
    unfold plain
    linarith
  have x5 : m*v*t ≤ g*(m*v*t) := Nat.le_mul_of_pos_left _ hg
  have x6 := Nat.mul_le_mul_left (2*g+1) bound
  unfold plainTotal
  linarith

theorem small_rec (ht : 1 ≤ t) (hg : 1 ≤ g) :
    recTotal p t g ≤ 128*g*t*(p+1) := by
  have x1 : p+1 ≤ t*(p+1) := Nat.le_mul_of_pos_left _ ht
  have x2 : t*(p+1) ≤ g*(t*(p+1)) := Nat.le_mul_of_pos_left _ hg
  have x3 := Nat.mul_le_mul_left g x1
  unfold recTotal coeffRate
  linarith

theorem local_budget (h : 1024 ≤ b) (hu : b^6 ≤ u)
    (hm : 1 ≤ m) (hm' : m ≤ 2*u^2) (hv : v = u^8) (hp : p+1 ≤ b^9)
    (ht : 1 ≤ t) (ht' : t ≤ b^4) (hg : 1 ≤ g) (hg' : g ≤ u*b)
    (hw : m*w ≤ v) (hr : m*m ≤ r) :
    localCost r m v w t p g c ≤ r*v*(u^12+u*b^15*(c+2)) := by
  have hb : 0 < b := by omega
  have h1 : 1 ≤ v := by rw [hv]; exact Nat.pow_pos ((Nat.pow_pos hb).trans_le hu)
  have ha : plainTotal v w m t g ≤ u^12 := by
    apply (small_plain hm h1 hw ht hg).trans
    calc
      _ ≤ 512*(u*b)*(2*u^2)*u^8*b^4 := by rw [hv]; gcongr
      _ = u^11*(b^5*1024) := by ring
      _ ≤ u^11*u := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left (b^5) h).trans
        (by rw [← pow_succ]; exact hu))
      _ = u^12 := (pow_succ _ _).symm
  have hd : recTotal p t g ≤ u*b^15 := by
    apply (small_rec ht hg).trans
    calc
      _ ≤ 128*(u*b)*b^4*b^9 := by gcongr
      _ = u*(b^14*128) := by ring
      _ ≤ u*(b^14*b) := by gcongr; omega
      _ = _ := by rw [← pow_succ]
  exact (local_bound hw hr).trans (Nat.mul_le_mul_left _ (Nat.add_le_add ha
    (Nat.mul_le_mul_right _ hd)))

end Fast
