module

public import Convolution.Cover.Complete
public import Convolution.Rate.Certificate

@[expose] public section
set_option autoImplicit false

/-!
Enumerate the counts in the first half and the three intersection
counts in that half. Keep all allocations whose two frequencies attain
the polynomial threshold. Combining the two greedy covers costs a
polynomial times count/freq, including multiplicities.
-/

namespace MSSC

abbrev Triple := Nat × Nat × Nat
abbrev Allocation := Triple × Triple

def triples (n : Nat) := cross (List.range (n+1)) (cross (List.range (n+1)) (List.range (n+1)))
def box (n : Nat) := cross (triples n) (triples n)

def firstBlock (u : Allocation) : Block := ⟨u.1.1,u.1.2.1,u.1.2.2,u.2.1,u.2.2.1,u.2.2.2⟩

theorem triples_mem {n : Nat} {u : Triple} :
    u ∈ triples n ↔ u.1 ≤ n ∧ u.2.1 ≤ n ∧ u.2.2 ≤ n := by
  rcases u with ⟨i,j,k⟩
  simp [triples,mem_cross,Nat.lt_succ_iff]

theorem box_length (n : Nat) : (box n).length = (n+1)^6 := by
  simp only [box,triples,length_cross,List.length_range,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  ac_rfl

theorem block_shape {n : Nat} {u : Allocation} (hu : u ∈ box n) :
    (firstBlock u).a ≤ n ∧ (firstBlock u).b ≤ n ∧ (firstBlock u).c ≤ n ∧
    (firstBlock u).x ≤ n ∧ (firstBlock u).y ≤ n ∧ (firstBlock u).z ≤ n := by
  obtain ⟨h,g⟩ := mem_cross.mp hu
  obtain ⟨a,b,c⟩ := triples_mem.mp h
  exact ⟨a,b,c,triples_mem.mp g⟩

namespace Block
variable (t : Block)

def cushion := (t.n+1)*(t.n+1)*(t.n+1)

def lastBlock (u : Allocation) : Block :=
  let f := firstBlock u
  ⟨t.a-f.a,t.b-f.b,t.c-f.c,t.x-f.x,t.y-f.y,t.z-f.z⟩

def good (u : Allocation) :=
  let f := firstBlock u
  let l := t.lastBlock u
  decide (f.n = t.n/2) && decide (f.n+l.n=t.n) && decide (f.d+l.d=t.d) &&
    decide (t.freq ≤ t.cushion*(f.freq*l.freq))

def allocations := (box t.n).filter t.good

def joinMasks (g : Block → List Mask) (u : Allocation) :=
  (cross (g (firstBlock u)) (g (t.lastBlock u))).map (fun p => p.1++p.2)

def cover : Nat → Block → List Mask
  | 0, b => b.family
  | h+1, b => b.allocations.flatMap (b.joinMasks (cover h))

theorem allocations_size (t : Block) : t.allocations.length ≤ (t.n+1)^6 :=
  Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq (box_length _))

variable {t} {u : Allocation}

theorem properties (hu : u ∈ t.allocations) :
    (firstBlock u).n = t.n/2 ∧ (firstBlock u).n+(t.lastBlock u).n=t.n ∧
    (firstBlock u).d+(t.lastBlock u).d=t.d ∧
    t.freq ≤ t.cushion*((firstBlock u).freq*(t.lastBlock u).freq) := by
  have h := (List.mem_filter.mp hu).2
  simpa [good,and_assoc] using h

theorem positive (hf : 0 < t.freq) (hu : u ∈ t.allocations) :
    0 < (firstBlock u).freq ∧ 0 < (t.lastBlock u).freq := by
  have h := Nat.lt_of_lt_of_le hf (properties hu).2.2.2
  have e := Nat.pos_of_mul_pos_left h
  exact ⟨Nat.pos_of_mul_pos_right e,Nat.pos_of_mul_pos_left e⟩

theorem joined (t : Block) (g : Block → List Mask) (u : Allocation) :
    (t.joinMasks g u).length = (g (firstBlock u)).length * (g (t.lastBlock u)).length := by
  rw [joinMasks,List.length_map,length_cross]

theorem valid {D : Mask} {h : Nat} (hf : 0 < t.freq) (hD : D ∈ t.cover h) :
    D ∈ layer t.n t.d := by
  induction h generalizing t D with
  | zero => exact t.valid_mask hf hD
  | succ h ih =>
    rw [cover] at hD
    obtain ⟨v,hv,hD⟩ := List.mem_flatMap.mp hD
    obtain ⟨⟨P,Q⟩,hp,rfl⟩ := List.mem_map.mp hD
    obtain ⟨hP,hQ⟩ := mem_cross.mp hp
    obtain ⟨_,hn,hd,_⟩ := properties hv
    obtain ⟨h₁,h₂⟩ := mem_layer.mp (ih (positive hf hv).1 hP)
    obtain ⟨g₁,g₂⟩ := mem_layer.mp (ih (positive hf hv).2 hQ)
    simp only [mem_layer,List.length_append,pop_append,h₁,h₂,g₁,g₂,hn,hd,and_self]

/-- Polynomial losses at a fixed number of levels. -/
def slack (n : Nat) : Nat → Nat
  | 0 => (2*n+1)*2
  | h+1 => (n+1)^6 * ((n+1)*(n+1)*(n+1)*(slack n h * slack n h))

theorem slack_mono {m n : Nat} (hm : m ≤ n) (h : Nat) : slack m h ≤ slack n h := by
  have g := Nat.succ_le_succ hm
  induction h with
  | zero => simp only [slack]; omega
  | succ h ih =>
    rw [slack,slack]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left g _)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul g g) g) (Nat.mul_le_mul ih ih))

theorem join_bound {h : Nat} (hf : 0 < t.freq) (hu : u ∈ t.allocations)
    (hi : ∀ b : Block, 0 < b.freq → (b.cover h).length*b.freq ≤ slack b.n h*b.count) :
    (t.joinMasks (cover h) u).length * t.freq ≤
      t.cushion*(slack t.n h * slack t.n h)*t.count := by
  let f := firstBlock u
  let l := t.lastBlock u
  obtain ⟨_,hn,hd,he⟩ := properties hu
  have hc : f.count*l.count ≤ t.count := by
    have g := binom_join f.n l.n f.d l.d
    rw [hn,hd] at g
    exact g
  have ha := Nat.le_trans (hi f (positive hf hu).1)
    (Nat.mul_le_mul_right _ (slack_mono (show f.n ≤ t.n by unfold f; omega) h))
  have hb := Nat.le_trans (hi l (positive hf hu).2)
    (Nat.mul_le_mul_right _ (slack_mono (show l.n ≤ t.n by unfold l; omega) h))
  rw [joined]
  apply Nat.le_trans (Nat.mul_le_mul_left _ he)
  calc
    _ = t.cushion * (((f.cover h).length*f.freq)*((l.cover h).length*l.freq)) := by
      unfold f l; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hb)
    _ = t.cushion*(slack t.n h * slack t.n h)*(f.count*l.count) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hc

theorem bound (h : Nat) (t : Block) (hf : 0 < t.freq) :
    (t.cover h).length*t.freq ≤ slack t.n h*t.count := by
  induction h generalizing t with
  | zero =>
    rw [cover,family_length]
    exact t.copies_bound
  | succ h ih =>
    rw [cover,length_bind,← mass_mul_right]
    apply Nat.le_trans (mass_bound fun _ hu => join_bound hf hu ih)
    rw [slack,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ t.allocations_size)

theorem length_bound (h : Nat) (t : Block) (hf : 0 < t.freq) :
    (t.cover h).length ≤ slack t.n h*2^t.n :=
  Nat.le_trans (Nat.le_mul_of_pos_right _ hf)
    (Nat.le_trans (t.bound h hf) (Nat.mul_le_mul_left _ (binom_le ..)))

end Block

namespace Profile
variable (t : Profile)

def frame : Block := ⟨t.a,t.b,t.c,t.x,t.y,t.z⟩
def masks := t.frame.cover 2
def tax := Block.slack t.n 2 * (8192*t.cushion)

theorem valid_mask {t : Profile} {D : Mask} (hD : D ∈ t.masks) : D ∈ layer t.n t.d :=
  Block.valid (t := t.frame) (h := 2) t.freq_pos hD

theorem masks_bound : t.masks.length * chartRate t ≤ t.tax * (rate t.n+1) := by
  have b : t.masks.length*t.freq ≤ Block.slack t.n 2*t.count :=
    t.frame.bound 2 t.freq_pos
  apply Nat.le_of_mul_le_mul_left _ t.freq_pos
  rw [← Nat.mul_assoc,Nat.mul_comm t.freq]
  apply Nat.le_trans (Nat.mul_le_mul_right _ b)
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ t.total_bound)
  exact Nat.le_of_eq (by unfold tax; ac_rfl)

end Profile
end MSSC
