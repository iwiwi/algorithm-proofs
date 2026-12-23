module

public import Convolution.Reserve.Volume
public import Convolution.Cover.Work

@[expose] public section
set_option autoImplicit false

namespace MSSC.Reserve

/-- Count a partition of the positions and color each side. The same
objects can be counted by first coloring, then choosing the partition
independently in each color. -/
theorem balance (a b c x y z : Nat) :
    binom ((a+b+c)+(x+y+z)) (x+y+z) * (ways a b c * ways x y z) =
      (binom (a+x) x * binom (b+y) y * binom (c+z) z) * ways (a+x) (b+y) (c+z) := by
  have pos := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (fac_pos a) (fac_pos b)) (fac_pos c))
    (Nat.mul_pos (Nat.mul_pos (fac_pos x) (fac_pos y)) (fac_pos z))
  apply Nat.eq_of_mul_eq_mul_right pos
  rw [Nat.mul_assoc]
  have swap (i j : Nat) : binom (i+j) j * (fac i*fac j) = fac (i+j) := by
    rw [Nat.add_comm,Nat.mul_comm (fac i),fac_pair]
  have both {e f u v : Nat} (a : e=f) (b : u=v) : e*u=f*v := by rw [a,b]
  have e := both (fac_ways a b c) (fac_ways x y z)
  rw [Nat.mul_mul_mul_comm] at e
  rw [e,swap]
  have g := both (both (swap a x) (swap b y)) (swap c z)
  rw [Nat.mul_right_comm _ (ways (a+x) (b+y) (c+z))]
  rw [show binom (a+x) x * binom (b+y) y * binom (c+z) z *
      (fac a*fac b*fac c*(fac x*fac y*fac z)) =
      binom (a+x) x * (fac a*fac x) * (binom (b+y) y * (fac b*fac y)) *
      (binom (c+z) z * (fac c*fac z)) by ac_rfl]
  rw [g,Nat.mul_comm _ (ways ..),fac_ways]
  congr 1; omega

theorem ways_join (a b c x y z : Nat) :
    ways a b c * ways x y z ≤ ways (a+x) (b+y) (c+z) := by
  apply Nat.le_of_mul_le_mul_left _ (binom_pos (Nat.le_add_left (x+y+z) (a+b+c)))
  rw [balance]
  apply Nat.mul_le_mul_right
  have g := (Block.mk (a+x) (b+y) (c+z) x y z).freq_le
  simp only [Block.count,Block.n,Block.d,Block.freq] at g
  rw [show a+x+(b+y)+(c+z)=(a+b+c)+(x+y+z) by omega] at g
  exact g

variable {a b c n : Nat} {s P Q U V : Mask}

def marks (a b c : Nat) : Block := ⟨a,b,c,0,0,0⟩
def colorings (a b c : Nat) := (marks a b c).targets

theorem member {r : Pair} : r ∈ colorings a b c ↔
    r ∈ rows (a+b+c) ∧ pop r.1=a ∧ pop r.2=b := (marks a b c).mem_targets

theorem rank_keep (h : Cut P Q s) : pop (extractBits true s P) = pop P := by
  induction h with
  | nil => rfl
  | outside _ ih | left _ ih | right _ ih => simp [ih]

theorem unique (h : Cut P Q s) (g : Cut U V s)
    (e : extractBits true s P = extractBits true s U) : P = U ∧ Q = V := by
  induction h generalizing U V with
  | nil => cases g; exact ⟨rfl,rfl⟩
  | outside _ ih | left _ ih | right _ ih =>
    cases g <;> simp at e ⊢ <;> exact ih (by assumption) e

def label (r : Pair) := (cup r.1 r.2,extractBits true (cup r.1 r.2) r.1)

theorem count_colors (a b c : Nat) : (colorings a b c).length ≤ ways a b c := by
  have h : ((colorings a b c).map label).Nodup := by
    apply nodup_image ((nodup_rows _).filter _)
    intro x hx y hy e
    have g := (mem_rows.mp (member.mp hx).1).2
    have f := (mem_rows.mp (member.mp hy).1).2
    have h₁ := (Prod.mk.inj e).1
    have h₂ := (Prod.mk.inj e).2
    rw [h₁] at g h₂
    exact Prod.ext (unique g f h₂).1 (unique g f h₂).2
  rw [← List.length_map (f := label),ways,binom,binom,← length_cross]
  apply List.Nodup.length_le_of_subset h
  intro r hr
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
  obtain ⟨hm,ha,hb⟩ := member.mp hx
  obtain ⟨hl,hc⟩ := mem_rows.mp hm
  have g : pop (cup x.1 x.2)=a+b := by rw [← hc.ranks,ha,hb]
  exact mem_cross.mpr ⟨mem_layer.mpr ⟨hl,g⟩,
    mem_layer.mpr ⟨(extract_size hc.len.1).2.trans g,(rank_keep hc).trans ha⟩⟩

theorem count_short {m : Nat} (hm : 2*(a+b+c) ≤ n+m) :
    (colorings a b c).length ≤ 2^m*2^n := by
  apply Nat.le_trans (count_colors ..)
  apply Nat.le_trans (ways_le ..)
  apply Nat.le_trans (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _)
  rw [← Nat.pow_mul,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end MSSC.Reserve
