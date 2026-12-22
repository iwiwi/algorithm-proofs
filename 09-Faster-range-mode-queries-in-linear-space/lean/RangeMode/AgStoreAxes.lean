module

public import RangeMode.AgBuildAxes

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Packet Tensor

theorem stored_good (b : Base) (cs : List Bool) : Good (b.storage true cs) := by
  intro l hl
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hl
  split
  · exact b.parity_ok
  exact eye_ok b.raw_pos

theorem stored_small {b : Base} {g : Nat} (hp : b.p=g*b.r) (cs : List Bool) :
    Narrow b.raw (b.storage true cs) := by
  intro l hl
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hl
  split
  · exact ⟨Nat.mul_le_mul_right b.Z (Nat.le_trans (Nat.le_mul_of_pos_left _
      (Base.factor_pos hp)) (Nat.le_of_eq hp.symm)),Nat.le_refl _⟩
  exact ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem stored_level (b : Base) (cs : List Bool) (x : Mem) (s j : Nat) :
    b.write s x cs j =
      if useCode s cs then level (b.storage true cs) x 0 j else 0 := by
  rw [Base.write,Base.extended]
  split
  · rename_i hj
    rw [level_start _ _ hj,run_dense (stored_good b cs) x j hj]
    split <;> rfl
  rename_i hj
  have he : span (b.storage true cs) 0=dst (b.storage true cs) := by simp [span,src]
  simp [level,he,hj]

def maskWork (b : Base) (k : Nat) := (k+1)*steps (b.raw^k) (steps (k+1) k)

theorem maskWork_eq {k : Nat} {cs : List Bool} (b : Base) (hc : cs.length=k) :
    layerWork (b.storage true cs) k=maskWork b k := by
  rw [layerWork,turn,Base.storage_src,show (b.storage true cs).length=k by
    simp [Base.storage,hc],hc]; rfl

variable {I : Type} {e : Env I} {b : Base} {k s j : I → Nat} {u : I → List Nat}
  {v : I → Mem}

def stored (b : Base) (k j : Nat) := b.storage true (maskAt k j)

theorem Mask.axes (h : Mask e b u k s j) :
    Axes e (fun i => stored b (k i) (j i)) b.raw k := by
  have hl i : (stored b (k i) (j i)).length=k i := by
    simp [stored,Base.storage,mask_length (h.lt i)]
  obtain ⟨g,hg⟩ := h.split
  exact ⟨(h.bits.map (fun c => if c && true then b.parity else eye b.raw)).mono
    (fun _ => Nat.zero_le _),fun _ => stored_good _ _,fun _ => stored_small hg _,
    fun i => by dsimp only; rw [stored,Base.storage_src,mask_length (h.lt i)]; exact h.rawWord _,
    fun i => by dsimp only; rw [hl]; exact Nat.lt_trans (Nat.lt_succ_self _) (h.kWord i)⟩

end RangeMode.AG
