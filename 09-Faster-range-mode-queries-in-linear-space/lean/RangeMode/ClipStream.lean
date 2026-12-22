module

public import RangeMode.ClipScan

@[expose] public section

namespace RangeMode.Clip
open Probe Packed Thin Digits Deep Fringe Ladder Meet

theorem telescoping (f : Vec) {n : Nat} (h : ∀ i < n, f i ≤ f (i+1)) :
    total n (fun i => f (i+1)+1-f i) + f 0 = n+f n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have := ih (fun i hi => h i (by omega))
    have := h n (by omega)
    rw [total]; omega

namespace Panel

structure Ready (z : Panel) (a : z.Map) (S : Mask) (m v lut : Mem) : Prop where
  data : Agrees z.size m a.table
  tape : Agrees (z.listWords S) v (z.writeList S)
  count : Agrees (Jump.cells z.t) lut (Jump.table z.t)

variable {z : Panel} {a : z.Map} {S : Mask} {m v lut : Mem}

theorem Ready.index (h : z.Ready a S m v lut) {i : Nat} (hi : i ≤ z.n) :
    z.idOf m v lut i = a.idAt S i 0 := by
  rw [idOf,left_part h.data i (Nat.lt_succ_of_le hi),Int.toNat_natCast,
    Map.start,get_eq h.tape h.count (a.bound _),Map.idAt,Nat.add_zero]

theorem Ready.limit (h : z.Ready a S m v lut) {i : Nat} (hi : i ≤ z.n) :
    z.idOf m v lut i < z.count S := by
  rw [h.index hi]; exact z.group_lt S (a.bound _)

theorem Ready.incr (h : z.Ready a S m v lut) (i : Nat) (hi : i < z.n) :
    z.idOf m v lut i ≤ z.idOf m v lut (i+1) := by
  rw [h.index (Nat.le_of_lt hi),h.index hi,Map.idAt,Map.idAt,Nat.succ_mul]
  exact z.mono S (a.sorted _ _ (by omega))

theorem Ready.one (h : z.Ready a S m v lut) {i : Nat} (hi : i < z.n) :
    z.p.Valid (Sift.row z.p.n (a.filter S) i) (z.row m v lut i).val := by
  let j := z.idOf m v lut i
  let k := z.idOf m v lut (i+1)+1-j
  have he : j+k = z.idOf m v lut (i+1)+1 := Nat.add_sub_of_le (Nat.le_succ_of_le (h.incr _ hi))
  have hu : (Sift.Acc.blank z.p).text z.p = a.before S i j := by
    rw [Sift.Acc.blank_eq,show j = a.idAt S i 0 from h.index (Nat.le_of_lt hi),a.first]
  have hl : j+k ≤ z.count S := he ▸ h.limit hi
  obtain ⟨ho,hh⟩ := loop_ok (right_part h.data) h.tape hi hl (Sift.Acc.blank_ok z.p) hu
  have hx : z.idOf m v lut (i+1) = a.idAt S i z.p.n := by
    rw [h.index hi,Map.idAt,Map.idAt,Nat.succ_mul,Nat.add_zero]
  rw [he,hx,a.last] at hh
  rw [← hh]; exact ho.finish

def stream (s : Panel) (a b c : Mem) : Work Sift.Stream :=
  let f := s.row a b c
  ⟨fun i => (f i).val,64+total s.n (fun i => (f i).time)⟩

theorem Ready.fits (h : z.Ready a S m v lut) :
    Sift.Fits z.p z.n (a.filter S) (z.stream m v lut).val :=
  fun _ hi => h.one hi

theorem Ready.time (h : z.Ready a S m v lut) :
    (z.stream m v lut).time ≤ 64+384*z.n+128*z.count S+
      16*Sift.used z.n (z.stream m v lut).val := by
  have hh := telescoping _ h.incr
  have hh' := h.limit (Nat.le_refl _)
  have hv := total_le (n := z.n) (fun i _ => z.row_time m v lut i)
  rw [total_add,total_add,total_const,total_scale,total_scale,Nat.mul_comm z.n 256] at hv
  unfold stream Sift.used Sift.amount
  dsimp only; omega

end Panel

end RangeMode.Clip
