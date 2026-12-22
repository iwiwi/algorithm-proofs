module
public import Reach.PromoStorage

@[expose] public section

/-! RAM cost for the full supplement including the reversed graph and all sparse block concatenations. -/
namespace Reach.Promote
open Alg Gap Contours Sweeps
variable {i j k n m x y p a b d : Nat} {L B : List Nat} {E F : Wave.Arcs}
  {pos : Nat → Nat} {G : Rel Nat} {T : PredV Nat} {c : Frame Nat}
  {u : Bool} {P Q : Nat → Bool}
open Word
variable {I J K X Y : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {E F : I → Wave.Arcs} {B L : I → List Nat} {G : I → Rel Nat} {T : I → PredV Nat}
  {P Q : I → Nat → Bool} {pos : I → Nat → Nat} {c : I → Frame Nat}
  {i j x y p n m a b d : I → Nat} {u : I → Bool}

theorem size_le (E B n) : size B n ≤ fee E B n := by
  unfold size fee sweep
  rw [Nat.succ_mul,Nat.mul_succ]
  omega

theorem fee_mono {x y : Nat} (l : x ≤ y) (E B) : fee E B x ≤ fee E B y :=
  Nat.mul_le_mul_left _ (by unfold sweep; omega)

theorem half_run (q : Quick Γ E) (v : Quick Γ B) (h : Nav Γ c) :
    Hub.Built Γ (fun i => half (E i) (B i) (c i)) (fun i => fee (E i) (B i) (total (c i))) := by
  have z (b) : Hub.Built Γ
      (fun i => send (E i) (B i) ((c i).port b) ((c i).len b))
      (fun i => fee (E i) (B i) (total (c i))) := by
    have l i := fee_mono (each_part (c i) b) (E i) (B i)
    exact ⟨(make_send q v (h.visit b) (h.size b)).relax l,
      ((held_send E (h.visit b) v.bound (h.size b)).count.boost
        (fun _ => Nat.le_trans (size_le ..) (l _)))⟩
  exact (z false).plus (z true)

theorem reverse_run (q : Quick Γ E) (v : Quick Γ B) (h : Nav Γ c) :
    Hub.Built Γ (fun i => half (invert (E i)) (B i) (c i))
      (fun i => fee (E i) (B i) (total (c i))) := by
  refine ⟨?_,(held_half (fun i => invert (E i)) v.bound h).count.boost (fun _ => size_le ..)⟩
  apply ((make_invert q).relax (b:=fun i => fee (E i) (B i) (total (c i)))
    (fun _ => Nat.le_trans (by unfold sweep; omega) (sweep_le ..))).join
  intro J Δ π p w
  exact (half_run w (p.get v) (h.get p)).work.relax (by intro; simp [fee,sweep,invert])

theorem run (q : Quick Γ E) (v : Quick Γ B) (h : Nav Γ c) :
    Makes Γ (fun i => supplement (E i) (B i) (c i))
      (fun i => fee (E i) (B i) (total (c i))) := by
  have z : Hub.Built Γ (fun i => pathWire (E i) (B i))
      (fun i => fee (E i) (B i) (total (c i))) :=
    ⟨make_pathWire q v _,(held_path E v.bound (fun i => total (c i))).count.boost
      (fun _ => size_le ..)⟩
  apply (z.plus ((half_run q v h).plus (reverse_run q v h).rev)).work.join
  intro J Δ π p w
  exact ((p.get v).isEmpty.ifTrue (quick_blank _) w).cost _

end Reach.Promote
