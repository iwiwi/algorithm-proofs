module

public import RangeMode.AgTapeCost

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Thin Ladder

variable {I : Type} {e : Env I} {a : I → Band.Params} {u : I → Tint.Family}
    {j : I → Nat} {S : I → Deep.Mask} {X s : I → Tape}

theorem FamilyPlan.tapePad (h : FamilyPlan e a j u) (v : BinInput e a S X) :
    Eval e (fun i => AG.tapePad (h.kit i) ((a i).bins.bins (S i) (X i))) (fun i => (a i).Z^5) := by
  have ht := v.items (h.bins.groups.sub h.room.one)
    (fun i => Nat.sub_lt (a i).bins.gp (by decide))
  apply ht.level.letVal
  intro g hf he
  have z := (h.pull hf).tile (Know.zero _) he (Know.zero _)
    (fun i => (a i).bins.sp)
  exact (format_blank z.room z.after.span z.after.low.addr z.after.sizeWord).eval _

theorem FamilyPlan.tapeWrite (h : FamilyPlan e a j u) (v : BinInput e a S X)
    (hs : Salts e a s) :
    Writes e (fun i => Tint.used (h.kit i) ((a i).bins.bins (S i) (X i)) (s i))
      (fun i => Tint.tape (h.kit i) ((a i).bins.bins (S i) (X i)) (s i))
      (fun i => (a i).B*(a i).Z^16) (fun i => 4*(a i).Z) := by
  have hx : Pieces e (fun i => (a i).bins.groups)
      (fun i => Tint.line (h.kit i) ((a i).bins.bins (S i) (X i)) (s i))
      (fun i k => (h.kit i).z.compact ((a i).bins.bins (S i) (X i) k) (s i k))
      (fun i _ => (a i).Z^15) (fun i => 4*(a i).Z) :=
    fun _ _ _ _ hf hk hi => (h.pull hf).compact ((v.pull hf).items hk hi)
      ((hs.pull hf).salt.atKey hk) (fun _ => hs.valid _ _)
  apply (hx.assemble h.bins.groups).mono
  intro i; rw [total_const,Nat.add_comm,←Nat.mul_succ]
  exact scale_by _ (a i).bins.count_le (Nat.le_refl _)

theorem FamilyPlan.smallCard (h : FamilyPlan e a j u) (v : BinInput e a S X)
    (hs : Salts e a s) :
    Writes e (fun i => (h.kit i).smallCap)
      (fun i => Tint.tape (h.kit i) ((a i).bins.bins (S i) (X i)) (s i))
      (fun i => (a i).B*(a i).Z^16) (fun i => 8*(a i).W) := by
  have ht i := h.usedSpace i ((a i).bins.bins (S i) (X i)) (s i)
  refine (h.tapeWrite v hs).fixedTail h.room h.smallCap ((h.tapePad v).mono ?_)
    (fun _ => tape_tail _ _ _) ?_ ?_ ?_ ?_
  · exact fun i => Nat.le_trans ((a i).power (by decide)) (Nat.le_mul_of_pos_left _ (a i).bp)
  · intro i; have := ht i; have := ZW (a i); omega
  · intro i; have := ht i; have := Wp (a i); omega
  · exact fun i => Nat.le_trans (h.usedLimit i _ _) (localMono _ (by decide))
  exact fun i => Nat.le_trans (h.capLimit i) (localMono _ (by decide))

end RangeMode.AG
