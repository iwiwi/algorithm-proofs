module

public import RangeMode.AgClipMap

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Meet Thin

variable {I : Type} {e : Env I} {a : I → Band.Params}
  {j b c : I → Nat} {u : I → Tint.Family} {l : I → Items}

theorem Scalars.localJump (h : Scalars e a) (s : I → Nat) :
    Writes e (fun i => Jump.cells (a i).bins.t) (fun i => Jump.table (a i).bins.t)
      (fun i => (a i).Z^4) s := by
  have ht i : Jump.cells (a i).bins.t≤(a i).Z^2 := by
    rw [binT, Jump.cells,Nat.pow_two]
    exact Nat.mul_le_mul_left _ (a i).tiny
  have hn := h.bins.stats.Z.mul h.bins.stats.t
    (h.nat (fun i => Nat.le_trans (ht i) (powerN _ (by decide))))
  refine (Writes.batch (t:=fun i => (a i).bins.t) hn ?_).mono ?_
  · intro J g f k hf hk _
    have hg := h.pull hf
    have hm := hg.bins.stats.t
    have he i := Nat.le_of_lt (Nat.mod_lt (k i) (a (f i)).bins.tp)
    exact Signed.ofNat ((hg.popcount (hk.div hm) (hk.mod hm)
      (fun i => Nat.le_trans (he i) (Nat.le_of_eq (binT _)))).mono he)
  intro i
  exact step_by _ (ht i) (Nat.le_trans (Nat.le_of_eq (binT _))
    (Nat.le_trans (a i).tiny (oneZ _)))

theorem FamilyPlan.clipEntries (h : FamilyPlan e a j u) (v : ItemData e a l)
    (hb : Know e b) (hc : Know e c) :
    Writes e (fun i => (h.kit i).z.family)
      (fun i => pack (h.kit i).z.entry (fun s =>
        (((h.kit i).z.tile (b i) (c i)).map (l i) s).table))
      (fun i => (a i).Z^37) (fun i => 8*(a i).Z) := by
  unfold Clip.Index.family
  refine (Writes.times (t:=fun i => (a i).Z^31) h.binSeeds
    (fun _ => Zpower_pos ..) ?_).mono ?_
  · intro J g f s hf hs hi
    have ht := (h.pull hf).tile (hb.pull hf) (hc.pull hf) hs hi
    refine (ht.table (v.pull hf)).resize ?_
    intro i; exact congrArg (· ^ 18) (a (f i)).binsZ.symm
  exact fun _ => Zpower_le _ (Nat.le_of_eq (binSeeds _)) (Nat.le_refl _)

def clipLine (p : Clip.Index) (l : Items) (b : Nat) :=
  pack p.family fun c => pack p.entry (fun s => ((p.tile b c).map l s).table)

theorem FamilyPlan.clipLine (h : FamilyPlan e a j u) (v : ItemData e a l) (hb : Know e b) :
    Writes e (fun i => (h.kit i).z.line)
      (fun i => AG.clipLine (h.kit i).z (l i) (b i))
      (fun i => (a i).Z^38) (fun i => 8*(a i).Z) := by
  unfold AG.clipLine Clip.Index.line
  refine (Writes.times (t:=fun i => (a i).Z^37) h.binLevels
    (fun _ => Zpower_pos ..) ?_).mono ?_
  · intro J g f c hf hc _
    exact (h.pull hf).clipEntries (v.pull hf) (hb.pull hf) hc
  exact fun _ => Zpower_le _ (Nat.le_trans (bin_levels _) (oneZ _)) (Nat.le_refl _)

theorem FamilyPlan.clipFill (h : FamilyPlan e a j u) (v : ItemData e a l) :
    Writes e (fun i => (h.kit i).z.store)
      (fun i => (h.kit i).z.fill (l i)) (fun i => (a i).Z^39) (fun i => (a i).Z^19) := by
  refine (v.write.raiseZ (by decide)).join (((h.localJump _).raiseZ (by decide)).join ?_)
  unfold Clip.Index.aux
  apply Writes.space (s:=fun i => 8*(a i).Z) _
    (fun i => Nat.le_trans (Nat.le_add_right ..) (Nat.le_trans (factorZ _ (oneZ (a i)))
      ((a i).power (by decide))))
  refine (Writes.times (t:=fun i => (a i).Z^38) h.binLevels
    (fun _ => Zpower_pos ..) ?_).mono ?_
  · intro J g f b hf hb _
    exact (h.pull hf).clipLine (v.pull hf) hb
  exact fun _ => Zpower_le _ (Nat.le_trans (bin_levels _) (oneZ _)) (Nat.le_refl _)

end RangeMode.AG
