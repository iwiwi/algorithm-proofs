module

public import RangeMode.AgSmallCards

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Thin

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {j d : I → Nat} {u : I → Tint.Family} {hi : ∀ i, j i<(a i).u}

theorem route_time_mem (a : Band.Params) : issueCount a*4≤surveyWork a := by
  apply survey_chunk
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul (by decide) (issue_space _)

theorem Routes.copy (r : Routes e a u) (p : Scalars e a) (s : I → Nat) :
    Writes e (fun i => issueCount (a i)*4) (fun i => routeImage (a i) (u i))
      (fun i => surveyWork (a i)) s := by
  refine (Writes.batch (t:=fun _ => 0) r.table.length ?_).mono ?_
  · exact fun hf hk hu => ((r.table.pull hf).cell hk hu).signed (p.room.pull hf) _
  intro i; rw [steps,Nat.zero_add,Nat.mul_one]; exact route_time_mem _

theorem FamilyPlan.extent (h : FamilyPlan e a j u) (i : I) :
    (h.catalog i).words≤surveyWork (a i) :=
  survey_chunk _ (Nat.le_trans (catalog_extent _ (h.valid i)) (Nat.mul_le_mul_right _ (by decide)))

theorem FamilyPlan.write (h : FamilyPlan e a j u) (r : Routes e a u)
    (ht : Know e (fun i => (a i).zone.types))
    (p : Moduli e a h.mods) (hs : Salts e a h.salts) :
    Writes e (fun i => (h.catalog i).words) (fun i => (h.catalog i).write (u i))
      (fun i => surveyWork (a i)) (fun i => 8*(a i).W) := by
  have hw i : (a i).Z^19≤8*(a i).W := Nat.le_trans (powW _ (by decide))
    (Nat.le_mul_of_pos_left _ (by decide))
  exact (r.copy h.toScalars _).join (p.header.join ((hs.header h.toScalars).join
    (((h.leftTable ht p).space hw).join (((h.rightTable ht p).space hw).join
      (h.smallTable p hs)))))

theorem FamilyPlan.withSalts (h : FamilyPlan e a j u) (r : Routes e a u)
    (ht : Know e (fun i => (a i).zone.types)) (p : Moduli e a h.mods) :
    Writes e (fun i => (h.catalog i).words) (fun i => (h.catalog i).write (u i))
      (fun i => surveyWork (a i)) (fun i => 24*(a i).W) := by
  refine (h.saltGame r p).save (s:=fun i => 8*(a i).W) h.extent
    (fun _ => by omega) ?_
  intro J g f hf hl
  have v := h.pull hf
  exact v.write (r.pull hf) (ht.pull hf) (p.pull hf) (v.saltTable hl)

theorem FamilyPlan.scheduled (h : FamilyPlan e a j u) (r : Routes e a u)
    (ht : Know e (fun i => (a i).zone.types)) :
    Writes e (fun i => (h.catalog i).words) (fun i => (h.catalog i).write (u i))
      (fun i => surveyWork (a i)) (fun i => 40*(a i).W) := by
  refine (h.modGame r).save (s:=fun i => 24*(a i).W) h.extent
    (fun _ => by omega) ?_
  intro J g f hf hl
  have v := h.pull hf
  apply Writes.pin ((v.lastChoice (r.pull hf) hl).mono (fun _ => issue_le _ (by decide)))
  intro K q b hb hx
  have hh := hf.trans hb
  exact (h.pull hh).withSalts (r.pull hh) (ht.pull hh) ((h.pull hh).moduli (hl.pull hb) hx)

theorem StripPlan.catalog (h : StripPlan e a A j hi) (left : Bool) (hd : Know e d) :
    Writes e (fun i => ((a i).strip (j i) (hi i)).cat.words)
      (fun i => ((a i).strip (j i) (hi i)).cat.write
        (((a i).strip (j i) (hi i)).family ((a i).common.P (A i)) left (d i)))
      (fun i => surveyWork (a i)) (fun i => filterSpace (a i)) := by
  have v := h.family left hd
  refine (h.routeImage (s:=fun _ => 0) left hd).usingTable (b:=fun i => 40*(a i).W)
    ?_ ?_ (fun _ => route_time_mem _) v.extent ?_
  · intro i; have := issue_space (a i); dsimp [filterSpace]; omega
  · intro i; have := issue_space (a i); have := Wp (a i); dsimp [filterSpace]; omega
  intro J g f hf hr
  exact (v.pull hf).scheduled ⟨hr⟩ (h.kinds.pull hf)

end RangeMode.AG
