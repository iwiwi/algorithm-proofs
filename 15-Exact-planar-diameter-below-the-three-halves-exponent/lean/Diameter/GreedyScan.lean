module

public import Diameter.Greedy

@[expose] public section

namespace Diameter.Cluster

variable {D F : Type} {P : Ports D} {xs ys zs rem : List (Row D F)}
  {x y : Row D F} {k : Nat} {d : D} {ds : List D} {t s : Owners D F}

theorem Pairs.skip (ok : Pairs P ds xs zs t)
    (no : d ∈ darts xs → P.rev d ∉ darts xs) : Pairs P (d::ds) xs zs t := by
  obtain ⟨used,rest,e,b,h,endp⟩ := ok.parts
  have sub : darts rest ⊆ darts xs := by
    intro i hi
    apply (e.flatMap_right Row.rim).mem_iff.mpr
    rw [List.flatMap_append]
    exact List.mem_append_right _ hi
  refine ⟨used,rest,e,b,h,?_⟩
  intro i m one two
  rcases List.mem_cons.mp m with rfl|m'
  · exact no (sub one) (sub two)
  exact endp i m' one two

theorem Pairs.take (ok : Pairs P ds ys zs t) (e : xs.Perm (x::y::ys))
    {z} (fuse : Fuse P x y z) (uniq : (darts xs).Nodup) (dx : d ∈ x.rim) :
    Pairs P (d::ds) xs (z::zs) t := by
  obtain ⟨used,rest,p,b,h,endp⟩ := ok.parts
  have eq := e.trans (.cons _ (.cons _ p))
  have ineq : (darts (x::y::(used++rest))).Nodup :=
    (eq.flatMap_right _).nodup_iff.mp uniq
  have away := (unique_tail ineq).2.2 _ dx
  refine ⟨x::y::used,rest,eq,.pair fuse b,h,?_⟩
  intro i m one
  rcases List.mem_cons.mp m with rfl|m'
  · exact (away (by rw [darts_cons,darts_append]
                    exact List.mem_append_right _ (List.mem_append_right _ one))).elim
  exact endp i m' one

variable [DecidableEq D]

theorem scan_ok (p : Proper P k) (good : Allowed P xs) (active : Stored P t xs)
    (start : Sources xs ds) :
    Pairs P ds xs (scan P ds t).out.1 (scan P ds t).out.2 ∧
      (scan P ds t).work ≤ 1+ds.length*(7*k+22) := by
  induction ds generalizing xs t with
  | nil =>
    exact ⟨⟨[],xs,.refl _,.nil,active,by simp⟩,by simp [scan]⟩
  | cons d ds ih =>
    have lookup (i : D) : (Owners.see P t i).work ≤ k+1 := t.key_cost (p.size i)
    have cost₁ := lookup d
    have cost₂ := lookup (P.rev d)
    have skip (h : d ∈ darts xs → P.rev d ∉ darts xs) :
        Pairs P (d::ds) xs (scan P ds t).out.1 (scan P ds t).out.2 ∧
        (Owners.see P t d).work + (Owners.see P t (P.rev d)).work + 1 +
        (scan P ds t).work ≤ 1+(d::ds).length*(7*k+22) := by
      obtain ⟨r,c⟩ := ih good active (fun z m e he u => start _ m _ he (.tail _ u))
      rw [List.length_cons,Nat.succ_mul ds.length]
      exact ⟨r.skip h,by omega⟩
    simp only [scan,Meter.add_work,Meter.add_out]
    cases one : (Owners.see P t d).out with
    | none => exact skip (fun h => (active.off one h).elim)
    | some x =>
      cases two : (Owners.see P t (P.rev d)).out with
      | none => exact skip (fun _ => active.off two)
      | some y =>
        obtain ⟨⟨ys,e⟩,join⟩ := find_distinct good active
          (fun z m dx => start z m _ dx (.head _)) one two
        have uq : (darts (x::y::ys)).Nodup := (e.flatMap_right _).nodup_iff.mp good.2.1
        have first := (active.perm e).remove p uq
        have second := first.remove p (unique_tail uq).2.1
        have sub : Sources ys ds := fun _ m _ md h =>
          start _ (e.mem_iff.mpr (.tail _ (.tail _ m))) _ md (.tail _ h)
        obtain ⟨pass,cost⟩ := ih (good.tail e) second sub
        have a := label_cost p none x.rim t
        have b := label_cost p none y.rim (label P none x.rim t).out
        have c := Nat.mul_le_mul_right (k+2) join.small
        have g := Nat.mul_le_mul_right (k+2) (good.1 y ((active _ _).mp two).1)
        simp only [List.length_cons,Nat.succ_mul ds.length]
        exact ⟨pass.take e join good.2.1 ((active _ _).mp one).2,by omega⟩

end Diameter.Cluster
