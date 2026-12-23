module

public import Diameter.Fusion

@[expose] public section

/-!
# One simultaneous pass

The input may be only the fixed part of a larger version. The other
rows will be supplied by descendants in the version recursion.
-/

namespace Diameter.Cluster
open Planar.QCircuit

variable {D F : Type}

inductive Batch (P : Ports D) : List (Row D F) → List (Row D F) → Prop where
  | nil : Batch P [] []
  | pair {x y z a b} : Fuse P x y z → Batch P a b → Batch P (x::y::a) (z::b)

def propose (x : Row D F) : Option D :=
  if x.rim.length ≤ 2 then x.rim.head? else none

def proposals (xs : List (Row D F)) := xs.filterMap propose

def Maximal (P : Ports D) (xs : List (Row D F)) :=
  ∀ d ∈ proposals xs, P.rev d ∉ darts xs

structure Pass (P : Ports D) (xs ys : List (Row D F)) : Prop where
  parts : ∃ used made rest, xs.Perm (used++rest) ∧ ys = made++rest ∧
    Batch P used made ∧ Maximal P rest

variable {P : Ports D} {xs ys zs ts rest : List (Row D F)}
    {x y z : Row D F} {v : D → Int} {w : D → Meter Int} {d o : D}
    {h fee k : Nat} {f : F}

theorem Batch.len (a : Batch P xs ys) : xs.length = 2 * ys.length := by
  induction a with
  | nil => rfl
  | pair _ _ ih => simp only [List.length_cons]; omega

theorem Batch.short (a : Batch P xs ys) (b : Short h xs) : Short (h+3) ys := by
  induction a with
  | nil => intro x m; contradiction
  | pair fuse _ ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl|tail
    · exact fuse.short (b _ (.head _)) (b _ (.tail _ (.head _)))
    exact ih (fun x m => b _ (.tail _ (.tail _ m))) _ tail

theorem Batch.valid (a : Batch P xs ys) (proper : Proper P k)
    (b : Valid P o (xs++ts)) : Valid P o (ys++ts) := by
  induction a generalizing ts with
  | nil => exact b
  | @pair x y z l r fuse _ ih =>
    have first : Valid P o (z::(l++ts)) := fuse.valid proper b
    have second := ih (ts:=z::ts) (first.perm List.perm_middle.symm)
    exact second.perm List.perm_middle

theorem Hits.perm (a : Hits w v f xs) (p : xs.Perm ys) : Hits w v f ys :=
  ⟨(mass_perm p v).symm.trans a.1,fun t ht => a.2 t (p.mem_iff.mpr ht)⟩

theorem Batch.hits (a : Batch P xs ys) (read : reads w v fee) (sk : Balanced P v)
    (b : Hits w v f (xs++ts)) : Hits w v f (ys++ts) := by
  induction a generalizing ts with
  | nil => exact b
  | @pair x y z l r fuse _ ih =>
    have first : Hits w v f (z::(l++ts)) := fuse.hits read sk b
    have second := ih (ts:=z::ts) (first.perm List.perm_middle.symm)
    exact second.perm List.perm_middle

theorem Pass.state (a : Pass P xs ys) (proper : Proper P k)
    (read : reads w v fee) (sk : Balanced P v)
    (b : State P o h w v f (xs++ts)) : State P o (h+3) w v f (ys++ts) := by
  obtain ⟨used,made,rest,p,rfl,comb,_⟩ := a.parts
  have b' := b.perm (p.append_right ts)
  rw [List.append_assoc] at b' ⊢
  refine ⟨comb.valid proper b'.shape,?_,comb.hits read sk b'.hit⟩
  intro x m
  rcases List.mem_append.mp m with one|two
  · exact comb.short (fun z hz => b'.short _ (List.mem_append_left _ hz)) _ one
  have := b'.short x (List.mem_append_right _ two)
  omega

theorem proposal_mem (e : propose x = some d) : d ∈ x.rim ∧ x.rim.length ≤ 2 := by
  unfold propose at e
  split at e
  · rename_i h
    exact ⟨List.mem_of_mem_head? e,h⟩
  contradiction

theorem proposed : proposals xs ⊆ darts xs := by
  intro d hd
  obtain ⟨t,m,e⟩ := List.mem_filterMap.mp hd
  exact mem_darts.mpr ⟨_,m,(proposal_mem e).1⟩

theorem proposals_unique (u : (darts xs).Nodup) : (proposals xs).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨_,un,gap⟩ := unique_tail u
    rw [proposals,List.filterMap_cons]
    cases e : propose x with
    | none => exact ih un
    | some d =>
      exact List.nodup_cons.mpr ⟨fun m => gap _ (proposal_mem e).1 (proposed m),ih un⟩

theorem lower (pos : ∀ x ∈ xs, x.rim ≠ []) : xs.length ≤ (darts xs).length ∧
    3*xs.length ≤ (darts xs).length + 2*(proposals xs).length := by
  induction xs with
  | nil => simp [darts]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := ih (fun y m => pos _ (.tail _ m))
    have e := pos x (.head _)
    have n := List.length_pos_iff.mpr e
    rw [List.length_cons,darts_cons,List.length_append,proposals,List.filterMap_cons]
    change 3*xs.length ≤ (darts xs).length + 2*(xs.filterMap propose).length at b
    rw [propose]
    by_cases small : x.rim.length ≤ 2
    · rw [ite_eq_left small]
      cases hh : x.rim with
      | nil => contradiction
      | cons d ds => simp only [List.head?_cons,List.length_cons] at *; omega
    rw [ite_eq_right small]
    simp only
    omega

theorem Pass.nonexpanding (a : Pass P xs ys) : ys.length ≤ xs.length := by
  obtain ⟨used,made,rest,p,rfl,comb,_⟩ := a.parts
  have := comb.len
  rw [p.length_eq,List.length_append,List.length_append]
  omega

theorem Pass.shrink (a : Pass P xs ys) (proper : Proper P k)
    (b : Valid P o (xs++ts)) :
    16*ys.length ≤ 15*xs.length+8*ts.length+2 := by
  obtain ⟨used,made,rest,p,rfl,comb,maximal⟩ := a.parts
  have b' := b.perm (p.append_right ts)
  have len := comb.len
  have nr (x) (m : x ∈ rest) : x.rim ≠ [] :=
    b'.isolate.nonempty (List.mem_append_left _ (List.mem_append_right _ m))
  have nu (x) (m : x ∈ used) : x.rim ≠ [] :=
    b'.isolate.nonempty (List.mem_append_left _ (List.mem_append_left _ m))
  have uniq := b'.unique
  rw [darts_append,darts_append,List.nodup_append] at uniq
  have distinct := proposals_unique (List.nodup_append.mp uniq.1).2.1
  have unmapped := map_nodup distinct (f:=P.rev) (fun x y eq => by
    rw [←proper.reverse x,←proper.reverse y,eq])
  have sub : (proposals rest).map P.rev ⊆ darts used ++ darts ts ++ [o] := by
    intro e m
    obtain ⟨d,hm,rfl⟩ := List.mem_map.mp m
    have member := proposed hm
    have hit := b'.mate d (by simp only [darts_append,List.mem_append]; exact .inl (.inr member))
    have no := maximal d hm
    simp only [darts_append,List.mem_append] at hit
    simp only [List.mem_append,List.mem_singleton]
    exact hit.imp_left (fun a => a.imp_left (fun p => p.resolve_right no))
  have bound := unmapped.length_le_of_subset sub
  simp only [List.length_map,List.length_append,List.length_singleton] at bound
  have first := darts_bound (xs:=used)
    (fun x m => b'.bound _ (List.mem_append_left _ (List.mem_append_left _ m)))
  have last := darts_bound (xs:=ts) (fun x m => b'.bound _ (List.mem_append_right _ m))
  have sparse := b'.sparse
  simp only [darts_append,List.length_append] at sparse
  have := (lower nu).1
  have := (lower nr).2
  rw [p.length_eq,List.length_append,List.length_append]
  omega

end Diameter.Cluster
