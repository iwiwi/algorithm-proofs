module

public import Diameter.Short.Rank
public import Diameter.ExitTables

@[expose] public section

/-!
# Partition into columns with occurrence lists
-/

namespace Diameter.Short

open Meter Columns RowTable Planar.Credit

abbrev Part := Nat × List Nat
abbrev Class := Runs.Group Numeric.Row

def indexLe (i j : Nat) : Meter Bool := ⟨decide (i ≤ j),1⟩

def indices (g : Class) := (Runs.expand g).map Numeric.Row.index

def positions (g : Class) : Meter Part :=
  let r := indices g
  let l := Sort.order indexLe r
  ⟨(g.1.index,l.out),l.work+2*r.length+2⟩

def organize (a : Library) (p : Ports) (n : Nat) :=
  let x := records a p n
  let y := Numeric.names x.out p.size
  (batch y.out positions).add (x.work+y.work+2)

def listRate (n : Nat) := Sort.budget 1 (depth n)+10

def setupFee (m n : Nat) := Columns.bill m n+2+(1+listRate n*n)

variable {a : Library} {p : Ports} {n b : Nat} {g : Class} {gs : List Class}

structure Groups (a : Library) (p : Ports) (n b : Nat) (parts : List Part) : Prop where
  count : parts.length ≤ b
  full : (parts.flatMap Prod.snd).Perm (List.range n)
  ordered : ∀ t ∈ parts, t.2.Pairwise (· ≤ ·)
  equal : ∀ t ∈ parts, ∀ i ∈ t.2, ∀ j, j < p.size → col a p i j = col a p t.1 j

theorem indices_eq (a : Library) (p : Ports) (n : Nat) :
    (records a p n).out.map Numeric.Row.index = List.range n := by
  change ((((List.range n).map (record a p)).map Meter.out).toArray.toList).map _ = _
  simp [List.map_map,Function.comp_def,record]

theorem pos_spec (g : Class) :
    let z := positions g
    z.out.2.Perm (indices g) ∧ z.out.2.Pairwise (· ≤ ·) ∧
    2+z.work ≤ listRate (indices g).length*(indices g).length := by
  obtain ⟨s,h,w⟩ := Sort.order_spec (p:=indexLe) (R:=(· ≤ ·)) (xs:=indices g) (d:=1)
    ⟨fun x _ y _ => Nat.le_total x y,fun _ _ _ _ _ _ => Nat.le_trans,
      fun x _ y _ => by simp [indexLe]⟩
  have pos : 0 < (indices g).length := by simp [indices,Runs.expand]
  refine ⟨s,h,?_⟩
  dsimp only [positions,listRate]
  rw [Nat.add_mul]
  rw [Nat.add_mul] at w
  omega

theorem lists_perm (gs : List Class) :
    ((batch gs positions).out.flatMap Prod.snd).Perm
      ((gs.flatMap Runs.expand).map Numeric.Row.index) := by
  induction gs with
  | nil => exact List.Perm.nil
  | cons g gs ih =>
    rw [List.flatMap_cons,List.map_append]
    exact (pos_spec g).1.append ih

theorem lists_fee (gs : List Class) (n : Nat)
    (fit : (gs.flatMap Runs.expand).length ≤ n) :
    total (fun x => 2+(positions x).work) gs ≤ listRate n*(gs.flatMap Runs.expand).length := by
  induction gs with
  | nil => simp [total]
  | cons g gs ih =>
    rw [List.flatMap_cons,List.length_append] at fit ⊢
    have he : (indices g).length = (Runs.expand g).length := List.length_map _
    have small : (indices g).length ≤ n := by omega
    have le : listRate (indices g).length ≤ listRate n := by
      unfold listRate Sort.budget
      exact Nat.add_le_add_right
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (depth_mono small)) _) _
    rw [total,Nat.mul_add]
    exact Nat.add_le_add (Nat.le_trans (pos_spec g).2.2
      (Nat.mul_le_mul le (Nat.le_of_eq he))) (ih (by omega))

theorem organize_spec (lim : (reps a p n).out.length ≤ b) :
    let z := organize a p n
    Groups a p n b z.out ∧ z.work ≤ setupFee p.size n := by
  let xs := (records a p n).out
  let gs := (Numeric.names xs p.size).out
  obtain ⟨ys,perm,split,_⟩ := Runs.name_spec (Numeric.ordered xs p.size)
  have sub : gs.flatMap Runs.expand = ys := split.all
  have len : (gs.flatMap Runs.expand).length = n := by
    rw [sub,perm.length_eq,records_len]
  have batchFee := lists_fee gs n (Nat.le_of_eq len)
  rw [len] at batchFee
  have fee := (reps_spec a p n).2
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · simp only [organize,add_out,batch_length]
    simpa only [reps,List.length_map] using lim
  · have h := lists_perm gs
    rw [sub] at h
    exact (indices_eq a p n) ▸ h.trans (perm.map Numeric.Row.index)
  · intro t ht
    obtain ⟨g,_,rfl⟩ := (batch_mem positions).mp ht
    exact (pos_spec g).2.1
  · intro t ht i hi j hj
    obtain ⟨g,mem,rfl⟩ := (batch_mem positions).mp ht
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp ((pos_spec g).1.subset hi)
    rcases List.mem_cons.mp m with eq|tail
    · subst x;rfl
    have ym : x ∈ ys := by rw [←sub];exact List.mem_flatMap.mpr ⟨g,mem,List.mem_cons_of_mem _ tail⟩
    obtain ⟨l,r⟩ := split.ties _ mem _ tail
    have agree := r.eq l j hj
    rw [Columns.data (perm.subset ym) j hj,
      Columns.data (perm.subset (split.mem mem)) j hj] at agree
    exact agree
  refine Nat.add_le_add (Nat.add_le_add_right ?_ 2) (Nat.add_le_add_left batchFee 1)
  dsimp only [reps] at fee
  omega

end Diameter.Short
