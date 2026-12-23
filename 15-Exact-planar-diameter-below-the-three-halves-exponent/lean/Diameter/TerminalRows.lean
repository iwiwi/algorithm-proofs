module

public import Diameter.TinyHandles

@[expose] public section

/-!
# Writing the terminal distance matrix

Settlement order is not vertex order. Each result is scattered by
its numbered destination before being used for the row comparisons.
-/

namespace Diameter.Tiny

open Planar.QCircuit Meter Search SeedArray

variable {V : Type} {G : Graph V} {z t R n k b i : Nat} {xs : List (Data V)}
  {a : World G xs} {q : Diameter.Quotient a.division n}
  {goals : Nat → V} {δ : V → V → Int} {vs : List Request} {ys : List (List Bid)}

def save (n : Nat) (xs : List Bid) :=
  let t := Multiple.writeLabels xs
  (tabulate n fun i =>
    let d := t.out.key i
    (⟨d.out-1,d.work+1⟩ : Meter Int)).add (t.work+2)

theorem stored {bs : List Bid} {p : Bid} (nd : (bs.map Bid.dst).Nodup) (m : p ∈ bs) :
    ((Multiple.writeLabels bs).out.key p.dst).out = p.cost := by
  induction bs with
  | nil => contradiction
  | cons x bs ih =>
    rw [Multiple.writeLabels,Meter.next_out,Trie.key_put]
    obtain ⟨no,ds⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp m with rfl|e
    · rw [ite_eq_left rfl]
    rw [ite_eq_right (by intro h;exact no (List.mem_map.mpr ⟨p,e,h⟩)),ih ds e]

def saveCost (n k : Nat) := 1+(n+1)*(k+2)+2+(1+(k+1+1+3)*n)

theorem save_spec {bs : List Bid} (cap : n < 2^k)
    (pm : (bs.map Bid.dst).Perm (List.range (n+1))) :
    (save n bs).work ≤ saveCost n k ∧ ∀ p ∈ bs, p.dst < n →
    (read (save n bs).out p.dst).out = p.cost-1 := by
  have nd := pm.nodup_iff.mpr List.nodup_range
  have c := Multiple.labels_cost (bs:=bs) cap (fun x m =>
    Nat.le_of_lt_succ (List.mem_range.mp (pm.subset (List.mem_map.mpr ⟨_,m,rfl⟩))))
  have len := pm.length_eq
  rw [List.length_map,List.length_range] at len
  rw [len] at c
  constructor
  · apply Nat.add_le_add (Nat.add_le_add_right c _)
    apply tabulate_work
    intro i hi
    exact Nat.add_le_add_right (Trie.key_cost _ (Nat.lt_trans hi cap)) _
  intro p m hi
  simp only [save,add_out,tabulate_read hi,stored nd m]

theorem received (ok : Correct q δ goals vs ys) :
    ys.length = vs.length ∧ ∀ j (hj : j < vs.length) (hy : j < ys.length),
      (ys[j].map Bid.dst).Perm (List.range (n+1)) ∧
       ∀ x, terminal xs x → ∃ p ∈ ys[j], p.dst = q.label x ∧ p.cost-1 = δ (goals vs[j].id) x := by
  induction ok with
  | nil => simp
  | cons l m _ ih =>
    refine ⟨by simp only [List.length_cons,ih.1],?_⟩
    rintro (_ | j) hj hy
    · exact ⟨l,m⟩
    exact ih.2 j (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hy)

def matrix (label : V → Nat) (n : Nat) (ys : List (List Bid)) : Meter (V → Nat → Int) :=
  let a := array ys (save n)
  ⟨fun x j => (read (read a.out j).out (label x)).out,a.work+2⟩

def matrixCost (n k b : Nat) := 1+(saveCost n k+3)*b+2

theorem matrix_spec (ok : Correct q δ goals ((List.range b).map (request q.label goals)) ys)
    (cap : n < 2^k) :
    let r := matrix q.label n ys
    (∀ x, terminal xs x → ∀ i, i < b → r.out x i = δ (goals i) x) ∧
      r.work ≤ matrixCost n k b := by
  obtain ⟨len,g⟩ := received ok
  rw [List.length_map,List.length_range] at len
  constructor
  · intro x m i hi
    have l : i < ys.length := by omega
    obtain ⟨pm,t⟩ := g i (by simpa) l
    obtain ⟨p,d,e,w⟩ := t x m
    have u := (save_spec cap pm).2 p d (by rw [e]; exact q.range _ m)
    simp only [matrix,Names.lookup l,←e,u]
    simpa [request] using w
  refine Nat.add_le_add_right ?_ _
  have c : ∀ l ∈ ys, (save n l).work ≤ saveCost n k := by
    intro l m
    obtain ⟨j,h,rfl⟩ := List.mem_iff_getElem.mp m
    exact (save_spec cap (g j (by simpa [len] using h) h).1).1
  simpa only [len] using array_work c

end Diameter.Tiny
