module

public import Diameter.Price.PlainMerge

@[expose] public section

/-!
# Disjoint intervals on a repeated facial walk
-/

namespace Diameter.Price

open Planar.QCircuit Planar.Credit Meter

variable {X : Type} {n k : Nat} {I : Index X n} {H : Graph X} {x y : X} {c : Int}

variable {xs ys : List X} {i j u t : Nat} {a : Zone X} {s : Table} {v w : X}

def count (t u : Nat) := t/u + 1

def bin (xs : List X) (u i : Nat) := (xs.drop (i*u)).take u

theorem bin_size (xs : List X) (u i : Nat) : (bin xs u i).length ≤ u := by
  simp [bin];omega

theorem bin_sub (xs : List X) (u i : Nat) : bin xs u i ⊆ xs :=
  List.Subset.trans (List.take_subset ..) (List.drop_subset ..)

theorem in_bins (pos : 0 < u) (small : xs.length ≤ t) (x : X) :
    x ∈ xs ↔ ∃ i ∈ List.range (count t u), x ∈ bin xs u i := by
  constructor
  · intro m
    obtain ⟨j,h,rfl⟩ := List.mem_iff_getElem.mp m
    have l := Nat.div_mul_le_self j u
    have z := Nat.lt_div_mul_add (a:=j) pos
    refine ⟨j/u,List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.le_trans (Nat.le_of_lt h) small))),List.mem_iff_getElem.mpr
      ⟨j-j/u*u,by simp only [bin,List.length_take,List.length_drop];omega,?_⟩⟩
    simp only [bin,List.getElem_take,List.getElem_drop]
    congr 1;omega
  rintro ⟨i,_,h⟩
  exact bin_sub xs u i h

def score (I : Index X n) (a : Zone X) (s : Table) (x v : X) :=
  Zone.dist I a x v + price I s v

def Switch (I : Index X n) (a : Zone X) (s : Table) (v w : X) (xs : List X) :=
  ∃ z ts, xs = z::ts ∧ score I a s z v ≤ score I a s z w ∧
    ∃ x ∈ xs, score I a s x w < score I a s x v

theorem switch_at {g : Nat → X}
    (e : ∀ i, ∀ h : i < xs.length, xs[i] = g i)
    (c : Switch I a s v w (bin xs u i)) :
    ∃ j, i*u ≤ j ∧ j < (i+1)*u ∧ j < xs.length ∧
    (Zone.dist I a (g (i*u)) v - Zone.dist I a (g (i*u)) w ≤ price I s w - price I s v) ∧
    price I s w - price I s v < Zone.dist I a (g j) v - Zone.dist I a (g j) w := by
  obtain ⟨z,ts,h,l,x,m,r⟩ := c
  have id (k : Nat) (p : k < (bin xs u i).length) : (bin xs u i)[k] = g (i*u+k) := by
    simp only [bin,List.getElem_take,List.getElem_drop,e]
  have z0 : g (i*u) = z := by
    have h0 := id 0 (by simp [h])
    simpa [h] using h0.symm
  obtain ⟨k,p,q⟩ := List.mem_iff_getElem.mp m
  have xk := (id k p).symm.trans q
  simp only [bin,List.length_take,List.length_drop] at p
  refine ⟨i*u+k,by omega,by rw [Nat.succ_mul];omega,by omega,?_⟩
  rw [z0,xk]
  unfold score at *
  omega

theorem switch_once (face : Zone.OnFace I a xs) (hv : v ∈ a.ports) (hw : w ∈ a.ports)
    (p : Switch I a s v w (bin xs u i)) (q : Switch I a s v w (bin xs u j)) : i = j := by
  obtain ⟨g,e,r⟩ := face
  obtain ⟨b,l,d,bl,ab,bb⟩ := switch_at e p
  obtain ⟨c,h,f,cl,ac,bc⟩ := switch_at e q
  have t := r _ hv _ hw
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · exact False.elim (t _ _ _ _ l (Nat.le_trans (Nat.le_of_lt d)
      (Nat.mul_le_mul_right _ lt)) h cl _ (.inl ⟨ab,bb,ac,bc⟩))
  · exact eq
  exact False.elim (t _ _ _ _ h (Nat.le_trans (Nat.le_of_lt f)
    (Nat.mul_le_mul_right _ gt)) l bl _ (.inl ⟨ac,bc,ab,bb⟩))

/-- One exceptional charge per ordered pair, even for ties and repeated positions. -/
theorem sum_bins {p d m : Nat} {F : Nat → Nat} (face : Zone.OnFace I a xs)
    (sub : ys ⊆ a.ports) (small : ys.length ≤ u)
    (per : ∀ i < m, ∀ r, (∀ v ∈ ys, ∀ w ∈ ys, Switch I a s v w (bin xs u i) → d ≤ r) →
      F i ≤ p+r) :
    total F (List.range m) ≤ p*m+d*u*u := by
  classical
  let pay (i : Nat) (v w : X) := if Switch I a s v w (bin xs u i) then d else 0
  let cost (i : Nat) := total (fun v => total (pay i v) ys) ys
  have one (i : Nat) (e : i ∈ List.range m) : F i ≤ p+cost i := by
    refine per _ (List.mem_range.mp e) _ ?_
    intro v hv w hw h
    have c : pay i v w = d := ite_eq_left h
    exact Nat.le_trans (Nat.le_of_eq c.symm) (Nat.le_trans (dominates _ hw)
      (dominates (fun v => total (pay i v) ys) hv))
  have each (v) (hv : v ∈ ys) : total (fun i => total (pay i v) ys) (List.range m) ≤ d*u := by
    rw [total_swap (List.range m) ys (fun i => pay i v)]
    refine Nat.le_trans (total_bound _ ?_) (Nat.mul_le_mul_left _ small)
    intro w hw
    exact total_pick _ List.nodup_range (fun _ => d)
      (P:=fun i => Switch I a s v w (bin xs u i))
      (fun _ _ h j => switch_once face (sub hv) (sub hw) h j)
      (fun _ _ => Nat.le_refl _)
  have all : total cost (List.range m) ≤ d*u*u := by
    unfold cost
    rw [total_swap (List.range m) ys (fun i v => total (pay i v) ys)]
    exact Nat.le_trans (total_bound _ each) (Nat.mul_le_mul_left _ small)
  apply Nat.le_trans (total_le _ _ _ one)
  rw [total_add _ (fun _ => p) cost,total_const,List.length_range]
  exact Nat.add_le_add_left all _

end Diameter.Price
