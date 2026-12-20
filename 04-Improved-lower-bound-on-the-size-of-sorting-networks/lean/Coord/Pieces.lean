module

public import Coord.Sum

/-! # Cutting sharing paths with a fixed capacity -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

/-!
The vertices are already contracted at a common birth. The endpoints
of the unprocessed edges are the remaining incidences. A component of
size at most half the capacity puts four units per vertex in reserve.
A larger component puts one whole capacity in reserve per incidence.
On a cut at least one of the large components loses an incidence.
Merging cannot increase the number of incidences at a large component.
-/

abbrev Edges (n : Nat) := List (Fin n × Fin n)
abbrev Paint (n : Nat) := Fin n → Fin n

namespace Pieces

variable {n : Nat} {e : Edges n} {f : Paint n} {a b u v : Fin n}

def cap : Nat := 100000000000

def ends : Edges n → List (Fin n)
  | [] => []
  | (u,v)::e => u::v::ends e

def cuts (f : Paint n) : Edges n → Nat
  | [] => 0
  | (u,v)::e => (if f u = f v then 0 else 1) + cuts f e

def mass (f : Paint n) (i : Fin n) := ((List.finRange n).map f).count i
def deg (e : Edges n) (f : Paint n) (i : Fin n) := ((ends e).map f).count i

def bounty (a b : Nat) := if 2*a ≤ cap then 4*a else cap*b
def price (e : Edges n) (f : Paint n) (i : Fin n) := bounty (mass f i) (deg e f i)
def budget (e : Edges n) (f : Paint n) := ntotal (price e f) (List.finRange n)

def Safe (e : Edges n) (f : Paint n) := ∀ i, mass f i ≤ cap ∧ deg e f i ≤ 2

def join (f : Paint n) (a b : Fin n) : Paint n := fun i => if f i=b then a else f i

theorem counts (hne : a ≠ b) (f : Paint n) (l : List (Fin n)) :
    (l.map (join f a b)).count a = (l.map f).count a + (l.map f).count b ∧
    (l.map (join f a b)).count b = 0 ∧
    ∀ i, i ≠ a → i ≠ b → (l.map (join f a b)).count i = (l.map f).count i := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨h1,h2,h3⟩ := ih
    simp only [List.map_cons,List.count_cons,beq_iff_eq,h1,h2]
    by_cases he : f x=b
    · simp only [join,he,Ne.symm hne,hne,↓reduceIte]
      refine ⟨by first | trivial | omega,by first | trivial | omega,?_⟩
      intro i hi hj
      rw [h3 i hi hj]; simp [Ne.symm hi,Ne.symm hj]
    · simp only [join,he,↓reduceIte]
      refine ⟨by first | trivial | omega,by first | trivial | omega,?_⟩
      intro i hi hj; rw [h3 i hi hj]

theorem shrink (hu : f u = a) (hv : f v = b) (hne : a ≠ b) (e : Edges n) :
    deg ((u,v)::e) f a = deg e f a + 1 ∧ deg ((u,v)::e) f b = deg e f b + 1 ∧
    ∀ i, i ≠ a → i ≠ b → deg ((u,v)::e) f i = deg e f i := by
  simp only [deg,ends,List.map_cons,List.count_cons,beq_iff_eq,hu,hv,hne,Ne.symm hne,↓reduceIte]
  refine ⟨by first | trivial | omega,by first | trivial | omega,?_⟩
  intro i hi hj; simp [Ne.symm hi,Ne.symm hj]

theorem remove (hs : Safe ((u,v)::e) f) :
    Safe e f ∧ budget e f ≤ budget ((u,v)::e) f := by
  have he (i : Fin n) : deg e f i ≤ deg ((u,v)::e) f i := by
    simp only [deg,ends,List.map_cons,List.count_cons]; omega
  refine ⟨fun i => ⟨(hs i).1,Nat.le_trans (he i) (hs i).2⟩,?_⟩
  apply ntotal_mono; intro i _
  unfold price bounty; have := he i
  split; exact Nat.le_refl _; exact Nat.mul_le_mul_left _ this

theorem merge_numeric (a b r s : Nat) (hr : r+1 ≤ 2) (hs : s+1 ≤ 2) (hab : a+b ≤ cap) :
    bounty (a+b) (r+s) + bounty 0 0 ≤ bounty a (r+1) + bounty b (s+1) := by
  unfold bounty cap at *
  repeat' split
  all_goals omega

theorem cut_numeric (a b r s : Nat) (hab : cap < a+b) :
    bounty a r + bounty b s + cap ≤ bounty a (r+1) + bounty b (s+1) := by
  unfold bounty cap at *
  repeat' split
  all_goals omega

theorem merge (hu : f u = a) (hv : f v = b) (hne : a ≠ b) (hs : Safe ((u,v)::e) f)
    (hab : mass f a + mass f b ≤ cap) :
    Safe e (join f a b) ∧ budget e (join f a b) ≤ budget ((u,v)::e) f := by
  have hm : mass (join f a b) a = mass f a + mass f b ∧ mass (join f a b) b = 0 ∧
      ∀ i, i ≠ a → i ≠ b → mass (join f a b) i = mass f i := counts hne f _
  have hd : deg e (join f a b) a = deg e f a + deg e f b ∧ deg e (join f a b) b = 0 ∧
      ∀ i, i ≠ a → i ≠ b → deg e (join f a b) i = deg e f i := counts hne f _
  obtain ⟨h1,h2,h3⟩ := shrink hu hv hne e
  have ha := (hs a).2; have hb := (hs b).2
  rw [h1] at ha; rw [h2] at hb
  constructor
  · intro i
    by_cases hi : i=a
    · subst i; rw [hm.1,hd.1]; omega
    by_cases hj : i=b
    · subst i; rw [hm.2.1,hd.2.1]; omega
    rw [hm.2.2 i hi hj,hd.2.2 i hi hj,←h3 i hi hj]; exact hs i
  · unfold budget
    apply ntotal_two (d:=0) hne
    · unfold price; rw [hm.1,hd.1,hm.2.1,hd.2.1,h1,h2]; exact merge_numeric _ _ _ _ ha hb hab
    · intro i hi hj; unfold price; rw [hm.2.2 i hi hj,hd.2.2 i hi hj,h3 i hi hj]; omega

theorem separate (hu : f u = a) (hv : f v = b) (hne : a ≠ b) (e : Edges n)
    (hab : cap < mass f a + mass f b) :
    budget e f + cap ≤ budget ((u,v)::e) f := by
  obtain ⟨h1,h2,h3⟩ := shrink hu hv hne e
  apply ntotal_two hne
  · unfold price; rw [h1,h2]; exact cut_numeric _ _ _ _ hab
  · intro i hi hj; unfold price; rw [h3 i hi hj]; omega

/-- An assignment may still coalesce colors. Equal colors never separate. -/
theorem finish (e : Edges n) (f : Paint n) (hs : Safe e f) :
    ∃ g : Paint n, (∀ i j, f i = f j → g i = g j) ∧
      (∀ i, mass g i ≤ cap) ∧ cuts g e * cap ≤ budget e f := by
  induction e generalizing f with
  | nil => exact ⟨f,fun _ _ h => h,fun i => (hs i).1,by simp [cuts]⟩
  | cons pair e ih =>
    obtain ⟨u,v⟩ := pair
    obtain ⟨ht,hb⟩ := remove hs
    by_cases he : f u = f v
    · obtain ⟨g,hg,hm,hc⟩ := ih f ht
      refine ⟨g,hg,hm,?_⟩
      simp only [cuts,hg u v he,↓reduceIte,Nat.zero_add]
      exact Nat.le_trans hc hb
    by_cases hp : mass f (f u) + mass f (f v) ≤ cap
    · obtain ⟨hs',hb'⟩ := merge rfl rfl he hs hp
      obtain ⟨g,hg,hm,hc⟩ := ih _ hs'
      have eq : g u = g v := hg u v (by simp [join,he])
      refine ⟨g,fun i j h => hg i j (by simp only [join,h]),hm,?_⟩
      simp only [cuts,eq,↓reduceIte,Nat.zero_add]
      exact Nat.le_trans hc hb'
    · obtain ⟨g,hg,hm,hc⟩ := ih f ht
      have hh := separate rfl rfl he e (Nat.lt_of_not_ge hp)
      refine ⟨g,hg,hm,?_⟩
      rw [cuts,Nat.add_mul]
      split
      · rw [Nat.zero_mul,Nat.zero_add]; exact Nat.le_trans hc hb
      · rw [Nat.one_mul,Nat.add_comm]; exact Nat.le_trans (Nat.add_le_add_right hc _) hh

theorem mass_id (i : Fin n) : mass id i = 1 := by
  unfold mass; rw [List.map_id]
  exact (List.nodup_finRange n).count_of_mem (List.mem_finRange _)

theorem paint (e : Edges n) (hd : ∀ i, (ends e).count i ≤ 2) :
    ∃ g : Paint n, (∀ i, mass g i ≤ cap) ∧ cuts g e * cap ≤ 4*n := by
  have hs : Safe e id := by
    intro i; rw [mass_id]; refine ⟨by unfold cap; omega,?_⟩
    unfold deg; rw [List.map_id]; exact hd i
  obtain ⟨g,_,hm,hg⟩ := finish e id hs
  refine ⟨g,hm,Nat.le_trans hg ?_⟩
  have hl (i : Fin n) : price e id i ≤ 4 := by
    unfold price; rw [mass_id]; unfold bounty cap; split <;> omega
  have hb := ntotal_bound (List.finRange n) hl
  rw [List.length_finRange,Nat.mul_comm] at hb; exact hb

end Pieces
end Coordinated
