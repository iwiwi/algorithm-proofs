module
public import Reach.Physical

@[expose] public section

/-! Incidences of a cluster and the space of its sparse arc lists.
The volume counts both ends of an internal edge and one end of a
boundary edge. Volumes add at a binary merge. -/
namespace Reach.Tape
open Flux Words Ribbons Contours

variable {E F : Type} [DecidableEq F] {p : Ends Nat E}
    {d : Ends F E} {r : Dart E → Dart E} {L : List E}
    {R : Panel p d r L} {C : Bool → Panel p d r L}

def rate (k : Nat) := work k * (64*k.log2+136) + 24

theorem rate_mono {a b : Nat} (e : a ≤ b) : rate a ≤ rate b := by
  have l := lg_mono e
  apply Nat.add_le_add_right
  exact Nat.mul_le_mul (by unfold work; omega) (by omega)

theorem arc_rate (k : Nat) : budget k = rate k * k := by
  rw [rate,budget,Nat.add_mul]

theorem budget_mono {a b : Nat} (h : a ≤ b) : budget a ≤ budget b := by
  rw [arc_rate,arc_rate]
  exact Nat.mul_le_mul (rate_mono h) h

theorem all_length (L : List E) : (allDarts L).length = 2*L.length := by
  induction L with
  | nil => rfl
  | cons e l ih => simp [allDarts] at ih ⊢; omega

namespace Panel
variable (R)

def pins := R.page.band false ++ R.page.band true
def count := total R.page.view
def incident := (allDarts L).filter (fun x => R.area (site p x))
def volume := R.incident.length
def perimeter (n : Nat) := Budget (Boundary.cut p R.area) n
def small (B : Nat) := ∀ x, R.openSet x → x < B

theorem pin_count : R.pins.length = R.count := by
  simp only [pins,count,total,Survey.view,seat_count,List.length_append]

theorem pin_unique : R.pins.Nodup := by
  have h := R.page.seating
  refine List.nodup_append.mpr ⟨h.once _,h.once _,?_⟩
  rintro x m _ t rfl
  exact h.separate x m t

theorem pin_all (x : R.X) : x ∈ R.pins := by
  obtain ⟨j,m⟩ := R.page.seating.complete x
  cases j
  · exact List.mem_append.mpr (.inl m)
  · exact List.mem_append.mpr (.inr m)

theorem pin_label (x y : R.X) (eq : (R.port x).1 = (R.port y).1) : x = y := by
  apply R.page.pins.inj
  apply Prod.ext eq
  have l := R.active x
  have t := R.active y
  have off := R.cut y
  unfold live site at l t
  unfold keep Flux.internal at off
  rw [eq] at l
  cases b : (R.port x).2 <;> cases c : (R.port y).2 <;> simp_all

variable [DecidableEq E]

theorem from_cut {n : Nat} (bound : R.perimeter n) : R.count ≤ n := by
  obtain ⟨s,k,h⟩ := bound
  have nd : (R.pins.map (fun x => (R.port x).1)).Nodup :=
    map_nd R.pin_unique (fun x _ y _ => R.pin_label x y)
  have m := Same.smaller (r := s) nd (by
    intro e a
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp a
    exact h _ (off_exit (R.page.pins.inside x)))
  rw [List.length_map,R.pin_count] at m
  exact Nat.le_trans m k

theorem pins_in : R.count ≤ R.volume := by
  have nd := map_nd (j := R.port) R.pin_unique (fun _ _ _ _ e => R.page.pins.inj e)
  have b := Same.smaller (r := R.incident) nd (by
    intro e m
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    exact List.mem_filter.mpr ⟨all_slots R.page.region.labels _,R.active x⟩)
  rw [List.length_map,R.pin_count] at b
  exact b

omit [DecidableEq E] in
theorem volume_le : R.volume ≤ 2*L.length := by
  rw [← all_length]
  exact List.length_filter_le _ _

theorem price {n : Nat} (h : R.count ≤ n) : budget R.count ≤ rate n * R.volume := by
  rw [arc_rate]
  exact Nat.mul_le_mul (rate_mono h) R.pins_in

end Panel

theorem Union.volume (z : Union R C) : (C false).volume + (C true).volume = R.volume := by
  unfold Panel.volume Panel.incident
  generalize allDarts L = v
  induction v with
  | nil => rfl
  | cons x v ih =>
    have a := z.all (site p x)
    have eq : R.area (site p x) = true ↔
        (C false).area (site p x) = true ∨ (C true).area (site p x) = true := by
      rw [← show R.openSet (site p x) ↔ R.area (site p x) = true from Iff.rfl,a]
      constructor
      · rintro ⟨i,h⟩; cases i; exact .inl h; exact .inr h
      · exact fun h => h.elim (fun k => ⟨false,k⟩) (fun k => ⟨true,k⟩)
    have only : (C false).area (site p x) = true →
        (C true).area (site p x) ≠ true :=
      fun m n => Bool.false_ne_true (z.disjoint _ _ _ m n)
    cases l : (C false).area (site p x) <;> cases t : (C true).area (site p x) <;>
      cases q : R.area (site p x) <;> simp [l,t,q] at eq only ⊢ <;> omega

theorem Union.small (z : Union R C) {B : Nat} (h : R.small B) (i : Bool) :
    (C i).small B :=
  fun _ m => h _ ((z.all _).mpr ⟨i,m⟩)

end Reach.Tape
