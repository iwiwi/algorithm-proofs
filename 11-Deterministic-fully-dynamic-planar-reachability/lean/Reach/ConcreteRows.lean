module
public import Reach.BridgeBox

@[expose] public section

/-! Combine the computed cross and diagonal ranges. -/
namespace Reach.Code
open Contours Signs Same Gap Prune Publish Brush
variable {n i j k p x y z a : Nat} {u b : Bool}
  {c : Frame Nat} {T : PredV Nat} {E : Net Nat} {pos : Nat → Nat}
  {l : List Arc} {v w : List Nat} {s t : Sheet Nat}

def within (c : Frame Nat) (l : List Arc) (u : Bool) :=
  (tabulate (c.len u) (c.port u) l).map (diagonalRow c u)

theorem sourceRows (g : Drawn c T E) (h : Cert E (graph l) T) (u : Bool) :
    Family (Real (present l) (c.port u) (c.len u)) :=
  true_family (g.ordinary u) (fun _ _ a b => h.proj _ _ (g.inside _ _ a).1 (g.inside _ _ b).1)

theorem diagonal_ok (g : Drawn c T E) (h : Cert E (graph l) T) (u : Bool) :
    Contours.Plan c T (within c l u) (2*c.len u) (2*(16*(c.len u).log2+33))
      (betweenSides c T E u u) := by
  have eq (i j : Nat) (m : i < c.len u) (r : j < c.len u) :=
    h.proj _ _ (g.inside _ _ m).1 (g.inside _ _ r).1
  obtain ⟨_,ord,num,runs,spec⟩ := Brush.extract (pos := c.port u) (l := l) (g.ordinary u) eq
  rw [within,diagonalRow_eq g.toFitted]
  refine ⟨?_,by rw [row_width]; exact num,
    fun x => Nat.le_trans (row_load _ _ _ _ _) (Nat.mul_le_mul_left 2 (runs _)),?_⟩
  · intro z m
    obtain ⟨b,a,rfl⟩ := List.mem_map.mp m
    exact row_good (ord b a)
  intro x y
  constructor
  · rintro ⟨z,m,k⟩
    obtain ⟨b,a,rfl⟩ := List.mem_map.mp m
    obtain ⟨d,e,s⟩ := (row_reads g.toFitted (ord b a)).mp k
    have r := ((spec _ _).mp ⟨b,a,s⟩).2.2
    rw [(reverse_index g.toFitted d).2,(reverse_index g.toFitted e).2] at r
    exact ⟨d,e,r⟩
  rintro ⟨d,e,r⟩
  obtain ⟨p,px⟩ := reverse_index g.toFitted d
  obtain ⟨q,qy⟩ := reverse_index g.toFitted e
  obtain ⟨b,a,s⟩ := (spec _ _).mpr ⟨p,q,by rw [px,qy]; exact r⟩
  exact ⟨_,List.mem_map.mpr ⟨b,a,rfl⟩,(row_reads g.toFitted (ord b a)).mpr ⟨d,e,s⟩⟩

def ranges (c : Frame Nat) (l : List Arc) :=
  (within c l false ++ within c l true) ++ ([cross c l false] ++ [cross c l true])

theorem plan (g : Drawn c T E) (h : Cert E (graph l) T) :
    Contours.Plan c T (ranges c l) (3*total c) (64*(total c).log2+136)
      (fun x y => T x ∧ T y ∧ Path (plain E) x y) := by
  have m := union_plan (union_plan (diagonal_ok g h false) (diagonal_ok g h true))
    (union_plan (across_ok g h false) (across_ok g h true))
  unfold ranges
  refine ⟨m.slices,?_,?_,?_⟩
  · have := m.targets
    unfold total; omega
  · intro x
    have := m.requests x
    have := lg_mono (each_part c true)
    have := lg_mono (each_part c false)
    omega
  intro x y
  rw [m.exact]
  unfold betweenSides on
  cases c.side x <;> cases c.side y <;> simp

end Reach.Code
