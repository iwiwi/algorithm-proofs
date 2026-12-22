module
public import Reach.PromoBand

@[expose] public section

/-! A uniform scan of a color row computes both ends of the interval, including an empty interval. -/
namespace Reach.Promote
open Alg Gap Contours Sweeps
variable {i j k n m x y p a b d : Nat} {L B : List Nat} {E F : Wave.Arcs}
  {pos : Nat → Nat} {G : Rel Nat} {T : PredV Nat} {c : Frame Nat}
  {u : Bool} {P Q : Nat → Bool}
open Word
variable {I J K X Y : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {E F : I → Wave.Arcs} {B L : I → List Nat} {G : I → Rel Nat} {T : I → PredV Nat}
  {P Q : I → Nat → Bool} {pos : I → Nat → Nat} {c : I → Frame Nat}
  {i j x y p n m a b d : I → Nat} {u : I → Bool}

theorem fast_xor {v : I → Bool} (q : Quick Γ u) (r : Quick Γ v) :
    Quick Γ (fun i => u i ^^ v i) :=
  (q.ifTrue r.neg r).congr (by intro i; cases u i <;> simp)

theorem make_pattern (q : Access Γ P) (v : Quick Γ L) :
    Makes Γ (fun i => pattern (P i) (L i)) (fun i => (L i).length) := by
  have d := q.atArg (v.headD (constant _ 0))
  apply (d.cost _).pair
  apply (v.filter (m:=fun i x => P i x ^^ initial (P i) (L i))
    (fun _ _ _ t _ y => fast_xor (q _ _ _ t y) (t.get d))).join
  intro J Δ π z l
  apply ((l.headD (constant Δ 1)).cost _).pair
  apply (l.reverse.relax (b:=fun j => (L (π j)).length) (fun _ => List.length_filter_le ..)).join
  intro K Ω ρ g w
  exact (w.headD (constant _ 0)).cost _

theorem make_first (q : Quick Γ E) (v : Quick Γ B) :
    Makes Γ (fun i => first (E i) (B i)) (fun i => (E i).length + (B i).length) := by
  apply ((v.map (m:=fun _ x => (x,x)) (fun _ _ _ _ _ t => t.pair t)).relax
    (b:=fun i => (E i).length+(B i).length) (fun _ => Nat.le_add_left ..)).join
  intro J Δ π z m
  exact ((z.get q).search m).relax (by intro; simp)

theorem fast_owns {D : I → Tree Nat} (v : Quick Γ D) (r : Quick Γ p) (t : Quick Γ y) :
    Quick Γ (fun i => owns (D i) (p i) (y i)) :=
  (v.get t).isSome.both ((v.lookup t (constant _ 0)).eqNat r)

def sweep (E : Wave.Arcs) (B : List Nat) (n : Nat) := E.length + B.length + n + 1

theorem make_group (q : Quick Γ E) (v : Quick Γ B) (h : Access Γ pos) (s : Quick Γ n)
    (r : Quick Γ p) :
    Makes Γ (fun i => Promote.group (E i) (B i) (pos i) (n i) (p i))
      (fun i => sweep (E i) (B i) (n i)) := by
  apply (((make_first q v).relax (b:=fun i => sweep (E i) (B i) (n i))
    (by intro; simp only [sweep]; omega)).pair
      (s.range.relax (by intro; simp only [sweep]; omega))).join
  intro J Δ π t y
  apply (y.second.filter (m:=fun j k =>
    owns (first (E (π j)) (B (π j))) (p (π j)) (pos (π j) k))
    (fun _ _ _ e _ w => fast_owns (e.get y.first) ((t.compose e).get r) (h _ _ _ (t.compose e) w))).relax
  intro; rw [List.length_range]; simp only [sweep]; omega

end Reach.Promote
