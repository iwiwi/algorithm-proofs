module
public import Reach.PromoSquare

@[expose] public section

/-! Charging the ordered pairs of home vertices, their exact internal relation, and the search for each row. -/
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

theorem make_square (q : Quick Γ B) :
    Makes Γ (fun i => square (B i)) (fun i => squareCost (B i)) := by
  apply (q.concatMap (op:=fun i x => (B i).map (fun y => (x,y))) (w:=fun i _ => (B i).length)
    ?_ (by intro i x _; simp)).relax
  · intro i; simp only [squareCost,tally_const,Nat.mul_succ,Nat.le_refl]
  intro J Δ π x p _ v
  exact (p.get q).map (m:=fun j y => (x j,y)) (fun _ _ _ w _ t => (w.get v).pair t)

theorem make_direct (q : Quick Γ E) (v : Quick Γ B) (n : I → Nat) :
    Makes Γ (fun i => direct (E i) (B i)) (fun i => fee (E i) (B i) (n i)) := by
  apply ((make_square v).relax (b:=fun i => fee (E i) (B i) (n i))
    (fun _ => square_le ..)).join
  intro J Δ π p l
  let a j := sweep (E (π j)) (B (π j)) (n (π j))
  let r j (t : Nat × Nat) := if Wave.reach (E (π j)) t.1 t.2 then [t] else []
  have e j : (square (B (π j))).flatMap (r j) = direct (E (π j)) (B (π j)) := by
    unfold direct
    induction square (B (π j)) with
    | nil => rfl
    | cons z l ih =>
      rw [List.flatMap_cons,ih,List.filter_cons]
      simp only [r]
      split <;> simp
  apply (Makes.congr _ e)
  apply (l.concatMap (op:=r) (w:=fun j _ => a j) ?_ ?_).relax (fun _ => price_bound ..)
  · intro K Ω ρ x w _ t
    apply ((((p.compose w).get q).reach t.first t.second).relax (b:=fun j => a (ρ j))
      (by intro; simp only [a,sweep]; omega)).join
    intro M Ξ σ u g
    exact (g.ifTrue ((u.get t).cons (empty _)) (empty _)).cost _
  intro j x _
  simp only [r,a,sweep]; split <;> simp

theorem make_band (q : Quick Γ E) (v : Quick Γ B) (h : Access Γ pos) (s : Quick Γ n)
    (d : Quick Γ x) (r : Quick Γ p) :
    Makes Γ (fun i => band (E i) (B i) (pos i) (n i) (x i) (p i))
      (fun i => sweep (E i) (B i) (n i)) := by
  apply (d.cost _).pair
  apply (r.cost _).pair
  have t := (d.pair (flag _ true)).cons (empty _)
  apply ((make_group q v h s r).pair ((q.search t).relax
    (by intro; simp only [sweep,List.length_cons,List.length_nil]; omega))).join
  intro J Δ π p l
  have z : Access Δ (fun j => hit (E (π j)) (pos (π j)) (x (π j))) :=
    fun _ _ _ w g => ((w.get l.second).get (h _ _ _ (p.compose w) g)).isSome
  apply (make_pattern z l.first).relax
  intro j
  apply Nat.le_trans (List.length_filter_le ..)
  rw [List.length_range]; unfold sweep; omega

end Reach.Promote
