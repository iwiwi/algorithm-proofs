module
public import Reach.IntervalRows

@[expose] public section

/-! Compilation and explicit volume of a same-contour incidence list. -/
namespace Reach.Sweeps
open Alg Contours Signs Gap Same Prune Publish Brush
variable {n i j k p x y z a b d : Nat} {A B : Wave.Arcs} {H : Rel Nat}
  {pos : Nat → Nat} {l : List Arc} {v w : List Nat} {c : Frame Nat} {T : PredV Nat}
  {E : Net Nat} {s t : Sheet Nat} {u : Bool}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I} {ρ : K → J}
  {l : I → List Arc} {v w : I → List Nat} {A B : I → Wave.Arcs}
  {p x y z a b n m : I → Nat} {Q : I → Tree Nat} {D : I → PairTable}
  {s t : I → Option Nat} {u : I → Bool}
variable {pos : I → Nat → Nat} {F G : I → Column}
  {d e : I → Hit} {r q : I → Option Hit} {o : I → Choice}

variable {X : Type} [Store X] {U : I → List Bundle} {f : I → Bundle × Nat → List X}

theorem make_ranges {L : I → List RowKey} {R : I → List IndexKey}
    (y : Makes Γ L a) (z : Makes Γ R a)
    (p : Soft Γ (fun i => (L i).length) b) (k : Soft Γ (fun i => (R i).length) b)
    (r : Soft Γ b a) : Hub.Stored Γ (fun i => ranges (L i) (R i)) a b :=
  Hub.Stored.pack test (u:=Prod.fst) (v:=Prod.fst) (fun q => q.first) (fun q => q.first) y z p k r

theorem inputs_size (pos t) : (inputs pos t).length ≤ need t.1 := by
  simp [inputs,need]
theorem outputs_size (n pos t) : (outputs n pos t).length ≤ need t.1 := by
  simp [outputs,need]

theorem make_wires (h : Access Γ pos) (g : Quick Γ n) (q : Quick Γ U)
    (s : Soft Γ (fun i => tally need (U i)) n) :
    Hub.Stored Γ (fun i => wires (n i) (pos i) (U i)) n n := by
  have t := s.weaken (m:=fun i => (U i).length) (fun _ => tally_length ..)
  apply Hub.Stored.stage ((q.zipIdx (t.bound g.bound)).slow t)
  intro J Δ π p j
  have u := Soft.reindex p s
  have d : Soft Δ (fun i => tally (fun z : Bundle × Nat => need z.1) (U (π i)).zipIdx)
      (fun i => n (π i)) := u.weaken (by intro; rw [tally_zip]; exact Nat.le_refl _)
  apply make_ranges _ _
    (u.weaken (fun i => zip_size (inputs_size (pos (π i))) _))
    (u.weaken (fun i => zip_size (outputs_size (n (π i)) (pos (π i))) _))
    (Soft.point (fun _ => Nat.le_succ _))
  · apply Makes.slow _ d
    apply j.concatMap (op:=fun i => inputs (pos (π i))) _ (fun _ _ _ => inputs_size ..)
    intro K Ω ρ x l _ r
    exact (r.first.second.second.map (m:=fun i a => (pos (π (ρ i)) a.1,(x i).2,a.2))
      (fun _ _ _ c _ z => (h _ _ _ ((p.compose l).compose c) z.first).pair
        ((c.get r.second).pair z.second))).relax (fun _ => Nat.le_add_left ..)
  · apply Makes.slow _ d
    apply j.concatMap (op:=fun i => outputs (n (π i)) (pos (π i))) _ (fun _ _ _ => outputs_size ..)
    intro K Ω ρ x l _ r
    exact (r.first.first.map (m:=fun i a =>
        (pos (π (ρ i)) a,(x i).2,offset (n (π (ρ i))) (x i).1.2.1 a))
      (fun _ _ _ c _ z =>
        let w := (p.compose l).compose c
        (h _ _ _ w z).pair ((c.get r.second).pair
          (read_offset (w.get g) (c.get r.first.second.first) z)))).relax (fun _ => Nat.le_add_right ..)

def within (n pos l) := wires n pos (diagonal n pos l)

theorem make_within (q : Quick Γ l) (h : Access Γ pos) (g : Quick Γ n)
    (f : ∀ i, Family (Real (present (l i)) (pos i) (n i))) :
    Hub.Stored Γ (fun i => within (n i) (pos i) (l i)) (fun i => (l i).length + n i) n := by
  apply Hub.Stored.stage (make_diagonal q h g f)
  intro J Δ π p y
  exact (make_wires (pos:=fun j => pos (π j)) (h.get p) (p.get g) y
    (Soft.reindex p (diagonal_small g f))).budget (Soft.point (by intro; omega))
      (Soft.point (fun _ => Nat.le_succ _))

end Reach.Sweeps
