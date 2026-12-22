module
public import Reach.PivotRead

@[expose] public section

/-! Executing a full breadth level and all levels leading up to an index. -/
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

variable {t : I → Task} {L : I → List Task} {k : I → Nat} {H : I → Rel Nat}

theorem row_bound {n : Nat} {v : List Nat} (q : Ordered n v) : v.length ≤ n := by
  have e : v ⊆ List.range n := fun _ m => List.mem_range.mpr (q.valid _ m)
  exact Nat.le_trans (smaller q.nodup e) (Nat.le_of_eq List.length_range)

theorem per_task (_q : Quick Γ L) (h : Access Γ pos) (g : Quick Γ n)
    (ord : ∀ i, ∀ x ∈ L i, Ordered (n i) x.2) :
    Each Γ L (fun i => process (n i) (pos i)) (fun _ => weight) := by
  intro J Δ π x p r j
  exact make_process j (pos:=fun i => pos (π i)) (h.get p) (p.get g)
    ((p.small g.bound).le (fun i => row_bound (ord _ _ (r i)))) (fun i => ord _ _ (r i))

theorem make_advance (q : Quick Γ L) (h : Access Γ pos) (g : Quick Γ n)
    (ord : ∀ i, ∀ x ∈ L i, Ordered (n i) x.2) :
    Makes Γ (fun i => advance (n i) (pos i) (L i)) (fun i => tally weight (L i)) :=
  q.concatMap (op:=fun i x => (process (n i) (pos i) x).2)
    (w:=fun _ => weight) (fun Δ π x p r j => (per_task q h g ord Δ π x p r j).second)
    (fun _ _ _ => Nat.le_trans (smaller_task ..).2 (Nat.le_add_left ..))

theorem make_prints (q : Quick Γ L) (h : Access Γ pos) (g : Quick Γ n)
    (ord : ∀ i, ∀ x ∈ L i, Ordered (n i) x.2) :
    Makes Γ (fun i => prints (n i) (pos i) (L i)) (fun i => tally weight (L i)) :=
  q.concatMap (op:=fun i x => (process (n i) (pos i) x).1)
    (w:=fun _ => weight) (fun Δ π x p r j => (per_task q h g ord Δ π x p r j).first)
    (by
      intro i x _
      have e : (process (n i) (pos i) x).1.length ≤ x.2.length := by
        rw [process]; split
        · simp [Brush.base]
        change 2 ≤ x.2.length
        omega
      exact Nat.le_trans e (Nat.le_add_left ..))

theorem make_tasks (q : Quick Γ t) (h : Access Γ pos) (g : Quick Γ n)
    (f : ∀ i, Family (Real (H i) (pos i) (n i))) (r : ∀ i, Correct (n i) (H i) (pos i) (t i))
    (x : Quick Γ k) (s : TinyCost Γ k) :
    Makes Γ (fun i => tasks (n i) (pos i) [t i] (k i)) (fun i => weight (t i)) := by
  apply Alg.rounds (val:=fun i => tasks (n i) (pos i) [t i]) x s _ (q.cons (empty _))
  · intro J Δ π k p _ _ u
    have d j := live (f (π j)) (r (π j)) (k j)
    exact (make_advance u (pos:=fun i => pos (π i)) (h.get p) (p.get g)
      (fun j y m => ((d j).clean y m).1.1)).slow
        (((tinyConst Δ 2).times _).weaken (by intro j; have := (d j).load; omega))
  apply bounded.list
  obtain ⟨c,w⟩ := q.bound.first.common g.bound
  refine ⟨c,fun i e m => ?_⟩
  have y := (live (f i.val.1) (r i.val.1) i.val.2).clean _ m
  obtain ⟨d,a,b⟩ := w i.val.1
  exact ⟨(valid_list d).mpr (fun _ z => (valid_list d).mp a _ (y.2 z)),
    (valid_list d).mpr (fun _ z => Nat.lt_trans (y.1.1.valid _ z) b)⟩

end Reach.Sweeps
