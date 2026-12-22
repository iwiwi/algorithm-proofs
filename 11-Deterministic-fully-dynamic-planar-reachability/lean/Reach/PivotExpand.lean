module
public import Reach.PivotSides

@[expose] public section

/-! One large subproblem emits two finite blocks and two trimmed subproblems. -/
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

abbrev Task := List Arc × List Nat
abbrev Product := List Bundle × List Task

def expand (v : List Nat) (o : Brush.Plan) : Product :=
  ([bundle v o.c,bundle v o.d],[(o.left,o.r),(o.right,o.s)])

def process (n : Nat) (pos : Nat → Nat) (a : Task) : Product :=
  if a.2.length < 4 then ((Brush.base a.1 pos a.2).map (bundle a.2),[])
  else expand a.2 (prepare a.1 pos n a.2)

theorem make_pair (q : Quick Γ l) (h : Access Γ pos) (r : Quick Γ v) (g : Quick Γ n)
    (f : Quick Γ (fun i => vector (v i))) (a : Quick Γ o) (ord : ∀ i, Ordered (n i) (v i)) :
    Makes Γ (fun i =>
      (bundle (v i) (emit (l i) (pos i) (n i) (v i) (o i).p),
       bundle (v i) (emit (l i) (pos i) (n i) (v i) (o i).q)))
      (fun i => (l i).length + (v i).length) :=
  (make_emit q h g r f (choice_read a).second.second.first ord).pair
    (make_emit q h g r f (choice_read a).second.second.second ord)

theorem make_parts {c d : I → Same.Block}
    (f : Quick Γ (fun i => vector (v i))) (t : Quick Γ (fun i => (v i).length))
    (a : Quick Γ o) (r : Quick Γ (fun i => (c i).cells)) (s : Quick Γ (fun i => (d i).cells))
    (p : ∀ i, (c i).cells.length ≤ (v i).length) (k : ∀ i, (d i).cells.length ≤ (v i).length) :
    Makes Γ (fun i =>
      (child (v i) (c i) (d i) (inner (o i)),child (v i) (c i) (d i) (outer (o i))))
      (fun i => (v i).length) :=
  (make_child (side:=fun i => inner (o i)) f t r s p k (fast_inner a)).pair
    (make_child (side:=fun i => outer (o i)) f t r s p k (fast_outer a))

theorem make_expand (q : Quick Γ l) (h : Access Γ pos) (r : Quick Γ v) (g : Quick Γ n)
    (z : bounded Γ.size (fun i => (v i).length)) (ord : ∀ i, Ordered (n i) (v i)) :
    Makes Γ (fun i => expand (v i) (prepare (l i) (pos i) (n i) (v i)))
      (fun i => (l i).length + (v i).length) := by
  let P i := prepare (l i) (pos i) (n i) (v i)
  let cost i := (l i).length + (v i).length
  apply (((r.vector z).pair (r.length z)).relax (b:=cost) (fun _ => Nat.le_add_left ..)).join
  intro J Δ π p d
  apply (pivot_work (p.get q) (pos:=fun j => pos (π j)) (h.get p) d.first d.second).join
  intro K Ω ρ u a
  have b := p.compose u
  apply (make_pair (b.get q) (pos:=fun i => pos (π (ρ i))) (h.get b) (b.get r)
    (b.get g) (u.get d.first) a (fun _ => ord _)).join
  intro M Ξ σ t w
  have k := u.compose t
  let ν i := π (ρ (σ i))
  apply ((make_parts (c:=fun i => (P (ν i)).c) (d:=fun i => (P (ν i)).d)
    (k.get d.first) (k.get d.second) (t.get a) w.first.first w.second.first
    (fun _ => emit_length ..) (fun _ => emit_length ..)).relax
      (b:=fun i => cost (ν i)) (fun _ => Nat.le_add_left ..)).join
  intro Z Φ μ j e
  have c := (b.compose t).compose j
  have y : Access Φ (fun i => pos (ν (μ i))) := h.get c
  apply (((make_trim (pos:=fun i => pos (ν (μ i))) (c.get q) @y e.first).relax (b:=fun i => cost (ν (μ i)))
    (fun _ => Nat.add_le_add_left (child_length ..) _)).pair
    ((make_trim (pos:=fun i => pos (ν (μ i))) (c.get q) @y e.second).relax (b:=fun i => cost (ν (μ i)))
    (fun _ => Nat.add_le_add_left (child_length ..) _))).join
  intro X Ψ τ m f
  have l := m.get (j.get w)
  have x := m.get e
  exact ((l.first.cons (l.second.cons (empty _))).pair
    ((f.first.pair x.first).cons ((f.second.pair x.second).cons (empty _)))).cost _

end Reach.Sweeps
