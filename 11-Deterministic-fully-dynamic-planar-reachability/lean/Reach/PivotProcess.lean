module
public import Reach.PivotExpand

@[expose] public section

/-! Uniform execution of a task, charging the constant number of reverse waves in all small cases, including zero. -/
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

def weight (a : Task) := a.1.length + a.2.length

theorem make_base (q : Quick Γ l) (h : Access Γ pos) (r : Quick Γ v)
    (s : ∀ i, (v i).length < 4) :
    Makes Γ (fun i => (Brush.base (l i) (pos i) (v i)).map (bundle (v i)))
      (fun i => (l i).length + (v i).length) := by
  simp only [Brush.base,List.map_map]
  let cost i := (l i).length + (v i).length
  have a := r.thread (op:=fun i => bundle (v i) ∘ Brush.single (l i) (pos i) (v i))
    (w:=fun i _ => cost i) (by
      intro J Δ π x p _ g
      exact make_single (p.get q) (pos:=fun j => pos (π j)) (h.get p) (p.get r) g)
  exact a.slow (((tinyConst Γ 4).times cost).weaken (by
    intro i; rw [tally_const]; exact Nat.mul_le_mul_right _ (Nat.le_of_lt (s i))))

theorem make_process {t : I → Task} (q : Quick Γ t) (h : Access Γ pos) (g : Quick Γ n)
    (z : bounded Γ.size (fun i => (t i).2.length)) (ord : ∀ i, Ordered (n i) (t i).2) :
    Makes Γ (fun i => process (n i) (pos i) (t i)) (fun i => weight (t i)) := by
  apply ((q.second.length z).relax (b:=fun i => weight (t i)) (fun _ => Nat.le_add_left ..)).join
  intro J Δ π p m
  apply (m.lt (constant _ 4)).test
  · let P j := decide ((t (π j)).2.length < 4) = true
    let ν := fun j : Subtype P => π j.val
    have k := p.sub P
    have d (j : Subtype P) : (t (ν j)).2.length < 4 := of_decide_eq_true j.property
    exact ((make_base (k.get q.first) (pos:=fun j => pos (ν j)) (h.get k) (k.get q.second) d).pair
      ((empty _ (X:=Task)).cost _)).congr (by intro i; rw [process,ite_eq_left (d i)])
  let P j := decide ((t (π j)).2.length < 4) = false
  let ν := fun j : Subtype P => π j.val
  have k := p.sub P
  have d (j : Subtype P) : ¬(t (ν j)).2.length < 4 := of_decide_eq_false j.property
  exact (make_expand (k.get q.first) (pos:=fun j => pos (ν j)) (h.get k) (k.get q.second)
    (k.get g) (k.small z) (fun _ => ord _)).congr (by intro i; rw [process,ite_eq_right (d i)])

end Reach.Sweeps
