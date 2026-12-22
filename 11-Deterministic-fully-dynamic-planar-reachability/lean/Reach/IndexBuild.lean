module
public import Reach.BestBucket

@[expose] public section

/-! Uniform construction cost, including generation of every occurrence of a point under its keys. -/
namespace Reach.Range
open Alg Word
variable {I J X Y Z : Type} {Γ : Env I} {P : X → Y → Prop} {h : Y → Nat} {B i j : Nat}
  {x : X} {y z : Y} {L R : List Y}
variable [Store X] [Store Y] {b : Bool} {D : Covering X Y P}
  {T : I → Tree Y} {p q : I → Option Y} {A : I → List Y}

theorem quick_prefer (b : Bool) {f g : I → Nat} (v : Quick Γ f) (u : Quick Γ g) :
    Quick Γ (fun i => decide (prefer b (f i) (g i))) := by
  cases b
  · exact v.le u
  exact u.le v

theorem quick_best (b : Bool) (k : Fast h) (r : Quick Γ p) (s : Quick Γ q) :
    Quick Γ (fun i => best b h (p i) (q i)) := by
  apply r.optionCases
  · intro J Δ π w e
    exact (w.get s).congr (by intro j; rw [e,best])
  intro J Δ π x w e f
  apply (w.get s).optionCases
  · intro K Ω ρ u t
    exact (u.get f).some.congr (by intro j; rw [e,t,best])
  intro K Ω ρ y u t g
  have i := u.get f
  exact ((quick_prefer b (k i) (k g)).ifTrue i.some g.some).congr
    (by intro j; rw [e,t,best]; simp)

theorem copies_best (b : Bool) (h : Y → Nat) : Copies (best b h) :=
  fun _ _ _ _ u v => best_valid u v

theorem copies_enter (b : Bool) (h : Y → Nat) : Copies (enter b h) := by
  intro B l t z a v
  unfold enter
  apply Tree.valid_set l a
  exact best_valid (Tree.valid_get a _) ⟨l,v.2⟩

theorem quick_enter (b : Bool) (k : Fast h) {z : I → Nat × Y} (r : Quick Γ T) (s : Quick Γ z) :
    Quick Γ (fun i => enter b h (T i) (z i)) :=
  r.set s.first (quick_best b k (r.get s.first) s.second.some)

theorem quick_emit {l : Y → List Nat} (v : Sparse l) : Sparse (emit l) := by
  intro I Γ x q
  exact (v q).map (m:=fun i a => (a,x i)) (fun _ _ _ p _ t => t.pair (p.get q))

theorem build (D : Covering X Y P) (b : Bool) (k : Fast h) (u : Quick Γ A) :
    Makes Γ (fun i => index D b h (A i)) (fun i => (A i).length) := by
  have m : Sparse (emit D.right) := quick_emit D.fastR
  have c := Sparse.size (u:=emit D.right) @m u
  apply (Sparse.linear (u:=emit D.right) @m u).join
  intro J Δ π p r
  have a := r.foldCopy (leaf Δ) (copies_enter b h)
    (fun _ _ _ t v => quick_enter b k t v)
  exact a.slow (Soft.reindex p c)

theorem quick_lookup (b : Bool) (k : Fast h) {K : I → List Nat} (r : Quick Γ T) (s : Few Γ K) :
    Quick Γ (fun i => lookup b h (T i) (K i)) := by
  have z := s.map (m:=fun i => (T i).get) (fun _ _ _ p _ u => (p.get r).get u)
  exact (z.read.foldCopy (missing _) (copies_best b h)
    (fun _ _ _ a c => quick_best b k a c)).fast z.count

theorem fast_seek (D : Covering X Y P) (b : Bool) (k : Fast h)
    {x : I → X} (r : Quick Γ T) (s : Quick Γ x) :
    Quick Γ (fun i => seek D b h (T i) (x i)) :=
  quick_lookup b k r (D.fastL s)

end Reach.Range
