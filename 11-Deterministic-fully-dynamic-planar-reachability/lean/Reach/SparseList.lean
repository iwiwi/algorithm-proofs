module
public import Reach.IndexList

@[expose] public section

/-! Expanding a list by a polylogarithmic number of records per entry. The common factor is chosen before all instances and all entries. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}
variable {L : I → List X} {val : I → List X → Y} {w : I → X → Nat}

def Thin (Γ : Env I) (L : I → List X) (op : I → X → List Y) :=
  ∀ {J : Type} (Δ : Env J) (π : J → I) (x : J → X), Link Γ Δ π →
    (∀ j, x j ∈ L (π j)) → Quick Δ x → Few Δ (fun j => op (π j) (x j))

variable {op : I → X → List Y}

theorem thin_bound (v : Quick Γ L) (h : Thin Γ L op) :
    Soft Γ (fun i => ((L i).flatMap (op i)).length) (fun i => (L i).length) := by
  let P := {z : I × X // z.2 ∈ L z.1}
  let π : P → I := fun z => z.val.1
  let x : P → X := fun z => z.val.2
  have sm : bounded (Γ.size ∘ π) x := (v.bound.reindex π).mem (fun z => z.property)
  obtain ⟨c,r⟩ := (h _ π x (Link.slot sm) (fun z => z.property) (atSlot sm)).count.fact
  refine ⟨c,fun i => Nat.le_trans (flat_bound (op i) (L i) (factor (Γ.size i) c)
    (fun a t => r ⟨(i,a),t⟩)) (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩

theorem Quick.flatThin (v : Quick Γ L) (h : Thin Γ L op) :
    Makes Γ (fun i => (L i).flatMap (op i)) (fun i => (L i).length) := by
  have b := thin_bound (op:=op) v @h
  have g := v.map (m:=op) (fun _ _ _ p m r => (h _ _ _ p m r).read)
  apply g.join
  intro J Δ π t q
  apply (q.flatten.congr (fun _ => flat_eq ..)).slow
  have s : Soft Δ (fun j => ((L (π j)).map (op (π j))).flatten.length)
      (fun j => (L (π j)).length) := by
    simp only [flat_eq]; exact Soft.reindex t b
  exact s.plus (Soft.point (by intro j; simp))

theorem Few.flatThin (v : Few Γ L) (h : Thin Γ L op) :
    Few Γ (fun i => (L i).flatMap (op i)) :=
  ⟨(v.read.flatThin (op:=op) @h).fast v.count,(thin_bound (op:=op) v.read @h).chain v.count⟩

theorem Sparse.linear {u : X → List Y} (h : Sparse u) (v : Quick Γ L) :
    Makes Γ (fun i => (L i).flatMap u) (fun i => (L i).length) :=
  v.flatThin (op:=fun _ => u) (fun _ _ _ _ _ q => h q)

theorem Sparse.size {u : X → List Y} (h : Sparse u) (v : Quick Γ L) :
    Soft Γ (fun i => ((L i).flatMap u).length) (fun i => (L i).length) :=
  thin_bound (op:=fun _ => u) v (fun _ _ _ _ _ q => h q)

theorem Few.flatMap {u : X → List Y} (v : Few Γ L) (h : Sparse u) :
    Few Γ (fun i => (L i).flatMap u) :=
  v.flatThin (op:=fun _ => u) (fun _ _ _ _ _ q => h q)

theorem Few.cross {R : I → List Y} {m : X → Y → Z} (v : Few Γ L) (u : Few Γ R)
    (k : Fast (fun p : X × Y => m p.1 p.2)) :
    Few Γ (fun i => (L i).flatMap (fun x => (R i).map (m x))) := by
  apply v.flatThin (op:=fun i x => (R i).map (m x))
  intro J Δ π x t _ q
  apply (u.get t).map (m:=fun j => m (x j))
  intro K Ω ρ y e _ w
  exact k ((e.get q).pair w)

end Reach.Alg
