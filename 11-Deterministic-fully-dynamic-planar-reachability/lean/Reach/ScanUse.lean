module
public import Reach.ScanBody

@[expose] public section

/-! Constant-cost scan steps, reversal and list concatenation. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}
variable {L : I → List X} {val : I → List X → Y} {w : I → X → Nat}

theorem quick_scan (v : Quick Γ L) (k : AccSmall Γ.size L val)
    (init : Quick Γ (fun i => val i []))
    (h : ScanBody Γ L val (fun _ _ => 0)) :
    Makes Γ (fun i => val i (L i)) (fun i => (L i).length) := by
  apply (scan (w:=fun _ _ => 0) v k init @h).relax
  intro i
  suffices ∀ l : List X, tally (fun _ => 0) l = l.length by exact Nat.le_of_eq (this (L i))
  intro l
  induction l with
  | nil => rfl
  | cons x l ih => rw [tally_cons,ih,List.length_cons]; omega

theorem Quick.revAppend {U : I → List X} (v : Quick Γ L) (u : Quick Γ U) :
    Makes Γ (fun i => (L i).reverse ++ U i) (fun i => (L i).length) := by
  let val := fun i (p : List X) => p.reverse ++ U i
  apply quick_scan (val:=val) v
  · exact bounded.append ((v.bound.reindex Split.home).subset (by
      intro s x hx; exact s.subs.1 (List.mem_reverse.mp hx))) (u.bound.reindex Split.home)
  · exact u
  intro J Δ π p x l h e r k
  exact (k.cons r).congr (by intro j; simp [val])

theorem Quick.reverse (v : Quick Γ L) :
    Makes Γ (fun i => (L i).reverse) (fun i => (L i).length) :=
  (v.revAppend (empty Γ)).congr (by intro i; simp)

theorem Quick.append {U : I → List X} (v : Quick Γ L) (u : Quick Γ U) :
    Makes Γ (fun i => L i ++ U i) (fun i => (L i).length) := by
  apply v.reverse.join
  intro J Δ π s r
  exact ((r.revAppend (s.get u)).congr (by intro j; rw [List.reverse_reverse])).relax
    (by intro j; simp)

theorem Quick.length (v : Quick Γ L) (small : bounded Γ.size (fun i => (L i).length)) :
    Makes Γ (fun i => (L i).length) (fun i => (L i).length) := by
  let val := fun (_ : I) (p : List X) => p.length
  apply quick_scan (val:=val) v _ (constant _ 0)
  · intro J Δ π p x l h e r k
    exact r.succ.congr (by intro j; simp [val])
  obtain ⟨c,q⟩ := small.natOut
  refine ⟨c,fun j => Nat.lt_of_le_of_lt ?_ (q j.home)⟩
  dsimp [val]
  rw [←j.whole,List.length_append]; omega

theorem Quick.appendBound {U : I → List X} (v : Quick Γ L) (u : Quick Γ U)
    (h : ∀ i, (L i).length ≤ a i) : Makes Γ (fun i => L i ++ U i) a :=
  (v.append u).relax h

theorem Quick.mapRev {m : I → X → Y} (v : Quick Γ L)
    (h : ∀ {J : Type} (Δ : Env J) (π : J → I) (x : J → X), Link Γ Δ π →
      (∀ j, x j ∈ L (π j)) → Quick Δ x → Quick Δ (fun j => m (π j) (x j))) :
    Makes Γ (fun i => ((L i).map (m i)).reverse) (fun i => (L i).length) := by
  let val (i : I) (p : List X) := (p.map (m i)).reverse
  apply quick_scan (val:=val) v _ (empty _)
  · intro J Δ π p x l s e r k
    have mem (j) : x j ∈ L (π j) := by rw [←e]; simp
    exact ((h _ _ _ s mem k).cons r).congr (by intro j; simp [val])
  let P := {z : I × X // z.2 ∈ L z.1}
  let π : P → I := fun z => z.val.1
  let x : P → X := fun z => z.val.2
  have sm : bounded (Γ.size ∘ π) x := (v.bound.reindex π).mem (fun z => z.property)
  have q := (h _ π x (Link.slot sm) (fun z => z.property) (atSlot sm)).bound
  obtain ⟨c,q⟩ := q
  apply bounded.list
  refine ⟨c,fun j y hy => ?_⟩
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hy)
  exact q ⟨(j.home,a),j.subs.1 ha⟩

theorem Quick.map {m : I → X → Y} (v : Quick Γ L)
    (h : ∀ {J : Type} (Δ : Env J) (π : J → I) (x : J → X), Link Γ Δ π →
      (∀ j, x j ∈ L (π j)) → Quick Δ x → Quick Δ (fun j => m (π j) (x j))) :
    Makes Γ (fun i => (L i).map (m i)) (fun i => (L i).length) := by
  apply (v.mapRev h).join
  intro J Δ π s r
  exact (r.reverse.congr (by intro j; rw [List.reverse_reverse])).relax (by intro j; simp)

end Reach.Alg
