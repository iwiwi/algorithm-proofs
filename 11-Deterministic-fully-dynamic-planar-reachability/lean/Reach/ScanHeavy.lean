module
public import Reach.ScanUse

@[expose] public section

/-! Composition of weighted scans. A per-item algorithm has one uniform implementation, even on long nested scans. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}
variable {L : I → List X} {val : I → List X → Y} {w : I → X → Nat}

def Each (Γ : Env I) (L : I → List X) (m : I → X → Y) (w : I → X → Nat) :=
  ∀ {J : Type} (Δ : Env J) (π : J → I) (x : J → X), Link Γ Δ π →
    (∀ j, x j ∈ L (π j)) → Quick Δ x → Makes Δ (fun j => m (π j) (x j)) (fun j => w (π j) (x j))

variable {op : I → X → Y}

theorem Each.bound (q : Each Γ L op w) (v : bounded Γ.size L) :
    bounded Γ.size (fun i => (L i).map (op i)) := by
  let P := {z : I × X // z.2 ∈ L z.1}
  let π : P → I := fun z => z.val.1
  let x : P → X := fun z => z.val.2
  have sm : bounded (Γ.size ∘ π) x := (v.reindex π).mem (fun z => z.property)
  obtain ⟨c,u⟩ := (q _ π x (Link.slot sm) (fun z => z.property) (atSlot sm)).bounded
  apply bounded.list
  refine ⟨c,fun i y hy => ?_⟩
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
  exact u ⟨(i,a),ha⟩

theorem Quick.thread (v : Quick Γ L) (h : Each Γ L op w) :
    Makes Γ (fun i => (L i).map (op i)) (fun i => tally (w i) (L i)) := by
  let val (i : I) (p : List X) := (p.map (op i)).reverse
  have k : AccSmall Γ.size L val := by
    apply ((Each.bound (op:=op) (w:=w) @h v.bound).reindex Split.home).subset
    intro j y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hy)
    exact List.mem_map.mpr ⟨x,j.subs.1 hx,rfl⟩
  have b : ScanBody Γ L val w := by
    intro J Δ π p x l s e r k
    have mem (j) : x j ∈ L (π j) := by rw [←e]; simp
    apply (h _ _ _ s mem k).join
    intro K Ω ρ g a
    exact ((a.cons (g.get r)).congr (by intro j; simp [val])).cost _
  apply (scan (w:=w) v k (empty _) @b).join
  intro J Δ π s r
  exact (r.reverse.congr (by intro j; simp [val])).relax (by intro j; simp [val,tally])

theorem Quick.flatten {L : I → List (List X)} (v : Quick Γ L) :
    Makes Γ (fun i => (L i).flatten)
      (fun i => (L i).flatten.length + (L i).length) := by
  let val (_ : I) (p : List (List X)) := p.flatten.reverse
  have k : AccSmall Γ.size L val := by
    obtain ⟨c,q⟩ := v.bound.get
    apply bounded.list
    refine ⟨c+1,fun j x hx => ?_⟩
    obtain ⟨l,hl,a⟩ := List.mem_flatten.mp (List.mem_reverse.mp hx)
    exact (valid_list (Nat.lt_of_lt_of_le (const_words _ 1) (words_mono _ (by omega)))).mp
      ((q j.home l (j.subs.1 hl)).up (words_mono _ (by omega))) x a
  let w := fun (_ : I) (x : List X) => x.length
  have h : ScanBody Γ L val w := by
    intro J Δ π p x l s e r k
    exact (k.revAppend r).congr (by intro j; simp [val])
  have a := scan (w:=w) v k (empty _) @h
  apply (a.relax (b:=fun i => (L i).flatten.length + (L i).length)
    (by intro i; simp [tally,w,List.length_flatten])).join
  intro J Δ π s r
  exact (r.reverse.congr (by intro j; simp [val])).relax (by intro j; simp [val])

end Reach.Alg
