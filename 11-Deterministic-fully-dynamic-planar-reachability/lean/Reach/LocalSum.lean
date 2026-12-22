module
public import Reach.CollectSize

@[expose] public section

/-! The list of leftmost leaves is a charging device. A changed
subtree can only be charged in its own new component. -/
namespace Reach.Pairs
open Thirds Tape Flux Patch Cost Ports
variable {V E : Type} [DecidableEq V] {p : Ends V E} {U : List V}
  {N : V → Nat} {S : PredV E} {s z z' : Live E} {A B C : V → VertexTree V}
  {next : Live E → Operation E → Live E} {inv : Live E → Prop}
  {step : Live E → (V → VertexTree V) → Operation E → V → VertexTree V}
  {n i j k b : Nat} {D : PredV Nat} {bank old : Cache} {scope : Signal Nat}
  {c : Component n} {ι : c.ports → V} {η : c.f.Edge → E}
variable {g h : Group n V E} {G H : List (Group n V E)}
    {o a u : Cache} {pay time work : Nat}

def count (s : Signal Nat) (X : List Nat) := (X.filter s).length

def share (s : Signal Nat) (N : V → Nat) (T : List (VertexTree V)) (M : List Nat) :=
  3*count s (T.map (N ∘ pin)) + count s M

def paid (s : Signal Nat) (N : V → Nat) (C : V → VertexTree V)
    (old : Cache) (marks : List Nat) (work n : Nat) :=
  ∀ B T, SavedRoots N B old → (∀ t, diff B C t → t ∈ T) →
    work ≤ share s N T marks * rateStep n

omit [DecidableEq V] in
theorem split_count {r l : Signal Nat} (d : leavesApart r l) (x : List Nat) :
    count (fun z => r z || l z) x = count r x + count l x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    unfold count at *
    have := d a
    cases u : r a <;> cases v : l a <;> simp [u,v,ih] at * <;> omega

theorem add_paid {r l : Signal Nat} {marks : List Nat} (d : leavesApart r l)
    (a : paid r N C old marks i n) (b : paid l N C old marks j n) :
    paid (fun x => r x || l x) N C old marks (i+j) n := by
  intro B T h f
  have p := Nat.add_le_add (a _ _ h f) (b _ _ h f)
  rw [← Nat.add_mul] at p
  apply Nat.le_trans p (Nat.mul_le_mul_right _ ?_)
  rw [share,share,share,split_count d,split_count d]
  omega

theorem one_paid {marks : List Nat} {v : g.c.Tree} {w : g.c.Alloc} {l : g.c.Saved v w}
    (hv : loaded N C g v w l) (z : tracks p U s.tree C) (ok : Consistent old)
    (cost : work ≤ (edits old (g.c.shape v)+dirt marks (g.c.shape v))*rateStep n) :
    paid g.c.dom N C old marks work n := by
  obtain ⟨L,P,_,r⟩ := z
  have q := roots P r
  have area : (g.c.shape v).area = g.c.dom := by
    rw [Component.shape,VertexTree.display_area,l.top]
  intro B T g' t
  obtain ⟨e⟩ := g.c.root
  have u := hv.2.2 (e,false)
  obtain ⟨_,good⟩ := l.tree
  have b := payment_list g' ok t q.valid u (Component.shape_valid good l.named) (internal_root l.top)
  unfold dirt at b cost
  rw [area] at b cost
  exact Nat.le_trans cost (Nat.mul_le_mul_right _ (Nat.add_le_add_right b _))

theorem paid.bound {marks : List Nat} (h : paid scope N C old marks work n)
    (u : SavedRoots N B old) (d : Budget (diff B C) i) (z : marks.length ≤ j) :
    work ≤ (3*i+j)*rateStep n := by
  obtain ⟨T,l,f⟩ := d
  apply Nat.le_trans (h _ _ u f) (Nat.mul_le_mul_right _ ?_)
  have t := List.length_filter_le scope (T.map (N ∘ pin))
  rw [List.length_map] at t
  have := List.length_filter_le scope marks
  unfold share count
  omega

end Reach.Pairs
