module
public import Reach.NativeTree

@[expose] public section

/-! With one hierarchy for all components, count changes and
marks against the original size parameter. -/
namespace Reach.Pairs
open Thirds Tape Flux Patch Cost Ports
variable {V E : Type} [DecidableEq V] {p : Ends V E} {U : List V}
  {N : V → Nat} {S : PredV E} {s z z' : Live E} {A B C : V → VertexTree V}
  {next : Live E → Operation E → Live E} {inv : Live E → Prop}
  {step : Live E → (V → VertexTree V) → Operation E → V → VertexTree V}
  {n i j k b : Nat} {D : PredV Nat} {bank old : Cache} {scope : Signal Nat}
  {c : Component n} {ι : c.ports → V} {η : c.f.Edge → E}

omit [DecidableEq V] in
theorem expense {M a : Nat} (size : U.length ≤ M) (rate : i+k+1 ≤ b*scale M j)
    (ed : a ≤ 3*(i*(2*toll U.length))+1) :
    a+k ≤ (b*43563)*scale M (j+2) := by
  have t : 3*i+(k+1) ≤ 3*b*scale M j := by rw [Nat.mul_assoc]; omega
  have h := Pairs.charges size t (a:=3*(i*(2*toll U.length))) (Nat.le_of_eq (by ac_rfl))
  have eq : 3*b*14521 = b*43563 := by omega
  rw [eq] at h
  omega

theorem fresh_tree (u : Controller p U (1+4*radius (6*n)) S s A next inv step)
    (m : inv z) (few : z.additions ≤ radius (6*n)) (r : tracks p U z.tree C)
    (size : U.length ≤ 6*n) (d : Piece p z c.support ι η)
    (names : ∀ x, N (ι x) = 4*c.a x) :
    ∃ v, Component.Current p z c ι η v 31 ∧ ∀ x, c.shape v = render N (C (ι x)) := by
  obtain ⟨e⟩ := c.root
  have g : ∀ x, (c.address fun _ => 0) (.inl x) = N (ι x) := fun _ => (names _).symm
  obtain ⟨v,h,t,l,b⟩ := extract_tree d c.plane.connected (u.valid _ m) g r (e,false) size
  exact ⟨_,⟨u.toPhase.recover m few,d,h,t,l⟩,b⟩

theorem computed (u : Controller p U (1+4*radius (6*n)) S s A next inv step)
    (m : inv z) (few : z.additions ≤ radius (6*n)) (r : tracks p U z.tree C)
    (size : U.length ≤ 6*n) (d : Piece p z c.support ι η)
    (names : ∀ x, N (ι x) = 4*c.a x)
    (h : SavedRoots N B old) (change : Budget (diff B C) (i*(2*toll U.length)))
    (layers : Component.Compatible c D scope old bank) (mark : Budget D k)
    (rate : i+k+1 ≤ b*scale (6*n) j) :
    ∃ v g, c.Result v g bank 31 (b*43563) (j+2) ∧
      ∀ x, c.shape v = render N (C (ι x)) := by
  obtain ⟨v,w,q⟩ := fresh_tree u m few r size d names
  obtain ⟨g,y,a⟩ := layers.places
  obtain ⟨e⟩ := c.root
  have bill := edits_of_diff h layers.library.1 change (q (e,false)) (Component.shape_valid w.valid y)
  exact ⟨_,_,w.recover y layers.library.1 mark a (expense size rate bill),q⟩

end Reach.Pairs
