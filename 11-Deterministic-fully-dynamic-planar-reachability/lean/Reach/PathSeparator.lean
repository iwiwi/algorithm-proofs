module
public import Reach.LaceTree

@[expose] public section

/-! A balanced separator for arbitrary marked items, allowing arbitrarily many items at one vertex. -/
namespace Reach.Paths
open Wagner _root_.Reach.Sep Flux Tape
variable {V X E : Type} {G T : Rel V} {r : V} {d : V → Nat} {x y z : X}

noncomputable def mass (A : PredV E) (p : E → V) (P : PredV V) : Nat :=
  size (fun e => A e ∧ P (p e))

def region (G : Rel V) (P : PredV V) :=
  ∀ a b, P a → P b → Path (within G P) a b

def light (A : PredV E) (p : E → V) (P : PredV V) :=
  2 * mass A p P ≤ size A

def away (P Q : PredV V) := ∀ x, P x → ¬Q x

def balanced (G : Rel V) (A : PredV E) (p : E → V) (Z : PredV V) :=
  ∀ P, region G P → away P Z → light A p P

variable [Listed E] {A : PredV E} {p : E → V} {P Q : PredV V}

theorem heavy_meet (h : ¬light A p P) (k : ¬light A p Q) :
    ∃ v, P v ∧ Q v := by
  apply Classical.byContradiction
  intro t
  have r : mass A p P + mass A p Q ≤ size A := by
    unfold mass
    rw [←size_union (fun i a b => t ⟨_,a.2,b.2⟩)]
    exact size_mono fun _ u => u.elim And.left And.left
  unfold light at *
  omega

theorem balanced_lace [Listed V] (c : Drawing G) (s : Span G T r d)
    (live : ∀ e, A e → endAt G (p e)) :
    ∃ i, balanced G A p (fun v => cover c T v i) := by
  apply Classical.byContradiction
  intro bad
  have build (i : c.X) : ∃ P, region G P ∧ away P (fun v => cover c T v i) ∧ ¬ light A p P := by
    have b : ¬balanced G A p (fun v => cover c T v i) := fun m => bad ⟨i,m⟩
    obtain ⟨P,f⟩ := Classical.not_forall.mp b
    obtain ⟨a,k⟩ := Classical.not_imp.mp f
    exact ⟨P,a,Classical.not_imp.mp k⟩
  obtain ⟨B,t⟩ := Classical.axiomOfChoice build
  have l (i) (x) (h : B i x) : endAt G x := by
    have w := (t i).2.2
    have g : ∃ e, A e ∧ B i (p e) := by
      apply Classical.byContradiction
      intro f
      have k : mass A p (B i) = 0 :=
        count_zero (fun ⟨e,z⟩ => f ⟨e,z⟩)
      exact w (by unfold light; simp [k])
    obtain ⟨e,u,v⟩ := g
    have q := (t i).1 _ _ h v
    have first {y} (a : Path (within G (B i)) x y) (b : endAt G y) : endAt G x := by
      induction a with
      | nil => exact b
      | step _ e ih => exact ih ⟨_,e.2.2⟩
    exact first q (live _ u)
  have meet (i j) : ∃ z, locus c T (B i) z ∧ locus c T (B j) z := by
    obtain ⟨x,u,v⟩ := heavy_meet (t i).2.2 (t j).2.2
    obtain ⟨w,rfl⟩ := (c.at_iff x).mp (l _ x u)
    exact ⟨w,⟨_,u,.inl (.inl .nil)⟩,⟨_,v,.inl (.inl .nil)⟩⟩
  obtain ⟨i,x,u,v⟩ := (lace_tree (c:=c) s).helly (fun i => locus c T (B i)) meet
    (fun i _ _ => locus_connected s (l i) (t i).1)
  exact (t i).2.1 x u v

def bundle (T : Rel V) (L : List V) (v : V) := ∃ y, y ∈ L ∧ Path T v y

theorem four_paths [Listed V] (c : Drawing G) (s : Span G T r d)
    (live : ∀ e, A e → endAt G (p e)) :
    ∃ L : List V, L.length = 4 ∧ (∀ v ∈ L, endAt G v) ∧ balanced G A p (bundle T L) := by
  obtain ⟨i,q⟩ := balanced_lace c s live
  let j := pick (Orbit c.s.face) i
  refine ⟨[c.p i,c.p (c.s.t i),c.p j,c.p (c.s.t j)],rfl,?_,?_⟩
  · simp [c.present]
  intro P k w
  apply q _ k
  rintro x u ((a|a)|(a|a))
  · exact w x u ⟨_,by simp,a⟩
  · exact w x u ⟨_,by simp,a⟩
  · exact w x u ⟨_,by simp [j],a⟩
  · exact w x u ⟨_,by simp [j],a⟩

end Reach.Paths
