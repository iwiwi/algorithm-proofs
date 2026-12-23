module
public import Two.Frontier.StrictRelease
public import Two.Frontier.WinUpdate

@[expose] public section
namespace Two
open Keys Change

/-!
A node stores a generous domain for the samples. Its parent only sees
labels that actually separated adjacent answers during their lifetime.
The lower answer f rises to F and the preceding answer g rises to G.
-/
namespace Witness

def includeNew (P : Int) (F G : Int → Int) (u t : Keys) :=
  u.union (restrictRise P F G t)

def waste (P : Int) (f g : Int → Int) (u : Keys) :=
  u.diff (restrictRise P f g u)

def notice (P : Int) (f F : Int → Int) (s t k l : Keys) :=
  l.union (transmit P F ((transmit P (adj P f) k).union
    (gain P s t (adj P f) (adj P F))))

variable {P : Int} {f g F G : Int → Int} {s t u k l : Keys}

theorem inside (h : Inside P u) (a : Int → Int) (b : Int → Int) :
    Inside P (restrictRise P a b u) :=
  fun _ m => h _ ((mem_keep ..).mp m).1

theorem cover (hp : 0<P) (c : Circle P f) (d : Circle P g)
    (v : Release P t f g) (m : Inside P t) (u : Keys) :
    Release P (includeNew P f g u t) f g :=
  (Lifted.strict hp (f:=f) (g:=g) (k:=t) ⟨c,d,m,v⟩).moves.enlarge
    (fun _ h => (mem_union ..).mpr (.inr h))

theorem count (h : Inside P u) (a : ShiftOn P k f g) :
    u.size ≤ (waste P f g u).size + k.size := by
  have v := restrict_minimal h a
  apply Nat.le_trans _ (Nat.add_le_add_left v (waste P f g u).size)
  refine Nat.le_trans ?_ (card_union ..)
  apply card_mono
  intro y e
  simp only [waste,mem_union,mem_diff]
  grind

theorem clean (P : Int) (f g : Int → Int) (t : Keys) :
    (waste P f g (restrictRise P f g t)).size = 0 := by
  have a : waste P f g (restrictRise P f g t) = empty := by
    ext
    simp only [waste,mem_diff,restrictRise,mem_keep,not_mem]
    grind
  rw [a]
  rfl

theorem charge (hp : 0<P) (h : Inside P u)
    (a : Lifted P ⟨f,F⟩ k) (b : Circle P G) (m : ∀ x, g x ≤ G x) (t : Keys) :
    (waste P F G (includeNew P F G u t)).size ≤ (waste P f g u).size+k.size := by
  refine Nat.le_trans ?_ (card_union (waste P f g u) k)
  apply card_mono
  intro y e
  have d := ((mem_diff ..).mp e)
  have s : ¬(F (adj P F y)=y ∧ y<G (adj P F y)) := by
    intro p
    exact d.2 ((mem_keep ..).mpr ⟨d.1,decide_eq_true p⟩)
  have p : y ∈ u := ((mem_union ..).mp d.1).resolve_right fun q =>
    s (of_decide_eq_true ((mem_keep ..).mp q).2)
  apply (mem_union ..).mpr
  by_cases q : y ∈ restrictRise P f g u
  · right
    have w : f (adj P f y)=y ∧ y<g (adj P f y) :=
      of_decide_eq_true ((mem_keep ..).mp q).2
    by_cases n : f (adj P f y) = F (adj P f y)
    · have r : F (adj P f y)=y := n.symm.trans w.1
      have j := (adj_le hp a.stop ..).mpr (Int.le_of_eq r)
      have v := Int.le_trans (m _) (b.mono j)
      have z := a.stop.mono j
      have i := adj_at hp a.stop y
      exact False.elim (s ⟨Int.le_antisymm i (Int.le_trans (Int.le_of_eq r.symm) z),
        Int.lt_of_lt_of_le w.2 v⟩)
    have z : f (adj P f y)%P ∈ k := a.moves.whereAt _ n
    rwa [w.1,Int.emod_eq_of_lt (h y p).1 (h y p).2] at z
  exact .inl ((mem_diff ..).mpr ⟨p,q⟩)

/-- Only two scans are needed, using the existing releases and sample
repairs. In the first case the level y had an old preimage. In the
second case its new right endpoint is a gain or was itself sampled. -/
theorem inspect (hp : 0<P) (s₀ : Inside P s) (t₀ : Inside P t)
    (a : Lifted P ⟨f,F⟩ k) (b : Lifted P ⟨g,G⟩ l) (v : Release P u f g) :
    (includeNew P F G u t).diff u =
      (restrictRise P F G (Two.joined t (notice P f F s t k l))).diff u := by
  ext y
  have h (m : y ∈ restrictRise P F G t) (d : y ∉ u) : y ∈ notice P f F s t k l := by
    obtain ⟨p,q⟩ := (mem_keep ..).mp m
    have e : F (adj P F y) = y ∧ y < G (adj P F y) := of_decide_eq_true q
    have yr := Int.emod_eq_of_lt (t₀ y p).1 (t₀ y p).2
    let i := adj P F y
    have j : i ≤ adj P f y := a.moves.adj_le hp a.start a.stop _
    apply (mem_union ..).mpr
    by_cases z : f (adj P f y) = y
    · left
      have e₀ : f (adj P f y) = g (adj P f y) := by
        apply Decidable.byContradiction
        intro n
        have w : f (adj P f y)%P ∈ u := v.whereAt _ n
        rw [z,yr] at w
        exact d w
      have g₀ : y < G (adj P f y) := Int.lt_of_lt_of_le e.2 (b.stop.mono j)
      have w : g (adj P f y)%P ∈ l := b.moves.whereAt _ (show g (adj P f y) ≠ G (adj P f y) by omega)
      rwa [←e₀,z,yr] at w
    right
    have h : repeats P ((transmit P (adj P f) k).union
        (gain P s t (adj P f) (adj P F))) i := by
      apply (mem_union ..).mpr
      by_cases w : repeats P (transmit P (adj P f) s) i
      · left
        rw [transmit_eq s₀ (a.start.adjoint hp)] at w
        obtain ⟨x,_,eq⟩ := w
        have t : adj P f (f i)=i := by
          apply Int.le_antisymm _ (tip_above hp a.start _)
          rw [←eq]
          exact (a.start.adjoint hp).mono (adj_at hp a.start _)
        have r : f i ≠ F i := by
          intro n
          have w : f i=y := n.trans e.1
          exact z (Int.le_antisymm (adj_at hp a.start _)
            (Int.le_trans (Int.le_of_eq w.symm) (a.start.mono j)))
        have m := trans_hit (a.start.adjoint hp) (a.moves.whereAt i r)
        rwa [t] at m
      right
      refine (mem_diff ..).mpr ⟨?_,w⟩
      exact trans_hit (a.stop.adjoint hp) (x:=y) (s:=t) (by unfold repeats; rwa [yr])
    have w : F i % P ∈ transmit P F _ := trans_hit a.stop h
    have r : F i=y := e.1
    rwa [r,yr] at w
  simp only [includeNew,mem_diff,mem_union,restrictRise,mem_keep,mem_joined] at *
  grind

end Witness

namespace Machine

variable {δ : Nat} {I : Type} {D : Context I} {m : I → Nat}
  {p : I → Int} {k l u : I → Keys} {f g : I → Line} {s : I → Change Keys}

def Rises.inspect (x : Rises δ D m p f k) (r : Register δ D m p s)
    (z : SetRead δ D u) (t : Batch δ D m l) (w : Query δ D (fun i => (g i).dst))
    (v : ∀ i, (g i).Lifted (p i) (l i)) (y : ∀ i, Release (p i) (u i) (f i).src (g i).src)
    (cost : Budget D m (fun i => ((f i).inv (p i) |>.flow (p i) (s i)).bill
      (5*(k i).size))) :
    Batch δ D m (fun i => (Witness.includeNew (p i) (f i).dst (g i).dst
      (u i) (s i).dst).diff (u i)) := by
  have b := x.hot.transmit x.per (f:=fun i => adj (p i) (f i).src)
    (fun e => x.inverse.first e)
  have j := r.gain x.per x.inverse b (fun i => ((x.ok i).inverse
    (x.per.pos i)).onKeys (r.grows i)) (cost.smaller (fun _ => Nat.sub_le_sub_right
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (transmit_size ..)) _) _))
  let a := fun i => Witness.notice (p i) (f i).src (f i).dst
    (s i).src (s i).dst (k i) (l i)
  have c : Batch δ D m a :=
    t.union ((b.union j).transmit x.per (f:=fun i => (f i).dst) (fun e => x.maps.last e))
  have d : Batch δ D m (fun i => Two.joined (s i).dst (a i)) := by
    apply c.select (fun _ _ h => ((mem_joined ..).mp h).2)
    intro J E e h y q w
    exact ((Stored.atCtx r.right h).member w).iff (fun j => by simp [q j])
  exact ((d.strict x.maps.new w).diff z).eq (fun i =>
    (Witness.inspect (x.per.pos i) (r.grows i).1 (r.grows i).2.1 (x.ok i) (v i) (y i)).symm)

end Machine
end Two
