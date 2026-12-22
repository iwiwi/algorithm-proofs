module
public import Reach.Sphere
public import Reach.Bonds

@[expose] public section

/-! A connected dual cut has connected primal support. This supplies
the bond hypothesis of the portal argument without a Jordan curve input.
Take the part connected to a fixed crossing. It has even primal boundary
on its own, so is itself a dual cut. Minimality forces it to be the whole. -/
namespace Reach.Flux
open Portal

variable {V F E : Type} {p : Ends V E} {d : Ends F E} {L : List E}

def endpoint (d : Ends F E) (L : List E) (e : E) : Rel F :=
  fun x y => e ∈ L ∧ joins d e x y

def contact (p : Ends V E) (e f : E) := ∃ x, meets p e x ∧ meets p f x

def crosses (d : Ends F E) (L : List E) (S : F → Prop) :=
  Crosses (endpoint d L) S

def reachCross (p : Ends V E) (d : Ends F E) (L : List E) (S : F → Prop) :=
  withinSet (Touch (contact p)) (crosses d L S)

variable {S : PredV F} {x y : F} {e f : E}

theorem cross_edge {a : E × F} (m : crosses d L S a) :
    a.1 ∈ L ∧ meets d a.1 a.2 := by
  obtain ⟨_,_,⟨l,j⟩,_⟩ := m
  exact ⟨l,(meet_edge j).1⟩

theorem xor_cut {c : Signal F} (h : ∀ u, c u = true ↔ S u) (j : joins d e x y) :
    delta d c e = true ↔ (S x ∧ ¬S y) ∨ (S y ∧ ¬S x) := by
  rw [delta_pair j,← h x,← h y]
  cases c x <;> cases c y <;> decide

theorem crossing_bit {c : Signal F} (h : ∀ u, c u = true ↔ S u) (m : e ∈ L) :
    delta d c e = true ↔ ∃ x, crosses d L S (e,x) := by
  constructor
  · intro k
    rcases (xor_cut h (x := (d e).1) (y := (d e).2) (.inl rfl)).mp k with
        ⟨u,v⟩|⟨u,v⟩
    · exact ⟨(d e).1,u,(d e).2,⟨m,.inl rfl⟩,v⟩
    · exact ⟨(d e).2,u,(d e).1,⟨m,.inr rfl⟩,v⟩
  · rintro ⟨x,a,y,⟨_,j⟩,b⟩
    exact (xor_cut h j).mpr (.inl ⟨a,b⟩)

theorem same_at [DecidableEq V] {x : V} {s t : Signal E}
    (h : ∀ e, e ∈ L → meets p e x → s e = t e) :
    balance p L s x = balance p L t x := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    have b := ih (fun e m => h e (.tail _ m))
    simp only [balance,plus,b]
    by_cases touch : meets p a x
    · rw [h _ (.head _) touch]
    · simp [meets] at touch
      simp [bit,column,plus,unit,touch]

theorem unused_if_off [DecidableEq V] {x : V} {s : Signal E}
    (h : ∀ e, e ∈ L → meets p e x → s e = false) : balance p L s x = false := by
  rw [same_at (t := zero) h,no_flow p _ zero (fun _ _ => rfl)]
  rfl

theorem side_constant {u : Signal E} {g : Signal F}
    (pot : ∀ e, e ∈ L → u e = delta d g e)
    (sub : ∀ e, u e = true → ∃ a, crosses d L S (e,a))
    (r : Path (withinSet (whole d L) S) x y ∨
         Path (withinSet (whole d L) (fun v => ¬S v)) x y) : g x = g y := by
  classical
  let c := fun v => decide (S v)
  have eq : ∀ v, c v = true ↔ S v := fun _ => decide_eq_true_iff
  have walk (T : PredV F) (same : ∀ a b, T a → T b → (S a ↔ S b))
      (path : Path (withinSet (whole d L) T) x y) : g x = g y := by
    clear r
    induction path with
    | nil => rfl
    | @step a b _ h ih =>
      obtain ⟨⟨e,m,j⟩,p,q⟩ := h
      have no : ¬u e = true := by
        intro bit
        have u := (crossing_bit eq m).mpr (sub e bit)
        have both := same _ _ p q
        rcases (xor_cut eq j).mp u with ⟨s,t⟩|⟨s,t⟩
        · exact t (both.mp s)
        · exact t (both.mpr s)
      rw [pot e m,delta_pair j] at no
      exact ih.trans (by simpa using no)
  rcases r with r|r
  · exact walk S (fun _ _ a b => iff_of_true a b) r
  · exact walk (fun v => ¬S v) (fun _ _ a b => iff_of_false a b) r

theorem minimal {u : Signal E} {g : Signal F} {a b : E × F}
    (inside : Connected (whole d L) S) (outside : Connected (whole d L) (fun v => ¬S v))
    (pot : ∀ e, e ∈ L → u e = delta d g e)
    (sub : ∀ e, u e = true → ∃ v, crosses d L S (e,v))
    (m : crosses d L S a) (k : crosses d L S b) (first : u a.1 = true) : u b.1 = true := by
  obtain ⟨s,v,⟨e,z⟩,nv⟩ := m
  obtain ⟨t,w,⟨f,j⟩,nw⟩ := k
  rw [pot _ e,delta_pair z] at first
  rw [pot _ f,delta_pair j,← side_constant pot sub (.inl (inside _ _ s t)),
      ← side_constant pot sub (.inr (outside _ _ nv nw))]
  exact first

variable [DecidableEq V] [DecidableEq F]

theorem bond (plane : Plane d p L)
    (inside : Connected (whole d L) S) (outside : Connected (whole d L) (fun v => ¬S v)) :
    Connected (Touch (contact p)) (crosses d L S) := by
  classical
  intro a b ca cb
  let J (e : E) := ∃ x, crosses d L S (e,x) ∧ Path (reachCross p d L S) a (e,x)
  let u := fun e => decide (J e)
  let c := fun v => decide (S v)
  have sub : ∀ e, u e = true → ∃ x, crosses d L S (e,x) := by
    intro e yes
    obtain ⟨x,good,_⟩ := show J e from of_decide_eq_true yes
    exact ⟨x,good⟩
  have mark : ∀ x, c x = true ↔ S x := fun _ => decide_eq_true_iff
  have conserved : balance p L u = zero := by
    funext v
    by_cases has : ∃ e, meets p e v ∧ J e
    · obtain ⟨e,touch,x,z,path⟩ := has
      have localEq : ∀ f, f ∈ L → meets p f v → u f = delta d c f := by
        intro f m t
        apply Bool.eq_iff_iff.mpr
        rw [crossing_bit mark m]
        refine ⟨sub f,?_⟩
        rintro ⟨y,good⟩
        exact decide_eq_true (show J f from ⟨y,good,path.step ⟨⟨v,touch,t⟩,z,good⟩⟩)
      rw [same_at localEq,plane.rotation.switch]
    · apply unused_if_off
      intro f _ touch
      exact decide_eq_false (fun (h : J f) => has ⟨f,touch,h⟩)
  obtain ⟨g,pot⟩ := plane.zero conserved
  have start : u a.1 = true := decide_eq_true (show J a.1 from ⟨a.2,ca,.nil⟩)
  have yes := minimal inside outside pot sub ca cb start
  obtain ⟨v,good,path⟩ := show J b.1 from of_decide_eq_true yes
  exact path.step ⟨⟨(p b.1).1,.inl rfl,.inl rfl⟩,good,cb⟩

end Reach.Flux
