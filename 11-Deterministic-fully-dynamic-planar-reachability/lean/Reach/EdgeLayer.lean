module
public import Reach.WeightedCut

@[expose] public section

/-! Edge pieces at unmarked components. The carrier may include loops and repeated ordered pairs. -/
namespace Reach.Paths
open Wagner _root_.Reach.Sep
variable {V E : Type} {G : Rel V} {J A B D : PredV E} {p q : E → V}
  {e f : E} {u v : V} {P Q Z : PredV V} {R : Nat}

def pins (p q : E → V) (e : E) := two (p e) (q e)

def carried (G : Rel V) (J : PredV E) (p q : E → V) :=
  ∀ e, J e → p e = q e ∨ G (p e) (q e)

def chunk (p q : E → V) (J : PredV E) (P : PredV V) :=
  fun e => J e ∧ (P (p e) ∨ P (q e))

def closedAway (G : Rel V) (Z P : PredV V) :=
  ∀ x y, P x → G x y → ¬Z y → P y

theorem closed_isle (G : Rel V) (Z : PredV V) (x : V) :
    closedAway G Z (isle G (compl Z) x) :=
  fun _ _ a b c => ⟨c,a.2.step ⟨a.1,c,b⟩⟩

theorem chunk_touches (c : carried G J p q) (s : both G) (k : closedAway G Z P)
    (b : chunk p q J P e) (a : pins p q e v) (n : ¬Z v) : P v := by
  obtain ⟨t,m⟩ := b
  rcases a with rfl|rfl
  · rcases m with h|h
    · exact h
    rcases c _ t with g|g
    · rwa [g]
    exact k _ _ h (s g) n
  rcases m with h|h
  · rcases c _ t with g|g
    · rwa [←g]
    exact k _ _ h g n
  exact h

theorem touch_in (b : J e) (a : pins p q e v) (m : P v) : chunk p q J P e := by
  refine ⟨b,?_⟩
  rcases a with rfl|rfl
  · exact .inl m
  exact .inr m

theorem chunk_rim (c : carried G J p q) (s : both G) (k : closedAway G Z P) :
    rim (pins p q) J (chunk p q J P) ⊑ Z := by
  rintro v ⟨⟨e,t,a⟩,f,⟨m,n⟩,b⟩
  exact Classical.byContradiction (fun z => n (touch_in m b (chunk_touches c s k t a z)))

def caught (J : PredV E) (p : E → V) (Z : PredV V) :=
  fun e => J e ∧ Z (p e)

variable [Listed E]

theorem chunk_light (c : carried G J p q) (s : both G)
    (a : balanced G J p P) (b : balanced G (caught J p P) q Q)
    (l : region G Z) (n : away Z (P ⋓ Q)) (_k : closedAway G (P ⋓ Q) Z) :
    4 * size (chunk p q J Z) ≤ 3 * size J := by
  by_cases z0 : ¬filled Z
  · have zero : size (chunk p q J Z) = 0 := count_zero (by
      rintro ⟨e,_,t|t⟩ <;> exact z0 ⟨_,t⟩)
    simp [zero]
  obtain ⟨x,zx⟩ : filled Z := Classical.byContradiction z0
  let S := isle G (compl P) x
  have un : Z ⊑ compl P := fun _ t u => n _ t (.inl u)
  have sub : Z ⊑ S := fun _ t => ⟨un _ t,within_grow (l _ _ zx t) un⟩
  let H := caught J p P
  let X := fun e => J e ∧ S (p e)
  let Y := fun e => H e ∧ Z (q e)
  have first : 2*size X ≤ size J := a S (isle_region s _ _) (fun _ t => t.1)
  have second : 2*size Y ≤ size H := b Z l (fun _ t u => n _ t (.inr u))
  have w : size X + size H ≤ size J := by
    rw [←size_union (fun i u v => u.2.1 v.2)]
    exact size_mono fun _ t => t.elim And.left And.left
  have t : chunk p q J Z ⊑ X ⋓ Y := by
    intro i m
    by_cases f : P (p i)
    · exact .inr ⟨⟨m.1,f⟩,m.2.resolve_left (fun v => un _ v f)⟩
    have ms : chunk p q J S i := ⟨m.1,m.2.imp (sub _) (sub _)⟩
    exact .inl ⟨m.1,chunk_touches c s (closed_isle G P x) ms (.inl rfl) f⟩
  have z := Nat.le_trans t.size (merge_bound X Y)
  omega

end Reach.Paths
