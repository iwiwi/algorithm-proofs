module

public import RangeMode.Boolean
public import RangeMode.Totals

@[expose] public section

/-! A memory produced by independent components with unrestricted
adaptive access to whole blocks. Components may be combined by any
method admitting a short communication transcript under each division
of the component list. This permits arbitrary commutative sketches. -/
namespace RangeMode.Mix

abbrev Data := Nat → Nat

def edit (D : Data) (i x : Nat) : Data := fun k => if k = i then x else D k
def Away (i : Nat) (D E : Data) := ∀ k, k ≠ i → D k = E k

theorem away_edit (D : Data) (i x : Nat) : Away i D (edit D i x) := by
  intro k h; simp [edit,h]

theorem edits {a b : Nat} (h : a ≠ b) (D : Data) (x y : Nat) :
    edit (edit D a x) b y = edit (edit D b y) a x := by
  funext k; simp only [edit]; split <;> split <;> grind

inductive Component where
  | stop (v : Nat)
  | get (i : Nat) (next : Nat → Component)

namespace Component

def value (D : Data) : Component → Nat
  | .stop v => v
  | .get i f => value D (f (D i))

def path (D : Data) : Component → List Nat
  | .stop _ => []
  | .get i f => i :: path D (f (D i))

/-- The first visit to one of a,b, if any, was to a. -/
def owns (a b : Nat) (D : Data) : Component → Bool
  | .stop _ => false
  | .get i f => if i = a then true else if i = b then false else owns a b D (f (D i))

def links (a b : Nat) (D : Data) (T : Component) :=
  T.owns a b D && decide (b ∈ T.path D)

theorem owner_local {a b : Nat} {D E : Data}
    (he : ∀ k, k ≠ a → k ≠ b → D k = E k) (T : Component) :
    T.owns a b D = T.owns a b E := by
  induction T with
  | stop => rfl
  | get i f ih =>
    by_cases h : i = a
    · simp [owns,h]
    by_cases g : i = b
    · simp [owns,g]
    rw [owns,owns,ite_eq_right h,ite_eq_right h,ite_eq_right g,ite_eq_right g,he i h g,ih]

theorem path_local {b : Nat} {D E : Data} (he : Away b D E) (T : Component) :
    b ∈ T.path D ↔ b ∈ T.path E := by
  induction T with
  | stop => rfl
  | get i f ih =>
    by_cases h : i = b
    · simp [path,h]
    simp only [path,List.mem_cons,he _ h,ih]

theorem links_local {a b : Nat} {D E : Data} (he : Away b D E) (T : Component) :
    T.links a b D = T.links a b E := by
  simp only [links,owner_local (a := a) (b := b) (fun k _ h => he k h) T,path_local he]

theorem value_local {b : Nat} {D E : Data} (he : Away b D E) {T : Component}
    (hn : b ∉ T.path D) : T.value D = T.value E := by
  induction T with
  | stop => rfl
  | get i f ih =>
    rw [path,List.mem_cons] at hn
    have h : i ≠ b := fun e => hn (Or.inl e.symm)
    rw [value,value,← he _ h]
    exact ih _ (fun h => hn (Or.inr h))

theorem owns_in {a b : Nat} {D : Data} {T : Component} (ho : T.owns a b D = true) :
    a ∈ T.path D := by
  induction T with
  | stop => simp [owns] at ho
  | get i f ih =>
    rw [path,List.mem_cons]
    by_cases h : a = i
    · exact Or.inl h
    right
    rw [owns,ite_eq_right (Ne.symm h)] at ho
    split at ho
    · contradiction
    · exact ih _ ho

theorem both {a b : Nat} {D : Data} {T : Component}
    (ha : a ∈ T.path D) (hb : b ∈ T.path D) :
    T.links a b D = true ∨ T.links b a D = true := by
  simp only [links,ha,hb,decide_true,Bool.and_true]
  induction T with
  | stop => simp [path] at ha
  | get i f ih =>
    by_cases h : i = a
    · left; simp [owns,h]
    by_cases g : i = b
    · right; simp [owns,g]
    rw [owns,owns,ite_eq_right h,ite_eq_right h,ite_eq_right g,ite_eq_right g]
    simp only [path,List.mem_cons,Ne.symm h,Ne.symm g,false_or] at ha hb
    exact ih _ ha hb

theorem left_if_only {a b : Nat} {D : Data} {T : Component}
    (ha : a ∈ T.path D) (hb : b ∉ T.path D) : T.owns a b D = true := by
  induction T with
  | stop => simp [path] at ha
  | get i f ih =>
    by_cases h : i = a
    · simp [owns,h]
    rw [path,List.mem_cons] at ha hb
    have g : i ≠ b := fun he => hb (Or.inl he.symm)
    rw [owns,ite_eq_right h,ite_eq_right g]
    exact ih _ (ha.resolve_left (Ne.symm h)) (fun he => hb (Or.inr he))

end Component

abbrev Parts := List Component

def link (ps : Parts) (a b : Nat) (D : Data) := ps.any fun T => T.links a b D
def clean (ps : Parts) (a b : Nat) (D : Data) :=
  !(link ps a b D || link ps b a D)

theorem link_local {a b : Nat} {D E : Data} (he : Away b D E) (ps : Parts) :
    link ps a b D = link ps a b E := by
  unfold link; congr 1; funext T; exact T.links_local he

theorem one_side {ps : Parts} {a b : Nat} {D : Data} (hc : clean ps a b D = true)
    {T : Component} (ht : T ∈ ps) :
    (T.owns a b D = true → b ∉ T.path D) ∧ (T.owns a b D = false → a ∉ T.path D) := by
  have hu : a ∈ T.path D → b ∉ T.path D := by
    intro ha hb
    rcases Component.both ha hb with h | h
    · have hl : link ps a b D = true := List.any_eq_true.mpr ⟨T,ht,h⟩
      simp [clean,hl] at hc
    · have hl : link ps b a D = true := List.any_eq_true.mpr ⟨T,ht,h⟩
      simp [clean,hl] at hc
  exact ⟨fun h => hu (Component.owns_in h), fun h ha => by
    rw [Component.left_if_only ha (hu ha)] at h; contradiction⟩

def plant (D : Data) (a b x y : Nat) := edit (edit D a x) b y

theorem fixed_owner (T : Component) (D : Data) (a b x y : Nat) :
    T.owns a b D = T.owns a b (plant D a b x y) := by
  apply Component.owner_local
  intro k h g; simp [plant,edit,h,g]

/-- A mixed input takes its first endpoint from X, its second from Y.
When X and Y are clean, its whole list of component outputs can be
assembled by splicing the two lists at a fixed public split. -/
theorem splice {ps : Parts} {a b : Nat} {D : Data} {x y u v : Nat}
    (hX : clean ps a b (plant D a b x y) = true)
    (hY : clean ps a b (plant D a b u v) = true)
    (T : Component) (ht : T ∈ ps) :
    T.value (plant D a b x v) =
      if T.owns a b D then T.value (plant D a b x y) else T.value (plant D a b u v) := by
  cases he : T.owns a b D with
  | true =>
    have ho := (one_side hX ht).1 ((fixed_owner T _ _ _ _ _).symm.trans he)
    simp only [ite_true]
    symm; exact Component.value_local (by intro k g; simp [plant,edit,g]) ho
  | false =>
    have ho := (one_side hY ht).2 ((fixed_owner T _ _ _ _ _).symm.trans he)
    simp only [Bool.false_eq_true,ite_false]
    symm; exact Component.value_local (by intro k g; simp [plant,edit,g]) ho

end RangeMode.Mix
