module
public import Reach.Signs

@[expose] public section

/-! Naming the sheets, extending an interface by isolated points, and
compressing an aggregate to one chosen parity per terminal pair. -/
namespace Reach.Signs
variable {V : Type} {E H : Net V} {T U : PredV V} {p q : Sheet V}

def swapAt (f : V → Bool) (p : Sheet V) : Sheet V := (p.1, p.2 ^^ f p.1)

def gauge (f : V → Bool) (E : Net V) : Net V :=
  fun p q => E (swapAt f p) (swapAt f q)

theorem swap_twice (f : V → Bool) (p : Sheet V) :
    swapAt f (swapAt f p) = p := by
  cases p with
  | mk x a => unfold swapAt; simp

theorem swap_flip (f : V → Bool) (p : Sheet V) :
    swapAt f (flip p) = flip (swapAt f p) := by
  cases p with
  | mk x a =>
    simp only [flip,swapAt]
    cases a <;> cases f x <;> rfl

theorem Sym.gauge (h : Sym E) (f : V → Bool) : Sym (gauge f E) := by
  intro p q e
  unfold Signs.gauge
  rw [swap_flip,swap_flip]
  exact h _ _ e

theorem plain_gauge (f : V → Bool) (E : Net V) :
    plain (gauge f E) = plain E := by
  funext x y
  apply propext
  constructor
  · exact fun ⟨a,b,e⟩ => ⟨a ^^ f x,b ^^ f y,e⟩
  · rintro ⟨a,b,e⟩
    refine ⟨(swapAt f (x,a)).2,(swapAt f (y,b)).2,?_⟩
    change E (swapAt f (swapAt f (x,a))) (swapAt f (swapAt f (y,b)))
    rw [swap_twice,swap_twice]
    exact e

theorem path_gauge (f : V → Bool) :
    Path (gauge f E) p q ↔ Path E (swapAt f p) (swapAt f q) := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | step _ e ih => exact ih.step e
  · have aux (u v : Sheet V) (h : Path E u v) :
        Path (gauge f E) (swapAt f u) (swapAt f v) := by
      induction h with
      | nil => exact .nil
      | step _ e ih =>
        apply ih.step
        unfold gauge
        rw [swap_twice,swap_twice]
        exact e
    intro h
    simpa only [swap_twice] using aux _ _ h

theorem Cert.rebase (h : Cert E H T) (f : V → Bool) :
    Cert (gauge f E) (gauge f H) T where
  trueDeck := h.trueDeck.gauge f
  codeDeck := h.codeDeck.gauge f
  proj := by rw [plain_gauge,plain_gauge]; exact h.proj
  signs := by
    intro p q hp hq s
    rw [path_gauge,path_gauge]
    apply h.signs (swapAt f p) (swapAt f q) hp hq
    intro x a b ra rb
    have cvt (c : Bool) (r : Path E (swapAt f p) (x,c)) :
        Path (gauge f E) p (x,c ^^ f x) := by
      rw [path_gauge]
      change Path E (swapAt f p) (swapAt f (swapAt f (x,c)))
      rw [swap_twice]
      exact r
    have eq := s x _ _ (cvt _ ra) (cvt _ rb)
    cases f x <;> simp_all

def Locally (T U : PredV V) (E : Net V) : Prop :=
  ∀ a b, E a b → (U a.1 → T a.1) ∧ (U b.1 → T b.1)

theorem endpoints {W : Type} {D : Rel W} {S : PredV W} {a b : W}
    (locality : ∀ u v, D u v → S u ∧ S v) (r : Path D a b) :
    a = b ∨ S a ∧ S b := by
  induction r with
  | nil => exact .inl rfl
  | step _ e ih =>
    obtain ⟨hs,ht⟩ := locality _ _ e
    right
    rcases ih with rfl | ⟨hu,_⟩
    · exact ⟨hs,ht⟩
    · exact ⟨hu,ht⟩

theorem Cert.extend (h : Cert E H T) (a : Locally T U E) (b : Locally T U H) :
    Cert E H U where
  trueDeck := h.trueDeck
  codeDeck := h.codeDeck
  proj := by
    intro x y ux uy
    have bound (D : Net V) (d : Locally T U D) (s : Path (plain D) x y) :
        x = y ∨ T x ∧ T y := by
      rcases endpoints (S := fun v => U v → T v)
          (fun _ _ ⟨_,_,e⟩ => d _ _ e) s with eq | ⟨i,j⟩
      · exact .inl eq
      · exact .inr ⟨i ux,j uy⟩
    constructor
    · intro r
      rcases bound E a r with rfl | ⟨tx,ty⟩
      · exact .nil
      · exact (h.proj _ _ tx ty).mp r
    · intro r
      rcases bound H b r with rfl | ⟨tx,ty⟩
      · exact .nil
      · exact (h.proj _ _ tx ty).mpr r
  signs := by
    intro p q up uq s
    constructor
    · intro r
      rcases endpoints (S := fun v : Sheet V => U v.1 → T v.1) a r with rfl | ⟨tx,ty⟩
      · exact .nil
      · exact (h.signs _ _ (tx up) (ty uq) s).mp r
    · intro r
      rcases endpoints (S := fun v : Sheet V => U v.1 → T v.1) b r with rfl | ⟨tx,ty⟩
      · exact .nil
      · exact (h.signs _ _ (tx up) (ty uq) s).mpr r

/-- At least one projected arc for every positive terminal entry. Signed
arcs must agree with true paths only for unambiguous sources. -/
structure Chosen (E H : Net V) (T : PredV V) : Prop where
  trueDeck : Sym E
  codeDeck : Sym H
  proj : ∀ x y, plain H x y ↔ T x ∧ T y ∧ Path (plain E) x y
  correct : ∀ p q, Single E p → H p q → Path E p q

theorem Chosen.cert (h : Chosen E H T) : Cert E H T := by
  have proj (x y : V) (a : T x) (b : T y) : Path (plain E) x y ↔ Path (plain H) x y :=
    ⟨fun r => .edge ((h.proj _ _).mpr ⟨a,b,r⟩),
     fun r => r.expand (fun _ _ e => ((h.proj _ _).mp e).2.2)⟩
  refine ⟨h.trueDeck,h.codeDeck,proj,?_⟩
  intro p q hp hq s
  have sound (v : Sheet V) (r : Path H p v) : Path E p v := by
    induction r with
    | nil => exact .nil
    | step _ e ih => exact ih.trans (h.correct _ _ (s.future ih) e)
  constructor
  · intro r
    obtain ⟨d,u⟩ := h.codeDeck.lift ((proj _ _ hp hq).mp (descend r)) p.2
    have eq := s q.1 d q.2 (sound _ u) r
    rw [eq] at u
    exact u
  · exact sound _

end Reach.Signs
