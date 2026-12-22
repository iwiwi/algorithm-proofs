module
public import Reach.Topology

@[expose] public section

/-! From the two extrema per sheet to a new signed terminal relation.
The input is any certificate, with no requirements on the meanings of
its private nodes. The constructed relation can itself be used for later
substitutions, including at sources of ambiguous parity. -/
namespace Reach.Publish
open Signs Gap Extract

abbrev Range := Option (Nat × Nat)

def Bounds (D : Row) : Range → Prop
  | none => ∀ i, ¬D i
  | some p => Extrema D p.1 p.2

def contains (b : Range) (i : Nat) : Bool :=
  match b with
  | none => false
  | some (l,r) => decide (l ≤ i ∧ i ≤ r)

def touches (a b : Range) : Bool :=
  match b with
  | none => false
  | some (i,_) => contains a i

def choose (a b : Range) (i : Nat) : Bool :=
  if touches a b then contains b i else !contains a i

variable {A B : Row} {a b : Range}

theorem contains_span (h : Bounds A a) (i : Nat) :
    contains a i = true ↔ span A i := by
  cases a with
  | none =>
    refine iff_of_false (by simp [contains]) ?_
    exact fun ⟨x,_,e,_⟩ => h x e
  | some p => simp only [contains,decide_eq_true_eq]; exact (span_extrema h _).symm

theorem detected (ha : Bounds A a) (hb : Bounds B b)
    (d : ∀ i, A i → B i → False) (c : Compatible A B) :
    touches a b = true ↔ ∃ j, span A j ∧ B j := by
  cases b with
  | none =>
    refine iff_of_false (by simp [touches]) ?_
    exact fun ⟨x,_,e⟩ => hb x e
  | some p => exact (contains_span ha _).trans (touch_test d c hb.1).symm

theorem choose_ok (ha : Bounds A a) (hb : Bounds B b)
    (d : ∀ i, A i → B i → False) (c : Compatible A B)
    (i : Nat) (yes : A i ∨ B i) :
    (choose a b i = true ↔ B i) ∧ (choose a b i = false ↔ A i) := by
  have aux : choose a b i = true ↔ takeOne A B i := by
    unfold choose takeOne
    rw [← detected ha hb d c,← contains_span hb,← contains_span ha]
    cases touches a b <;> cases contains a i <;> cases contains b i <;> decide
  obtain ⟨l,r⟩ := select_sheet d c i yes
  refine ⟨aux.trans l,?_⟩
  rw [← r,← aux]
  cases choose a b i <;> decide

variable {V I : Type} {E H : Net V} {T : PredV V}

/-- The list and rank of a terminal on its destination circle. The lists
are indexed by y solely for access to the circle containing y. -/
structure Layout (V : Type) where
  tour : V → Nat → V
  rank : V → Nat
  size : V → Nat
  box : V → V → Bool → Range

structure Valid (d : Layout V) (E H : Net V) (T : PredV V) : Prop where
  term : ∀ y, T y → ∀ j, j < d.size y → T (d.tour y j)
  present : ∀ y, T y → d.rank y < d.size y ∧ d.tour y (d.rank y) = y
  facial : ∀ y, T y → Facial E (fun i => (d.tour y i,false)) (d.size y)
  ranges : ∀ x y, T x → T y → ∀ b,
    Bounds (hits H (x,false) (d.tour y) (d.size y) b) (d.box x y b)

def label (d : Layout V) (x y : V) :=
  choose (d.box x y false) (d.box x y true) (d.rank y)

def publish (d : Layout V) (R : Rel V) : Net V :=
  fun p q => R p.1 q.1 ∧ q.2 = (p.2 ^^ label d p.1 q.1)

theorem symmetry (d : Layout V) (R : Rel V) : Sym (publish d R) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ ⟨e,eq⟩
  refine ⟨e,?_⟩
  change b = (a ^^ label d x y) at eq
  subst b
  change (!(a ^^ label d x y)) = ((!a) ^^ label d x y)
  cases a <;> cases label d x y <;> rfl

theorem projection (d : Layout V) (R : Rel V) : plain (publish d R) = R := by
  funext x y
  apply propext
  exact ⟨fun ⟨_,_,e,_⟩ => e,fun e => ⟨false,false ^^ label d x y,e,rfl⟩⟩

variable {d : Layout V} {R : Rel V} {x y : V}

theorem transport (cert : Cert E H T) (v : Valid d E H T) (u : T x) (w : T y)
    (r : Path (plain E) x y) (s : Single E (x,false)) :
    Path E (x,false) (y,label d x y) := by
  let a := hits H (x,false) (d.tour y) (d.size y) false
  let b := hits H (x,false) (d.tour y) (d.size y) true
  have eq (j : Bool) := true_hits cert u (v.term y w) s j
  have dis : ∀ i, a i → b i → False := by
    unfold a b
    rw [eq,eq]
    intro i z h
    have bad := s _ _ _ z.2 h.2
    contradiction
  have compatible : Compatible a b := by
    unfold a b
    rw [eq,eq,twin_row cert.trueDeck]
    exact one_gap (v.facial y w) _ _
  obtain ⟨ok,pos⟩ := v.present y w
  have hit : a (d.rank y) ∨ b (d.rank y) := by
    obtain ⟨bit,path⟩ := cert.codeDeck.lift ((cert.proj _ _ u w).mp r) false
    cases bit
    · exact .inl ⟨ok,by simpa [pos] using path⟩
    · exact .inr ⟨ok,by simpa [pos] using path⟩
  have pick := choose_ok (v.ranges x y u w false) (v.ranges x y u w true)
    dis compatible _ hit
  have out : hits H (x,false) (d.tour y) (d.size y) (label d x y) (d.rank y) := by
    cases e : label d x y
    · exact pick.2.mp e
    · exact pick.1.mp e
  rw [eq] at out
  have real := out.2
  simpa [pos] using real

def Ordinary (E : Net V) (T : PredV V) (R : Rel V) :=
  ∀ x y, R x y ↔ T x ∧ T y ∧ Path (plain E) x y

theorem chosen (cert : Cert E H T) (v : Valid d E H T) (rows : Ordinary E T R) :
    Chosen E (publish d R) T := by
  refine ⟨cert.trueDeck,symmetry _ _,by rw [projection]; exact rows,?_⟩
  rintro ⟨x,a⟩ ⟨y,b⟩ single ⟨e,eq⟩
  obtain ⟨u,w,r⟩ := (rows x y).mp e
  change b = (a ^^ label d x y) at eq
  subst b
  cases a
  · simpa using transport cert v u w r single
  · have single0 : Single E (x,false) := by
      intro z i j l k
      have both : (!i) = (!j) := single _ _ _ (cert.trueDeck.trace l) (cert.trueDeck.trace k)
      cases i <;> cases j <;> simp_all
    have path := cert.trueDeck.trace (transport cert v u w r single0)
    simpa [Signs.flip] using path

theorem recompress (cert : Cert E H T) (v : Valid d E H T) (rows : Ordinary E T R) :
    Cert E (publish d R) T :=
  (chosen cert v rows).cert

theorem merge {P Q : I → Net V} {A B : I → PredV V} {U : PredV V}
    (c : Cover P (fun i => liftSet (A i)) (liftSet T))
    (e : Cover Q (fun i => liftSet (B i)) (liftSet T))
    (parts : ∀ i, Cert (P i) (Q i) T) (keep : ∀ x, U x → T x)
    (f : V → Bool) (v : Valid d (gauge f (join P)) (gauge f (join Q)) U)
    (rows : Ordinary (gauge f (join P)) U R) :
    Cert (gauge f (join P)) (publish d R) U :=
  recompress (((glue c e parts).restrict keep).rebase f) v rows

end Reach.Publish
