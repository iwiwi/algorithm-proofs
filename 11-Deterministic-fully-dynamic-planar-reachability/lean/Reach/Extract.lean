module
public import Reach.Gauge
public import Reach.Gap

@[expose] public section

/-! Recovering rows via extrema. Planarity is localized to noncrossing of
ordered fans on the cover and intersection with an odd walk. -/
namespace Reach.Extract
open Gap Signs

def span (D : Row) (i : Nat) : Prop :=
  ∃ a b, D a ∧ D b ∧ a ≤ i ∧ i ≤ b

def Extrema (D : Row) (l r : Nat) : Prop :=
  D l ∧ D r ∧ ∀ i, D i → l ≤ i ∧ i ≤ r

theorem span_point {D : Row} {i : Nat} (h : D i) : span D i :=
  ⟨i,i,h,h,Nat.le_refl _,Nat.le_refl _⟩

theorem span_extrema {D : Row} {l r : Nat} (h : Extrema D l r) (i : Nat) :
    span D i ↔ l ≤ i ∧ i ≤ r := by
  constructor
  · rintro ⟨a,b,ha,hb,ai,ib⟩
    exact ⟨Nat.le_trans (h.2.2 a ha).1 ai,Nat.le_trans ib (h.2.2 b hb).2⟩
  · exact fun ⟨a,b⟩ => ⟨l,r,h.1,h.2.1,a,b⟩

variable {A B : Row}

/-- If the second color meets the span of the first, the whole second
color lies strictly between the witnessing endpoints. -/
theorem nested (d : ∀ i, A i → B i → False) (c : Compatible A B)
    {x y z : Nat} (hx : A x) (hz : A z) (xy : x ≤ y) (yz : y ≤ z)
    (hy : B y) (w : Nat) (hw : B w) : x < w ∧ w < z := by
  have f : x ≠ y := fun e => d y (e ▸ hx) hy
  have g : y ≠ z := fun e => d y (e.symm ▸ hz) hy
  have j : w ≠ x := fun e => d x hx (e ▸ hw)
  have k : w ≠ z := fun e => d z hz (e ▸ hw)
  have ny : ¬A y := fun t => d y t hy
  have nw : ¬A w := fun t => d w t hw
  constructor
  · by_cases a : w < x
    · exact False.elim (c x w z y (.inr ⟨a,by omega,by omega⟩) hx hw nw hz hy ny)
    · omega
  · by_cases a : z < w
    · exact False.elim (c x y z w (.inl ⟨by omega,by omega,a⟩) hx hy ny hz hw nw)
    · omega

theorem inside_clear (d : ∀ i, A i → B i → False) (c : Compatible A B)
    (touch : ∃ i, span A i ∧ B i) (j : Nat) (aj : A j) : ¬span B j := by
  obtain ⟨i,⟨x,z,hx,hz,xi,iz⟩,hi⟩ := touch
  rintro ⟨v,w,bv,bw,vj,jw⟩
  have xv := (nested d c hx hz xi iz hi v bv).1
  have vne : v ≠ j := fun e => d j aj (e ▸ bv)
  have wne : w ≠ j := fun e => d j aj (e ▸ bw)
  exact c x v j w (.inl ⟨xv,by omega,by omega⟩) hx bv (fun t => d v t bv)
      aj bw (fun t => d w t bw)

/-- The touch test can use *any* known point of B, such as its minimum. -/
theorem touch_test (d : ∀ i, A i → B i → False) (c : Compatible A B)
    {b : Nat} (hb : B b) :
    (∃ i, span A i ∧ B i) ↔ span A b := by
  constructor
  · rintro ⟨i,⟨x,z,hx,hz,xi,iz⟩,hi⟩
    obtain ⟨l,r⟩ := nested d c hx hz xi iz hi b hb
    exact ⟨x,z,hx,hz,Nat.le_of_lt l,Nat.le_of_lt r⟩
  · exact fun t => ⟨b,t,hb⟩

def takeOne (A B : Row) (i : Nat) :=
  ((∃ j, span A j ∧ B j) ∧ span B i) ∨
  (¬(∃ j, span A j ∧ B j) ∧ ¬span A i)

theorem select_sheet (d : ∀ i, A i → B i → False) (c : Compatible A B)
    (i : Nat) (hit : A i ∨ B i) :
    (takeOne A B i ↔ B i) ∧ (¬takeOne A B i ↔ A i) := by
  rcases hit with a | b
  · have n : ¬takeOne A B i := by
      rintro (⟨k,t⟩|⟨_,t⟩)
      · exact inside_clear d c k i a t
      · exact t (span_point a)
    exact ⟨iff_of_false n (d _ a),iff_of_true n a⟩
  · have y : takeOne A B i := by
      by_cases k : ∃ j, span A j ∧ B j
      · exact .inl ⟨k,span_point b⟩
      · exact .inr ⟨k,fun s => k ⟨i,s,b⟩⟩
    exact ⟨iff_of_true y b,iff_of_false (fun h => h y) (fun h => d _ h b)⟩

variable {V : Type} {E H : Net V} {T : PredV V}
    {p : Sheet V} {z : Nat → V} {n : Nat}

def hits (E : Net V) (p : Sheet V) (z : Nat → V) (n : Nat) (b : Bool) : Row :=
  signature E (fun i => (z i,b)) n p

theorem twin_row (deck : Sym E) (p : Sheet V) (z : Nat → V) (n : Nat) :
    hits E p z n true = hits E (flip p) z n false := by
  funext i
  apply propext
  constructor
  · exact fun ⟨a,r⟩ => ⟨a,deck.trace r⟩
  · rintro ⟨a,r⟩
    have h := deck.trace r
    rw [Signs.flip_flip] at h
    exact ⟨a,h⟩

theorem true_hits (cert : Cert E H T) (hp : T p.1)
    (terms : ∀ i, i < n → T (z i)) (single : Single E p) (b : Bool) :
    hits H p z n b = hits E p z n b := by
  funext i
  apply propext
  constructor
  · exact fun ⟨l,r⟩ => ⟨l,(cert.signs p (z i,b) hp (terms _ l) single).mpr r⟩
  · exact fun ⟨l,r⟩ => ⟨l,(cert.signs p (z i,b) hp (terms _ l) single).mp r⟩

/-- Export using two extrema per sheet. Here `face` concerns either one
lift of an ordinary boundary or one half-tour of a doubled boundary. -/
theorem export_sign (cert : Cert E H T) (hp : T p.1)
    (terms : ∀ i, i < n → T (z i)) (single : Single E p)
    (face : Facial E (fun i => (z i,false)) n)
    {i : Nat} (hi : i < n) (hit : Path (plain E) p.1 (z i)) :
    let take := takeOne (hits H p z n false) (hits H p z n true) i
    (take ↔ Path E p (z i,true)) ∧ (¬take ↔ Path E p (z i,false)) := by
  dsimp only
  rw [true_hits cert hp terms single, true_hits cert hp terms single]
  have d : ∀ j, hits E p z n false j → hits E p z n true j → False := by
    intro j a b
    have eq := single _ _ _ a.2 b.2
    contradiction
  have c : Compatible (hits E p z n false) (hits E p z n true) := by
    rw [twin_row cert.trueDeck]
    exact one_gap face _ _
  have both : hits E p z n false i ∨ hits E p z n true i := by
    obtain ⟨b,r⟩ := cert.trueDeck.lift hit p.2
    cases b
    · exact .inl ⟨hi,r⟩
    · exact .inr ⟨hi,r⟩
  have k := select_sheet d c i both
  simpa only [hits,signature,hi,true_and] using k

def half (E : Net V) (p : Sheet V) (z : Nat → V) (n : Nat) (d : Bool) : Row :=
  fun i => i < 2*n ∧
    (if i < n then Path E p (z i,d) else Path E p (z (i-n),!d))

def consecutive (E : Net V) (p : Sheet V) (z : Nat → V) (n : Nat) : Prop :=
  ∀ d, Compatible (half E p z n d) (fun i => i < 2*n)

/-- The second copy of the first endpoint is a known miss. -/
theorem no_wrap (single : Single E p) (c : consecutive E p z n) {i : Nat}
    (hi : i < n) {d : Bool} (s : span (hits E p z n d) i) :
    Path E p (z i,d) := by
  obtain ⟨a,b,⟨an,ar⟩,⟨bn,br⟩,ai,ib⟩ := s
  by_cases e : a = i
  · subst a
    exact ar
  by_cases f : b = i
  · subst b
    exact br
  by_cases hit : Path E p (z i,d)
  · exact hit
  have first : half E p z n d a := ⟨by omega, by rw [ite_eq_left an]; exact ar⟩
  have last : half E p z n d b := ⟨by omega, by rw [ite_eq_left bn]; exact br⟩
  have miss : ¬half E p z n d i := fun h => hit (by simpa [hi] using h.2)
  have twin : ¬half E p z n d (n+a) := by
    rintro ⟨_,r⟩
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left] at r
    have bad := single _ _ _ ar r
    cases d <;> contradiction
  exact False.elim (c d a i b (n+a) (.inl ⟨by omega,by omega,by omega⟩)
    first (by omega) miss last (by omega) twin)

theorem extract_cross (cert : Cert E H T) (hp : T p.1)
    (terms : ∀ i, i < n → T (z i))
    (regular : Single E p → consecutive E p z n)
    (saturate : ¬ Single E p → ∀ i, i < n → Path (plain E) p.1 (z i))
    {i : Nat} (hi : i < n) :
    Path (plain E) p.1 (z i) ↔ ∃ d, span (hits H p z n d) i := by
  constructor
  · intro r
    obtain ⟨d,h⟩ := cert.codeDeck.lift ((cert.proj _ _ hp (terms _ hi)).mp r) p.2
    exact ⟨d,span_point ⟨hi,h⟩⟩
  · rintro ⟨d,s⟩
    by_cases single : Single E p
    · rw [true_hits cert hp terms single] at s
      exact descend (no_wrap single (regular single) hi s)
    · exact saturate single i hi

end Reach.Extract
