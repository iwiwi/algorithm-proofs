module
public import Reach.Core

@[expose] public section

/-! A two-sheet representation of a terminal relation. A certificate may
give arbitrary sheet choices at ambiguous sources. All statements here
concern walks, including walks that use the same piece repeatedly. -/
namespace Reach.Signs

abbrev Sheet (V : Type) := V × Bool
abbrev Net (V : Type) := Rel (Sheet V)

variable {V I : Type}

def flip (p : Sheet V) : Sheet V := (p.1, !p.2)
def liftSet (T : PredV V) : PredV (Sheet V) := fun p => T p.1
def Sym (E : Net V) : Prop := ∀ p q, E p q → E (flip p) (flip q)
def plain (E : Net V) : Rel V := fun x y => ∃ a b, E (x,a) (y,b)

def Single (E : Net V) (p : Sheet V) : Prop :=
  ∀ x a b, Path E p (x,a) → Path E p (x,b) → a = b

structure Cert (E H : Net V) (T : PredV V) : Prop where
  trueDeck : Sym E
  codeDeck : Sym H
  proj : ∀ x y, T x → T y → (Path (plain E) x y ↔ Path (plain H) x y)
  signs : ∀ p q, T p.1 → T q.1 → Single E p → (Path E p q ↔ Path H p q)

variable {E H : Net V} {T : PredV V} {x y : V} {p q : Sheet V}

theorem flip_flip (p : Sheet V) : flip (flip p) = p := by simp [flip]

theorem Sym.trace (h : Sym E) (r : Path E p q) :
    Path E (flip p) (flip q) := by
  induction r with
  | nil => exact .nil
  | step _ a ih => exact ih.step (h _ _ a)

theorem descend (r : Path E p q) : Path (plain E) p.1 q.1 := by
  induction r with
  | nil => exact .nil
  | @step u v _ e ih => exact ih.step ⟨u.2,v.2,e⟩

theorem Sym.lift (h : Sym E) (r : Path (plain E) x y) (a : Bool) :
    ∃ b, Path E (x,a) (y,b) := by
  induction r with
  | nil => exact ⟨a,.nil⟩
  | @step u v _ e ih =>
    obtain ⟨b, path⟩ := ih
    obtain ⟨c,d,e⟩ := e
    by_cases same : b = c
    · subst c
      exact ⟨d,path.step e⟩
    · have alt : b = (!c) := by cases b <;> cases c <;> simp_all
      subst b
      exact ⟨!d,path.step (h _ _ e)⟩

theorem Sym.plain_iff (h : Sym E) (x y : V) (a : Bool) :
    Path (plain E) x y ↔ ∃ b, Path E (x,a) (y,b) :=
  ⟨fun r => h.lift r a, fun ⟨_,p⟩ => descend p⟩

theorem Single.future (h : Single E p) (r : Path E p q) : Single E q :=
  fun x a b s t => h x a b (r.trans s) (r.trans t)

theorem Single.subgraph (h : Single E p) (sub : ∀ u v, H u v → E u v) :
    Single H p := fun x a b r s =>
  h x a b (r.expand (fun u v e => .edge (sub u v e)))
          (s.expand (fun u v e => .edge (sub u v e)))

theorem Single.disjoint (h : Single E p) (deck : Sym E)
    (a : Path E p q) (b : Path E (flip p) q) : False := by
  have c := deck.trace b
  rw [flip_flip] at c
  have bad := h _ _ _ a c
  cases q with
  | mk x j => cases j <;> simp at bad

/-- A consistent assignment on the reachable vertices characterizes
unambiguous sources. Consistency of an edge has a direction-free equality. -/
def Coloring (E : Net V) (p : Sheet V) (f : V → Bool) : Prop :=
  f p.1 = p.2 ∧ ∀ u v, Path (plain E) p.1 u.1 → E u v → (f u.1 = u.2 ↔ f v.1 = v.2)

theorem single_iff_coloring (deck : Sym E) (p : Sheet V) :
    Single E p ↔ ∃ f, Coloring E p f := by
  classical
  constructor
  · intro h
    let f := fun x => if Path E p (x,true) then true else false
    have label (x : V) (b : Bool) : Path E p (x,b) → f x = b := by
      intro r
      unfold f
      split
      · rename_i a
        exact h x _ _ a r
      · rename_i a
        cases b
        · rfl
        · exact False.elim (a r)
    refine ⟨f, label _ _ .nil, ?_⟩
    rintro ⟨x,a⟩ ⟨y,b⟩ path e
    obtain ⟨d,r⟩ := deck.lift path p.2
    have hx := label _ _ r
    change f x = a ↔ f y = b
    by_cases eq : d = a
    · rw [eq] at r hx
      exact iff_of_true hx (label _ _ (r.step e))
    · have da : d = (!a) := by cases a <;> cases d <;> simp_all
      rw [da] at r hx
      have hy : f y = (!b) := label _ _ (r.step (deck _ _ e))
      rw [hx,hy]
      cases a <;> cases b <;> decide
  · rintro ⟨f,start,step⟩
    have aux (q : Sheet V) (r : Path E p q) : f q.1 = q.2 := by
      induction r with
      | nil => exact start
      | step r e ih => exact (step _ _ (descend r) e).mp ih
    exact fun x a b r s => (aux _ r).symm.trans (aux _ s)

theorem Cert.identical (h : Sym E) (T : PredV V) : Cert E E T :=
  ⟨h,h,fun _ _ _ _ => Iff.rfl,fun _ _ _ _ _ => Iff.rfl⟩

theorem Cert.restrict (h : Cert E H T) {U : PredV V} (sub : ∀ x, U x → T x) :
    Cert E H U :=
  ⟨h.trueDeck,h.codeDeck, fun x y a b => h.proj x y (sub _ a) (sub _ b),
   fun x y a b => h.signs x y (sub _ a) (sub _ b)⟩

/- Composition for a physical union and a union of signed certificates. -/
variable {P Q : I → Net V} {A B : I → PredV V}

theorem join_deck (h : ∀ i, Sym (P i)) : Sym (join P) := by
  rintro a b ⟨i,e⟩
  exact ⟨i,h i _ _ e⟩

theorem plain_join (P : I → Net V) :
    plain (join P) = join (fun i => plain (P i)) := by
  funext x y
  apply propext
  exact ⟨fun ⟨a,b,i,e⟩ => ⟨i,a,b,e⟩, fun ⟨i,a,b,e⟩ => ⟨a,b,i,e⟩⟩

theorem plain_cover (c : Cover P (fun i => liftSet (A i)) (liftSet T)) :
    Cover (fun i => plain (P i)) A T where
  supported := by
    rintro i x y ⟨a,b,e⟩
    exact c.supported i (x,a) (y,b) e
  separated := fun i j x a b => c.separated i j (x,false) a b

theorem extend_signs (c : Cover P (fun i => liftSet (A i)) (liftSet T))
    (d : Cover Q (fun i => liftSet (B i)) (liftSet T))
    (parts : ∀ i, Cert (P i) (Q i) T)
    (hp : T p.1) (hq : T q.1) (single : Single (join P) p) :
    Path (join P) p q ↔ Path (join Q) p q := by
  have valid (i : I) (v : Sheet V) (r : Path (join P) p v) : Single (P i) v :=
    (single.future r).subgraph (fun _ _ e => ⟨i,e⟩)
  constructor
  · intro path
    have comp := (c.compress hp hq).mp path
    suffices ∀ v, Path (join (fun i => clip (P i) (liftSet T))) p v →
        Path (join P) p v ∧ Path (join Q) p v from (this _ comp).2
    intro v t
    induction t with
    | nil => exact ⟨.nil,.nil⟩
    | @step a b _ e ih =>
      obtain ⟨i,ha,hb,r⟩ := e
      have s := ((parts i).signs a b ha hb (valid i a ih.1)).mp r
      exact ⟨ih.1.trans (r.expand (fun _ _ l => .edge ⟨i,l⟩)),
             ih.2.trans (s.expand (fun _ _ l => .edge ⟨i,l⟩))⟩
  · intro path
    have comp := (d.compress hp hq).mp path
    suffices ∀ v, Path (join (fun i => clip (Q i) (liftSet T))) p v →
        Path (join P) p v from this _ comp
    intro v t
    induction t with
    | nil => exact .nil
    | @step a b _ e ih =>
      obtain ⟨i,ha,hb,r⟩ := e
      have s := ((parts i).signs a b ha hb (valid i a ih)).mpr r
      exact ih.trans (s.expand (fun _ _ l => .edge ⟨i,l⟩))

theorem glue (c : Cover P (fun i => liftSet (A i)) (liftSet T))
    (d : Cover Q (fun i => liftSet (B i)) (liftSet T))
    (parts : ∀ i, Cert (P i) (Q i) T) :
    Cert (join P) (join Q) T where
  trueDeck := join_deck (fun i => (parts i).trueDeck)
  codeDeck := join_deck (fun i => (parts i).codeDeck)
  proj := by
    intro x y a b
    rw [plain_join,plain_join]
    exact (plain_cover c).replace (plain_cover d) (fun i => (parts i).proj) a b
  signs := fun _ _ => extend_signs c d parts

end Reach.Signs
