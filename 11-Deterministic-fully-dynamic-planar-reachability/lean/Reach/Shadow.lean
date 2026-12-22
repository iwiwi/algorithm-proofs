module
public import Reach.MinorBranch

@[expose] public section

/-! Minor models on the live labels only. The two forbidden graphs
have no isolated labels, so they lift through these models. -/
namespace Reach.Wagner
variable {V W Z : Type} {G H : Rel V} {D : Rel W} {u v : V}

def rooted (F : Rel Z) := ∀ z, endAt F z

theorem rooted_five : rooted K5 := by
  intro x
  by_cases h : x = 0
  · subst x; exact ⟨1,by decide⟩
  exact ⟨0,h⟩

theorem rooted_bi : rooted K33 := by
  intro x
  by_cases h : x.val < 3
  · exact ⟨4,.inl ⟨h,by decide⟩⟩
  exact ⟨0,.inr ⟨by decide,Nat.le_of_not_gt h⟩⟩

structure Shadow (D : Rel W) (G : Rel V) (k : W → PredV V) : Prop where
  joins : ∀ i j, D i j → Touch G (k i) (k j)
  area : ∀ i, region G (k i)
  disjoint : ∀ i j x, k i x → k j x → i = j

theorem Shadow.pull {F : Rel Z} {k : W → PredV V} (a : Shadow D G k)
    (h : rooted F) (u : minor F D) : minor F G := by
  obtain ⟨f,c,t,e⟩ := u
  let M := fun i x => ∃ w, f i w ∧ k w x
  refine ⟨M,?_,?_,?_⟩
  · intro i
    obtain ⟨j,m⟩ := h i
    obtain ⟨b,l,r,_,s⟩ := e i j m
    obtain ⟨x,_,o,_,_⟩ := a.joins _ _ s
    refine ⟨⟨x,b,r,o⟩,?_⟩
    rintro p q ⟨l,z,s⟩ ⟨j,y,o⟩
    have v := (c i).2 l j z y
    have w (r : W) (u : f i r) (x y) (j : k r x) (h : k r y) :
        Within G (M i) x y :=
      within_grow (a.area r _ _ j h) fun _ b => ⟨r,u,b⟩
    suffices ∀ j, Within D (f i) l j → ∀ q, k j q → Within G (M i) p q from this j v q o
    intro j walk
    induction walk with
    | nil => exact fun q => w l z p q s
    | @step d b _ m ih =>
      intro q kq
      obtain ⟨x,y,ax,by',edge⟩ := a.joins d b m.2.2
      exact ((ih _ ax).step ⟨⟨d,m.1,ax⟩,⟨b,m.2.1,by'⟩,edge⟩).trans (w _ m.2.1 _ _ by' kq)
  · rintro i j x ⟨p,u,h⟩ ⟨q,r,s⟩
    obtain rfl := a.disjoint _ _ _ h s
    exact t _ _ _ u r
  intro i j z
  obtain ⟨p,q,v,w,b⟩ := e i j z
  obtain ⟨x,y,l,r,s⟩ := a.joins p q b
  exact ⟨x,y,⟨p,v,l⟩,⟨q,w,r⟩,s⟩

theorem Shadow.allowed_for {k : W → PredV V} (a : Shadow D G k) (h : allowed G) :
    allowed D :=
  ⟨fun t => h.1 (a.pull rooted_five t),fun t => h.2 (a.pull rooted_bi t)⟩

def contract (G : Rel V) (a b : V) : Rel V :=
  fun x y => x ≠ y ∧ x ≠ b ∧ y ≠ b ∧
    (G x y ∨ (x = a ∧ G b y) ∨ (y = a ∧ G x b))

def bucket (a b x z : V) := x ≠ b ∧ (z = x ∨ (x = a ∧ z = b))

theorem contract_sym (sym : both G) (a b : V) : both (contract G a b) := by
  rintro x y ⟨n,p,q,h|⟨l,h⟩|⟨l,h⟩⟩
  · exact ⟨n.symm,q,p,.inl (sym h)⟩
  · exact ⟨n.symm,q,p,.inr (.inr ⟨l,sym h⟩)⟩
  exact ⟨n.symm,q,p,.inr (.inl ⟨l,sym h⟩)⟩

theorem contract_clean (G : Rel V) (a b : V) : clean (contract G a b) :=
  fun _ e => e.1 rfl

theorem contracted (h : G u v) (sym : both G) :
    Shadow (contract G u v) G (bucket u v) := by
  constructor
  · rintro x y ⟨_,p,q,h|⟨l,h⟩|⟨l,h⟩⟩
    · exact ⟨x,y,⟨p,.inl rfl⟩,⟨q,.inl rfl⟩,h⟩
    · exact ⟨v,y,⟨p,.inr ⟨l,rfl⟩⟩,⟨q,.inl rfl⟩,h⟩
    exact ⟨x,v,⟨p,.inl rfl⟩,⟨q,.inr ⟨l,rfl⟩⟩,h⟩
  · intro i x y t r
    have n := t.1
    by_cases e : i = u
    · subst i
      have eq : bucket u v u = (fun z => z = u ∨ z = v) := by funext z; simp [bucket,n]
      rw [eq] at t r ⊢
      exact (pair_connected sym h).2 _ _ t r
    simp [bucket,e,n] at t r
    rw [t,r]; exact .nil
  intro i j x p q
  unfold bucket at *
  grind

theorem contract_allowed (sym : both G) (p : allowed G) (h : G u v) :
    allowed (contract G u v) := (contracted h sym).allowed_for p

end Reach.Wagner
