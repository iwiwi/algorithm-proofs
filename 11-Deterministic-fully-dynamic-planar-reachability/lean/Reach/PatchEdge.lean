module
public import Reach.Shore

@[expose] public section

/-! Each side receives a clique on the separator. For a separating
pair, a connected set on the opposite side realizes the virtual
edge as a minor, using no labels from the interior of this side. -/
namespace Reach.Wagner
variable {V : Type} {G : Rel V} {A B S P : PredV V} {x y a b : V}

def side (G : Rel V) (S A : PredV V) : Rel V :=
  onSet (fun x y => G x y ∨ (x ≠ y ∧ S x ∧ S y)) (fun x => A x ∨ S x)

theorem side_sym (s : both G) (S A : PredV V) : both (side G S A) := by
  rintro x y ⟨i,j,t|⟨n,u,v⟩⟩
  · exact ⟨j,i,.inl (s t)⟩
  exact ⟨j,i,.inr ⟨n.symm,v,u⟩⟩

theorem side_clean (c : clean G) (S A : PredV V) : clean (side G S A) :=
  fun _ h => h.2.2.elim (c _) (fun e => e.1 rfl)

theorem side_edge (q : S a) (l : S b) (n : a ≠ b) (G : Rel V) (A : PredV V) :
    side G S A a b := ⟨.inr q,.inr l,.inr ⟨n,q,l⟩⟩

theorem side_upper (q : Shore G S A) (alive : ∀ z, S z → endAt G z)
    (u) (m : endAt (side G S A) u) : endAt G u ∧ (A u ∨ S u) := by
  obtain ⟨v,h,_,_⟩ := m
  exact ⟨h.elim (fun l => (q.sub _ l).1) (alive _),h⟩

theorem side_linked (s : both G) (k : S a) (r : arms G A a) : linked (side G S A) := by
  have join (x) (u : endAt (side G S A) x) : Path (side G S A) x a := by
    obtain ⟨_,h,_,_⟩ := u
    rcases h with w|w
    · obtain ⟨y,t,p,e⟩ := r x w
      have v : Path (side G S A) x y :=
        p.expand fun _ _ e => .edge ⟨.inl e.1,.inl e.2.1,.inl e.2.2⟩
      exact v.step ⟨.inl t,.inr k,.inl e⟩
    by_cases j : x = a
    · rw [j]; exact .nil
    exact .edge (side_edge w k j G A)
  exact fun x y h l => (join x h).trans ((side_sym s _ _).rev (join y l))

theorem side_active (q : Shore G S A) (s : both G) (k : S a) (r : arms G A a) :
    endAt (side G S A) a := by
  obtain ⟨x,h⟩ := q.populated
  obtain ⟨y,t,_,e⟩ := r x h
  exact ⟨y,.inr k,.inl t,.inl (s e)⟩

theorem sides_common (m : endAt (side G S A) x)
    (n : endAt (side G S (other G S A)) x) : S x := by
  obtain ⟨_,p,_,_⟩ := m
  obtain ⟨_,q,_,_⟩ := n
  rcases q with q|q
  · exact p.resolve_left q.2
  exact q

theorem side_split (q : Shore G S A) (s : both G) (c : clean G) (l : linked G)
    (alive : ∀ z, S z → endAt G z) : Split G (side G S A) (side G S (other G S A)) := by
  refine ⟨s,c,l,fun x h => (side_upper q alive x h).1,
    fun x h => (side_upper (q.reverse s) alive x h).1,?_⟩
  intro x y e
  by_cases i : A x
  · exact .inl ⟨.inl i,(Classical.em (A y)).imp id (q.exit _ _ i e),.inl e⟩
  by_cases j : A y
  · exact .inl ⟨.inr (q.exit _ _ j (s e) i),.inl j,.inl e⟩
  have w (z) (u : endAt G z) (v : ¬A z) : other G S A z ∨ S z :=
    (Classical.em (S z)).symm.imp (fun n => ⟨⟨u,n⟩,v⟩) id
  exact .inr ⟨w x ⟨_,e⟩ i,w y (s.at_right e) j,.inl e⟩

theorem side_one_allowed (h : allowed G) (a : V) (A : PredV V) :
    allowed (side G (one a) A) := by
  apply h.sub
  rintro x y ⟨_,_,t|⟨n,i,j⟩⟩
  · exact t
  exact (n (i.trans j.symm)).elim

def patch (G : Rel V) (A : PredV V) (a b : V) := side G (two a b) A

def occupy (A D : PredV V) (a b i v : V) :=
  ((A i ∨ two a b i) ∧ v = i) ∨ (i = a ∧ D v)

theorem patch_model {D : PredV V} (sep : ∀ v, D v → ¬(A v ∨ two a b v))
    (s : both G) (r : region G D) (u : Touch G (one a) D) (v : Touch G D (one b)) :
    Shadow (patch G A a b) G (occupy A D a b) := by
  have own {z} (h : A z ∨ two a b z) : occupy A D a b z z := .inl ⟨h,rfl⟩
  constructor
  · intro i j e
    have new : Touch G (occupy A D a b a) (occupy A D a b b) := by
      obtain ⟨x,y,t,k,e⟩ := v
      exact ⟨x,y,.inr ⟨rfl,t⟩,.inl ⟨.inr (.inr rfl),k⟩,e⟩
    rcases e.2.2 with t|⟨n,l,m⟩
    · exact ⟨_,_,own e.1,own e.2.1,t⟩
    unfold two at l m
    rcases l with rfl|rfl <;> rcases m with rfl|rfl
    · exact (n rfl).elim
    · exact new
    · exact new.rev s
    exact (n rfl).elim
  · intro i
    by_cases e : i = a
    · subst i
      have eq : occupy A D a b a = (fun x => one a x ∨ D x) := by
        funext z; simp [occupy,one,two]
      rw [eq]
      exact join_region s (singleton G a).2 r u
    rintro x y h k
    simp [occupy,e] at h k
    rw [h.2,k.2]; exact .nil
  intro i j x p q
  rcases p with ⟨u,rfl⟩|⟨e,h⟩ <;> rcases q with ⟨w,t⟩|⟨l,m⟩
  · exact t
  · exact (sep _ m u).elim
  · exact (sep _ h (t.symm ▸ w)).elim
  exact e.trans l.symm

theorem patch_allowed (cut : Shore G (two a b) A) (s : both G)
    (c : robust G) (h : allowed G) : allowed (patch G A a b) := by
  let B := other G (two a b) A
  obtain ⟨z,m⟩ := cut.far
  obtain ⟨l,r,_⟩ := double_arms (cut.reverse s) c
  obtain ⟨u,i,t,e⟩ := l z m
  obtain ⟨v,j,k,f⟩ := r z m
  let D := isle G B z
  have off (x) (y : D x) : ¬(A x ∨ two a b x) := fun w => w.elim y.1.2 y.1.1.2
  exact (patch_model off s (isle_region s B z) ⟨a,u,rfl,⟨i,t⟩,s e⟩
    ⟨v,b,⟨j,k⟩,rfl,f⟩).allowed_for h

end Reach.Wagner
