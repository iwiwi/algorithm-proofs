module
public import Reach.SpanningErase

@[expose] public section

/-! Working directly with the branch-set minor promise. The carriers
of the graphs used internally may contain unused labels. -/
namespace Reach.Wagner
variable {V W Z : Type} {G H : Rel V} {u v x y : V} {A B : PredV V}

abbrev onSet (G : Rel V) (A : PredV V) : Rel V := fun u v => A u ∧ A v ∧ G u v
abbrev Within (G : Rel V) (A : PredV V) := Path (onSet G A)
def region (G : Rel V) (A : PredV V) := ∀ x y, A x → A y → Within G A x y
def connected (G : Rel V) (A : PredV V) := (∃ x, A x) ∧ region G A

theorem both.on (b : both G) (P : PredV V) : both (onSet G P) :=
  fun {_ _} h => ⟨h.2.1,h.1,b h.2.2⟩

theorem both.rev (b : both G) (h : Path G x y) : Path G y x := by
  induction h with
  | nil => exact .nil
  | step _ e ih => exact (Path.edge (b e)).trans ih

theorem both.at_right (b : both G) (h : G x y) : endAt G y := ⟨x,b h⟩

theorem last_in (p : Within G A x y) (m : A x) : A y := by
  cases p with
  | nil => exact m
  | step _ t => exact t.2.1

theorem within_mono (p : Within G A x y)
    (sub : ∀ x, A x → B x) (edges : ∀ x y, A x → A y → G x y → H x y) :
    Within H B x y :=
  p.expand (fun a b h => .edge ⟨sub a h.1,sub b h.2.1,edges _ _ h.1 h.2.1 h.2.2⟩)

theorem within_grow (p : Within G A x y) (sub : ∀ x, A x → B x) : Within G B x y :=
  within_mono p sub (fun _ _ _ _ h => h)

theorem walk_forget (p : Within G A x y) : Path G x y := p.expand (fun _ _ h => .edge h.2.2)

theorem linked_region (h : linked G) (b : both G) : region G (endAt G) :=
  fun _ _ l r => (h _ _ l r).expand (fun _ _ t => .edge ⟨⟨_,t⟩,b.at_right t,t⟩)

theorem region_linked (h : region G A) : linked (onSet G A) := by
  intro x y a b
  obtain ⟨_,a,_,_⟩ := a
  obtain ⟨_,b,_,_⟩ := b
  exact h _ _ a b

theorem within_on (p : Within G A x y) (k : ∀ x, A x → B x) :
    Within (onSet G B) A x y :=
  p.expand (fun _ _ t => .edge ⟨t.1,t.2.1,k _ t.1,k _ t.2.1,t.2.2⟩)

theorem pair_connected (b : both G) (h : G x y) : connected G (fun z => z = x ∨ z = y) := by
  refine ⟨⟨x,.inl rfl⟩,?_⟩
  rintro _ _ (rfl|rfl) (rfl|rfl)
  · exact .nil
  · exact .edge ⟨.inl rfl,.inr rfl,h⟩
  · exact .edge ⟨.inr rfl,.inl rfl,b h⟩
  exact .nil

theorem singleton (G : Rel V) (x : V) : connected G (fun y => y = x) :=
  ⟨⟨_,rfl⟩,by rintro _ _ rfl rfl; exact .nil⟩

def Touch (G : Rel V) (A B : PredV V) := ∃ x y, A x ∧ B y ∧ G x y

theorem Touch.rev (t : Touch G A B) (b : both G) : Touch G B A := by
  obtain ⟨x,y,m,n,e⟩ := t
  exact ⟨_,_,n,m,b e⟩

theorem join_region (b : both G) (c : region G A) (d : region G B)
    (t : Touch G A B) : region G (fun x => A x ∨ B x) := by
  obtain ⟨x,y,i,j,e⟩ := t
  let P := fun x => A x ∨ B x
  have l (v) (m : P v) : Within G P v x := by
    rcases m with m|m
    · exact within_grow (c _ _ m i) fun _ h => .inl h
    exact (within_grow (B:=P) (d _ _ m j) fun _ h => .inr h).step ⟨.inr j,.inl i,b e⟩
  exact fun u v a k => (l u a).trans ((b.on P).rev (l v k))

def minor (F : Rel W) (G : Rel V) :=
  ∃ b : W → PredV V, (∀ i, connected G (b i)) ∧
    (∀ i j x, b i x → b j x → i = j) ∧ ∀ i j, F i j → Touch G (b i) (b j)

abbrev K5 : Rel (Fin 5) := fun i j => i ≠ j
abbrev K33 : Rel (Fin 6) :=
  fun i j => (i.val < 3 ∧ 3 ≤ j.val) ∨ (j.val < 3 ∧ 3 ≤ i.val)
def allowed (G : Rel V) := ¬minor K5 G ∧ ¬minor K33 G

theorem minor_in {F : Rel W} (sub : ∀ x y, G x y → H x y) (h : minor F G) : minor F H := by
  obtain ⟨f,a,b,e⟩ := h
  refine ⟨f,fun i => ⟨(a i).1,fun u v x y =>
    within_mono ((a i).2 u v x y) (fun _ => id) (fun a b _ _ t => sub a b t)⟩,b,?_⟩
  intro i j t
  obtain ⟨u,v,p,q,w⟩ := e i j t
  exact ⟨u,v,p,q,sub _ _ w⟩

theorem allowed.sub (a : allowed G) (f : ∀ x y, H x y → G x y) : allowed H :=
  ⟨fun z => a.1 (minor_in f z),fun z => a.2 (minor_in f z)⟩

theorem minor_trans {F : Rel Z} {D : Rel W} (a : minor F D) (b : minor D G) : minor F G := by
  obtain ⟨f,c,t,e⟩ := a
  obtain ⟨k,d,u,g⟩ := b
  let M := fun i x => ∃ w, f i w ∧ k w x
  refine ⟨M,?_,?_,?_⟩
  · intro i
    obtain ⟨w,r⟩ := (c i).1
    obtain ⟨x,m⟩ := (d w).1
    refine ⟨⟨x,w,r,m⟩,?_⟩
    rintro p q ⟨l,z,s⟩ ⟨j,y,o⟩
    have v := (c i).2 l j z y
    have w (r : W) (a : f i r) (x y) (j : k r x) (h : k r y) :
        Within G (M i) x y :=
      within_grow ((d r).2 _ _ j h) fun _ b => ⟨r,a,b⟩
    suffices ∀ j, Within D (f i) l j → ∀ q, k j q → Within G (M i) p q from this j v q o
    intro j walk
    induction walk with
    | nil => exact fun q => w l z p q s
    | @step a b _ m ih =>
      intro q kq
      obtain ⟨x,y,ax,by',edge⟩ := g a b m.2.2
      exact ((ih _ ax).step ⟨⟨a,m.1,ax⟩,⟨b,m.2.1,by'⟩,edge⟩).trans (w _ m.2.1 _ _ by' kq)
  · rintro i j x ⟨p,a,h⟩ ⟨q,r,s⟩
    obtain rfl := u _ _ _ h s
    exact t _ _ _ a r
  intro i j z
  obtain ⟨p,q,v,w,k⟩ := e i j z
  obtain ⟨x,y,l,r,s⟩ := g p q k
  exact ⟨x,y,⟨p,v,l⟩,⟨q,w,r⟩,s⟩

theorem allowed.minor_closed {D : Rel W} (a : allowed G) (h : minor D G) : allowed D :=
  ⟨fun t => a.1 (minor_trans t h),fun t => a.2 (minor_trans t h)⟩

def ground {n : Nat} (X : Model.Graph n) : Rel (Fin n) :=
  fun x y => x ≠ y ∧ Model.undirected X x y

theorem ground_both {n : Nat} (X : Model.Graph n) : both (ground X) :=
  fun {_ _} a => ⟨a.1.symm,a.2.symm⟩

theorem ground_clean {n : Nat} (X : Model.Graph n) : clean (ground X) :=
  fun _ h => h.1 rfl

theorem ground_allowed {n : Nat} {X : Model.Graph n} (a : Model.planar X) : allowed (ground X) :=
  allowed.sub (G:=Model.undirected X) a (fun _ _ t => t.2)

end Reach.Wagner
