module
public import Reach.GlueSides

@[expose] public section

/-! Vertex separation on the used labels. An exit from either
side must hit one of the removed vertices. -/
namespace Reach.Wagner
variable {V : Type} {G H : Rel V} {P Q A B S T : PredV V} {x y z a b : V}

def leftOver (G : Rel V) (S : PredV V) := fun x => endAt G x ∧ ¬S x
def united (G : Rel V) (S : PredV V) := region G (leftOver G S)
def other (G : Rel V) (S A : PredV V) := fun x => leftOver G S x ∧ ¬ A x

def isle (G : Rel V) (P : PredV V) (x y : V) := P y ∧ Within G P x y

theorem isle_stays (k : P x) : isle G P x x := ⟨k,.nil⟩

theorem isle_walk (p : isle G P x y) : Within G (isle G P x) x y := by
  obtain ⟨_,h⟩ := p
  induction h with
  | nil => exact .nil
  | step t m ih => exact (ih m.1).step ⟨⟨m.1,t⟩,⟨m.2.1,t.step m⟩,m.2.2⟩

theorem isle_region (s : both G) (P : PredV V) (x : V) : region G (isle G P x) :=
  fun _ _ l r => ((s.on _).rev (isle_walk l)).trans (isle_walk r)

structure Shore (G : Rel V) (S A : PredV V) : Prop where
  populated : ∃ x, A x
  sub : ∀ x, A x → leftOver G S x
  far : ∃ x, other G S A x
  exit : ∀ x y, A x → G x y → ¬ A y → S y

theorem shore_of_miss (s : both G) (i : leftOver G S x) (j : leftOver G S y)
    (miss : ¬Within G (leftOver G S) x y) :
    Shore G S (isle G (leftOver G S) x) := by
  refine ⟨⟨x,isle_stays i⟩,fun _ => And.left,⟨y,j,fun t => miss t.2⟩,?_⟩
  rintro a b ⟨u,v⟩ e off
  apply Classical.byContradiction
  intro n
  have t : leftOver G S b := ⟨s.at_right e,n⟩
  exact off ⟨t,v.step ⟨u,t,e⟩⟩

theorem miss_from (s : both G) (bad : ¬united G S) (_t : leftOver G S x) :
    ∃ y, leftOver G S y ∧ ¬ Within G (leftOver G S) y x := by
  apply Classical.byContradiction
  intro e
  have z (v) (h : leftOver G S v) : Within G (leftOver G S) v x :=
    Classical.byContradiction fun w => e ⟨v,h,w⟩
  exact bad (fun _ _ l r => (z _ l).trans ((s.on _).rev (z _ r)))

theorem separated (s : both G) (bad : ¬united G S) :
    ∃ A, Shore G S A ∧ region G A := by
  obtain ⟨x,y,h,q,g⟩ : ∃ x y, leftOver G S x ∧ leftOver G S y ∧
      ¬ Within G (leftOver G S) x y := by
    apply Classical.byContradiction
    intro e
    exact bad (fun x y a b => Classical.byContradiction fun n => e ⟨x,y,a,b,n⟩)
  exact ⟨_,shore_of_miss s h q g,isle_region s _ _⟩

theorem first_exit (p : Within G P x y) (m : A x) (n : ¬A y) :
    ∃ u v, A u ∧ Within G A x u ∧ G u v ∧ P v ∧ ¬A v := by
  suffices (A y ∧ Within G A x y) ∨
      ∃ u v, A u ∧ Within G A x u ∧ G u v ∧ P v ∧ ¬A v from
    this.resolve_left (fun u => n u.1)
  clear n
  induction p with
  | nil => exact .inl ⟨m,.nil⟩
  | @step u v _ e ih =>
    rcases ih with ⟨s,t⟩|q
    · by_cases w : A v
      · exact .inl ⟨w,t.step ⟨s,w,e.2.2⟩⟩
      exact .inr ⟨u,v,s,t,e.2.2,e.2.1,w⟩
    exact .inr q

def arms (G : Rel V) (A : PredV V) (a : V) :=
  ∀ x, A x → ∃ u, A u ∧ Within G A x u ∧ G u a

namespace Shore

theorem reverse (q : Shore G S A) (s : both G) : Shore G S (other G S A) := by
  obtain ⟨x,m⟩ := q.populated
  refine ⟨q.far,fun _ => And.left,⟨x,q.sub _ m,fun t => t.2 m⟩,?_⟩
  intro a b t h n
  by_cases e : A b
  · exact (t.1.2 (q.exit b a e (s h) t.2)).elim
  exact Classical.byContradiction fun z => n ⟨⟨s.at_right h,z⟩,e⟩

theorem enters (q : Shore G S A) (l : united G T) (sub : ∀ x, T x → S x)
    (one : ∀ x, S x → ¬T x → x = a) : arms G A a ∧ endAt G a ∧ ¬T a := by
  obtain ⟨y,m,ny⟩ := q.far
  have run (x) (h : A x) : ∃ u, A u ∧ Within G A x u ∧ G u a ∧ endAt G a ∧ ¬T a := by
    have t := q.sub x h
    have p := l x y ⟨t.1,fun z => t.2 (sub _ z)⟩ ⟨m.1,fun z => m.2 (sub _ z)⟩
    obtain ⟨u,v,j,w,e,k,n⟩ := first_exit p h ny
    obtain rfl := one _ (q.exit _ _ j e n) k.2
    exact ⟨u,j,w,e,k⟩
  obtain ⟨x,g⟩ := q.populated
  obtain ⟨_,_,_,_,u,v⟩ := run _ g
  refine ⟨?_,u,v⟩
  intro z e
  obtain ⟨p,t,w,r,_⟩ := run z e
  exact ⟨p,t,w,r⟩

theorem keep (q : Shore G S A) (h : A x) (p : Within G P x y)
    (away : ∀ z, P z → ¬ S z) : A y := by
  induction p with
  | nil => exact h
  | step _ e ih =>
    exact Classical.byContradiction fun n => away _ e.2.1 (q.exit _ _ ih e.2.2 n)

theorem smaller [Listed V] (q : Shore G S A) (sub : ∀ x, endAt H x → endAt G x ∧ (A x ∨ S x)) :
    size (endAt H) < size (endAt G) := by
  obtain ⟨y,⟨h,k⟩,m⟩ := q.far
  exact size_lt (fun x u => (sub x u).1)
    ⟨y,h,fun t => ((sub _ t).2).elim m k⟩

end Shore

def one (a : V) := fun x => x = a
def two (a b : V) := fun x => x = a ∨ x = b
def three (a b c : V) := fun x => x = a ∨ x = b ∨ x = c

def robust (G : Rel V) := ∀ a, united G (one a)
def strong (G : Rel V) := ∀ a b, united G (two a b)

theorem none_removed (s : both G) (c : linked G) : united G (fun _ => False) := by
  intro x y a b
  exact within_grow (linked_region c s _ _ a.1 b.1) fun _ h => ⟨h,id⟩

theorem single_arms (q : Shore G (one a) A) (s : both G) (c : linked G) :
    arms G A a ∧ endAt G a := by
  obtain ⟨t,l,_⟩ := q.enters (a:=a) (none_removed s c) (fun _ h => h.elim)
    (fun _ h _ => h)
  exact ⟨t,l⟩

theorem double_arms (q : Shore G (two a b) A) (c : robust G) :
    arms G A a ∧ arms G A b ∧ endAt G a ∧ endAt G b ∧ a ≠ b := by
  obtain ⟨t,l,n⟩ := q.enters (a:=a) (c b) (fun _ h => .inr h)
    (fun _ h k => h.resolve_right k)
  obtain ⟨r,m,_⟩ := q.enters (a:=b) (c a) (fun _ h => .inl h)
    (fun _ h k => h.resolve_left k)
  exact ⟨t,r,l,m,n⟩

end Reach.Wagner
