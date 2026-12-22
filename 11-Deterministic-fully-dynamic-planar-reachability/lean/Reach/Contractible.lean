module
public import Reach.DrawSides

@[expose] public section

/-! A minimal separated side with two adjacent cut vertices.
Replacing that edge by a spoke into the side strictly decreases it. -/
namespace Reach.Wagner
variable {V : Type} {G : Rel V} {A S : PredV V} {a b c d e : V}

def useful (G : Rel V) (a b : V) := G a b ∧ ∀ c, united G (three a b c)

theorem third_arms (q : Shore G (three a b c) A) (h : strong G) :
    arms G A c ∧ c ≠ a ∧ c ≠ b := by
  obtain ⟨l,_,r⟩ := q.enters (a:=c) (h a b)
    (fun _ t => t.imp id Or.inl)
    (fun _ t u => (t.resolve_left (fun j => u (.inl j))).resolve_left
      (fun j => u (.inr j)))
  exact ⟨l,fun k => r (.inl k),fun k => r (.inr k)⟩

theorem middle_arms (q : Shore G (three a b c) A) (h : strong G) :
    arms G A b := by
  exact (q.enters (a:=b) (h a c) (fun _ t => t.imp id Or.inr)
    (fun _ t u => (t.resolve_left (fun j => u (.inl j))).resolve_right
      (fun j => u (.inr j)))).1

theorem edge_together (s : both G) (edge : G a b) (v : V)
    (q : leftOver G S v) (j : two a b v) (x : V) (k : leftOver G S x)
    (i : two a b x) : Within G (leftOver G S) x v := by
  rcases j with rfl|rfl <;> rcases i with rfl|rfl
  · exact .nil
  · exact .edge ⟨k,q,s edge⟩
  · exact .edge ⟨k,q,edge⟩
  exact .nil

theorem adjacent_away (s : both G) (edge : G a b) (bad : ¬ united G S) (v : V)
    (q : leftOver G S v) (j : two a b v) :
    ∃ Z, Shore G S Z ∧ region G Z ∧ ∀ x, Z x → ¬two a b x := by
  obtain ⟨x,m,w⟩ := miss_from s bad q
  refine ⟨_,shore_of_miss s m q w,isle_region s _ _,?_⟩
  intro y h i
  exact w (h.2.trans (edge_together s edge v q j y h.1 i))

theorem smaller_separator [Listed V] (s : both G) (k : clean G) (h : strong G)
    (edge : G a b) (q : Shore G (three a b c) A) (i : A d)
    (bad : ¬united G (three c d e)) :
    ∃ Z, Shore G (three c d e) Z ∧ size Z < size A := by
  obtain ⟨_,ca,cb⟩ := third_arms q h
  have ab : a ≠ b := fun t => k _ (t ▸ edge : G b b)
  have da : d ≠ a := fun t => (q.sub _ i).2 (.inl t)
  have db : d ≠ b := fun t => (q.sub _ i).2 (.inr (.inl t))
  obtain ⟨v,m,j⟩ : ∃ v, leftOver G (three c d e) v ∧ two a b v := by
    by_cases t : a = e
    · exact ⟨b,⟨s.at_right edge,by unfold three; grind⟩,.inr rfl⟩
    exact ⟨a,⟨⟨b,edge⟩,by unfold three; grind⟩,.inl rfl⟩
  obtain ⟨Z,t,r,off⟩ := adjacent_away s edge bad v m j
  have out (x) (j : Z x) : ¬three a b c x := by
    rintro (w|w|w)
    · exact off x j (.inl w)
    · exact off x j (.inr w)
    exact (t.sub _ j).2 (.inl w)
  obtain ⟨y,u⟩ := t.populated
  obtain ⟨z,l,_,f⟩ := middle_arms t h _ u
  have inside : A z := Classical.byContradiction fun n => out _ l (q.exit _ _ i (s f) n)
  exact ⟨Z,t,size_lt (fun x w => q.keep inside (r _ _ l w) out)
    ⟨d,i,fun w => (t.sub _ w).2 (.inr (.inl rfl))⟩⟩

theorem descend [Listed V] (s : both G) (k : clean G) (h : strong G)
    {a b c : V} {A : PredV V} (edge : G a b) (q : Shore G (three a b c) A) : ∃ u v, useful G u v := by
  obtain ⟨x,i⟩ := q.populated
  obtain ⟨d,m,_,f⟩ := (third_arms q h).1 x i
  by_cases w : ∀ e, united G (three c d e)
  · exact ⟨c,d,s f,w⟩
  obtain ⟨e,j⟩ := Classical.not_forall.mp w
  obtain ⟨Z,t,z⟩ := smaller_separator s k h edge q m j
  exact descend s k h (s f) t
termination_by size A

theorem useful_edge [Listed V] (s : both G) (k : clean G) (h : strong G)
    (edge : G a b) : ∃ u v, useful G u v := by
  by_cases w : ∀ c, united G (three a b c)
  · exact ⟨a,b,edge,w⟩
  obtain ⟨c,j⟩ := Classical.not_forall.mp w
  obtain ⟨A,q,_⟩ := separated s j
  exact descend s k h edge q

end Reach.Wagner
