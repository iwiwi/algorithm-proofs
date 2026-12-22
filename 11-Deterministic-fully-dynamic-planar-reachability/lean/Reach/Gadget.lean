module
public import Reach.Publish

@[expose] public section

/-! A signed range implementation. Only the incoming arcs carry a sign.
Internal nodes of one downward network may be shared between many rows.
The internal networks may even have cycles. -/
namespace Reach.Gadget
open Signs

structure Code (V : Type) where
  enter : V → V → Bool → Prop
  down : Rel V

variable {V : Type} {D : Code V} {T : PredV V} {p q : Sheet V}

def edges (D : Code V) : Net V :=
  fun p q => D.enter p.1 q.1 (p.2 ^^ q.2) ∨ (D.down p.1 q.1 ∧ p.2 = q.2)

def relation (D : Code V) (T : PredV V) : Net V :=
  fun p q => T q.1 ∧ ∃ a, D.enter p.1 a (p.2 ^^ q.2) ∧ Path D.down a q.1

def Private (D : Code V) (T : PredV V) : Prop :=
  (∀ u v, D.down u v → ¬T u) ∧ (∀ u v b, D.enter u v b → T u)

theorem deck (D : Code V) : Sym (edges D) := by
  rintro ⟨x,a⟩ ⟨y,b⟩
  cases a <;> cases b <;> simp [edges,Signs.flip]

theorem arrows (D : Code V) (T : PredV V) : Sym (relation D T) := by
  rintro ⟨x,a⟩ ⟨y,b⟩
  cases a <;> cases b <;> simp [relation,Signs.flip]

theorem downward {x y : V} {b : Bool} (r : Path D.down x y) :
    Path (edges D) (x,b) (y,b) := by
  induction r with
  | nil => exact .nil
  | step _ e ih => exact ih.step (.inr ⟨e,rfl⟩)

theorem implement (r : Path (relation D T) p q) : Path (edges D) p q := by
  apply r.expand
  rintro ⟨x,i⟩ ⟨y,j⟩ ⟨_,a,e,s⟩
  exact (Path.edge (E := edges D) (x := (x,i)) (y := (a,j)) (.inl e)).trans (downward s)

theorem pending (h : Private D T) (hp : T p.1) (r : Path (edges D) p q) :
    (T q.1 ∧ Path (relation D T) p q) ∨
    ∃ (v : Sheet V) (a : V), T v.1 ∧ Path (relation D T) p v ∧
      D.enter v.1 a (v.2 ^^ q.2) ∧ Path D.down a q.1 := by
  induction r with
  | nil => exact .inl ⟨hp,.nil⟩
  | @step u w _ e ih =>
    rcases e with entry | ⟨step,eq⟩
    · rcases ih with ⟨t,r⟩ | ⟨v,a,_,r,b,s⟩
      · exact .inr ⟨u,_,t,r,entry,.nil⟩
      · have inside : T u.1 → Path (relation D T) p u :=
          fun t => r.step ⟨t,a,b,s⟩
        -- A subsequent row entry always originates at a terminal.
        have t := h.2 _ _ _ entry
        exact .inr ⟨u,_,t,inside t,entry,.nil⟩
    · rcases ih with ⟨t,_⟩ | ⟨v,a,t,r,b,s⟩
      · exact False.elim (h.1 _ _ step t)
      · rw [eq] at b
        exact .inr ⟨v,a,t,r,b,s.step step⟩

theorem substitute (h : Private D T) (hp : T p.1) (hq : T q.1) :
    Path (relation D T) p q ↔ Path (edges D) p q := by
  refine ⟨implement,?_⟩
  intro r
  rcases pending h hp r with ⟨_,s⟩|⟨_,a,_,s,b,t⟩
  · exact s
  · exact s.step ⟨hq,a,b,t⟩

theorem realize {E : Net V} (h : Private D T) (c : Cert E (relation D T) T) :
    Cert E (edges D) T := by
  refine ⟨c.trueDeck,deck _,?_,?_⟩
  · intro x y a b
    rw [c.proj x y a b,(arrows D T).plain_iff x y false,(deck D).plain_iff x y false]
    exact exists_congr (fun _ => substitute h a b)
  · intro p q a b s
    exact (c.signs _ _ a b s).trans (substitute h a b)

theorem generated {E H : Net V} {d : Publish.Layout V} {R : Rel V}
    (cert : Cert E H T) (layout : Publish.Valid d E H T) (rows : Publish.Ordinary E T R)
    (h : Private D T) (encoding : relation D T = Publish.publish d R) :
    Cert E (edges D) T := by
  apply realize h
  rw [encoding]
  exact Publish.recompress cert layout rows

end Reach.Gadget
