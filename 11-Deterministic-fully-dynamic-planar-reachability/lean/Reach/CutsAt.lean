module
public import Reach.AtPort

@[expose] public section

/-! Name both sides of every exceptional old corner. All other
corners have a common turn and survive in that direction. -/
namespace Reach.Ports
open Flux Tape Thirds Naming
variable {V F E Y K J : Type} {f : Frame V F E} {q : Frame Y K J}
    {M : Signal (Dart E)} {N : Signal (Dart J)}
    {a : Dart E → Nat} {b : Dart J → Nat}
    {x : Dart E} {y : Dart J} {t : Bool}

variable {D R : PredV Nat} {S : PredV (Dart E)} {turn : Signal (Dart E)}

def scar (f : Frame V F E) (a : Dart E → Nat) (S : PredV (Dart E)) (l : Nat) :=
  ∃ x, S x ∧ (a x = l ∨ a (f.r x) = l)

def affected (f : Frame V F E) (a : Dart E → Nat) (S : PredV (Dart E)) (R : PredV Nat)
    (l : Nat) := R l ∨ scar f a S l

theorem two_sides {n : Nat} (f : Frame V F E) (a : Dart E → Nat)
    (m : Budget S n) : Budget (scar f a S) (2*n) := by
  obtain ⟨l,h,u⟩ := m
  refine ⟨l.map a ++ l.map (a ∘ f.r),by simp; omega,?_⟩
  rintro z ⟨x,g,e|e⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,u _ g,e⟩)
  exact List.mem_append_right _ (List.mem_map.mpr ⟨_,u _ g,e⟩)

theorem mark_cost {n k : Nat} (f : Frame V F E) (a : Dart E → Nat)
    (m : Budget S n) (h : Budget R k) :
    Budget (affected f a S R) (k+2*n) := h.union (two_sides f a m)

def oldCorner (a : Dart E → Nat) (b : Dart J → Nat) (r : Dart E → Dart E)
    (s : Dart J → Dart J) (x : Dart E) (t : Bool) :=
  (∃ y, a x = b y ∨ a (r x) = b y) →
  ∃ y z, a x = b y ∧ a (r x) = b z ∧ neighbors s t y z

structure Splice (f : Frame V F E) (q : Frame Y K J) (M : Signal (Dart E)) (N : Signal (Dart J))
    (a : Dart E → Nat) (b : Dart J → Nat) (D : PredV Nat) (turn : Signal (Dart E)) : Prop where
  across : ∀ x, ¬D (a x) → ¬D (a (twin x)) → turn x = turn (twin x)
  link : ∀ x y, a x = b y → ¬D (a x) →
    a (twin x) = b (twin y) ∧ M x = N y ∧ M (twin x) = N (twin y)
  corner : ∀ x, (¬D (a x) ∨ ¬D (a (f.r x))) →
    turn x = turn (f.r x) ∧ oldCorner a b f.r q.r x (turn x)

theorem Splice.byCuts
    (sides : ∀ x, ¬R (a x) → ¬R (a (twin x)) → turn x = turn (twin x))
    (ok : ∀ x y, a x = b y → ¬R (a x) →
      a (twin x) = b (twin y) ∧ M x = N y ∧ M (twin x) = N (twin y))
    (cut : ∀ x, ¬S x → turn x = turn (f.r x) ∧ oldCorner a b f.r q.r x (turn x)) :
    Splice f q M N a b (affected f a S R) turn := by
  refine ⟨fun x l n => sides x (fun z => l (.inl z)) (fun z => n (.inl z)),
    fun x y e l => ok x y e (fun z => l (.inl z)),?_⟩
  intro x m
  apply cut
  intro z
  exact m.elim (fun h => h (.inr ⟨x,z,.inl rfl⟩)) (fun h => h (.inr ⟨x,z,.inr rfl⟩))

theorem follows {z : Dart J} (m : neighbors q.r t y z) :
    z = q.prevOrNext t y ∧ y = q.prevOrNext (!t) z := by
  cases t
  · change q.r y = z at m
    subst z; exact ⟨rfl,(q.next_prev _).symm⟩
  change q.r z = y at m
  subst y; exact ⟨(q.next_prev _).symm,rfl⟩

theorem Splice.same (z : Splice f q M N a b D turn) (j : Inject b)
    (l : a x = b y) (clean : ¬D (a x)) : SamePort f q M N a b x y (turn x) := by
  obtain ⟨far,out,back⟩ := z.link _ _ l clean
  obtain ⟨_,next⟩ := z.corner x (.inl clean)
  obtain ⟨p,t,e,k,r⟩ := next ⟨y,.inl l⟩
  obtain rfl := j (l.symm.trans e)
  have m := z.corner (f.prev x)
  have hit : ¬D (a (f.r (f.prev x))) := by rw [f.pred]; exact clean
  obtain ⟨eq,u⟩ := m (.inr hit)
  rw [f.pred] at eq
  rw [eq] at u
  obtain ⟨v,w,s,g,h⟩ := u ⟨_,.inr (by rw [f.pred]; exact l)⟩
  rw [f.pred] at g
  obtain rfl := j (l.symm.trans g)
  exact ⟨l,far,out,back,k.trans (congrArg b (follows r).1),s.trans (congrArg b (follows h).2)⟩

theorem Splice.edit (z : Splice f q M N a b D turn) (i : Inject a) (j : Inject b) :
    Naming.Edit f.ends q.ends f.rot q.rot (f.dir M) (q.dir N) a b D turn := by
  refine ⟨?_,fun x y e h => (z.same j e h).compare i j⟩
  rintro (e|v) k m
  · exact z.across (e,false) k m
  exact (z.corner v.val (.inl k)).1

end Reach.Ports
