module
public import Reach.Decrement

@[expose] public section

/-! Every fundamental cut is small. A cut with no retained tree edge
cannot contain even one surviving graph edge. -/
namespace Reach.Decrement
open Flux Portal

variable {P V E : Type} {d : Ends V E} {p : Ends P E} {L F : List E}
  {r : V} {level : V → Nat} {R : Nat} {s : State V E} {U : List P} {W : List V}

def hits (p : Ends P E) (L : List E) (s : State V E) (c : Signal P) (e : E) :=
  surviving L s e ∧ delta p c e = true

theorem marked (h : Valid d L F r level R s) {e : E}
    (q : e ∈ L) (alive : ¬s.X e) (out : e ∉ F) (miss : ¬tree L s e) : chosen s e := by
  have b : blocked s e := Classical.byContradiction (fun y => miss ⟨q,y⟩)
  rcases b with (m|m)|m
  · exact False.elim (alive m)
  · exact False.elim (out (h.free.horiz _ m).2.1)
  · exact m

theorem constant_below (h : Valid d L F r level R s) (c : Signal V)
    {e : E} (b : Free.unite s.X s.B e) : delta d (c ∘ s.f) e = false := by
  have eq := h.free.same e b
  change s.f (d e).1 = s.f (d e).2 at eq
  simp [delta,eq]

variable [DecidableEq V] [DecidableEq P]

theorem must_drop (h : Valid d L F r level R s) (map : Sphere p d L U W)
    (c : Signal P) {e : E} (m : e ∈ L) (sel : chosen s e) (hit : delta p c e = true)
    (exception : Signal V → Prop)
    (all : ∀ g, exception g → ∀ a, tree L s a → delta p c a = true →
      delta d (g ∘ s.f) a = false) :
    ∃ g, ¬exception g ∧ ∀ x y, s.A x y → s.tag (x,y) ≠ e → g x = g y := by
  obtain ⟨g,charged,elsewhere⟩ := Tag.distinguish h.upper.tree.arbo h.names sel
  refine ⟨g,?_,?_⟩
  · intro ex
    have bad := cannot_isolate map.faces (c := g ∘ s.f) map.labels
      (map.around.switch c) m hit (by
        intro a k cross diff
        by_cases b : blocked s a
        · rcases b with free|upper
          · exact constant_below h _ free
          · exact elsewhere _ upper diff
        · exact all _ ex _ ⟨k,b⟩ cross)
    rw [charged] at bad
    contradiction
  · intro x y edge diff
    have v := elsewhere _ ⟨x,y,edge,rfl⟩ diff
    rw [Tag.through (h.names _ _ edge).2] at v
    simpa using v

theorem width (h : Valid d L F r level R s) (map : Sphere p d L U W)
    {t : E} (keep : tree L s t) (c : Signal P)
    (only : ∀ a, tree L s a → delta p c a = true → a = t) :
    Budget (hits p L s c) (1 + F.length + 2*R) := by
  let x := (d t).1
  let y := (d t).2
  have edge : whole d L x y := ⟨t,keep.1,.inl rfl⟩
  have dual : DualSeparation s.A s.f x y s.tag (t::F) (hits p L s c) := by
    rintro e ⟨⟨m,alive⟩,hit⟩ unreserved
    have notTree : ¬tree L s e := fun a =>
      unreserved (List.mem_cons.mpr (.inl (only _ a hit)))
    have out : e ∉ F := fun a => unreserved (.tail _ a)
    have sel := marked h m alive out notTree
    exact must_drop h map c m sel hit (fun g => g (s.f x) = g (s.f y)) (by
      intro g eq a present inCut
      rw [only a present inCut,delta]
      change (g (s.f x) ^^ g (s.f y)) = false
      rw [eq,Bool.xor_self])
  have result := h.upper.load edge dual
  simpa only [List.length_cons,Nat.add_comm 1 F.length] using result

theorem no_cut (h : Valid d L F r level R s) (map : Sphere p d L U W)
    {c : Signal P} (silent : Free.null p (tree L s) c) :
    Free.null p (surviving L s) c := by
  have noTag (e) (m : e ∈ L) (sel : chosen s e) : delta p c e = false := by
    by_cases bit : delta p c e = true
    · obtain ⟨_,bad,_⟩ := must_drop h map c m sel bit (fun _ => True) (by
        intro g _ a k p
        rw [silent _ k] at p
        contradiction)
      exact False.elim (bad trivial)
    · simpa using bit
  rintro e ⟨m,old⟩
  by_cases b : blocked s e
  · rcases b with (x|b)|u
    · contradiction
    · obtain ⟨g,k⟩ := h.free.bridges e b
      by_cases bit : delta p c e = true
      · have bad := cannot_isolate map.faces (c := g) map.labels
          (map.around.switch c) m bit (by
            intro a j hit diff
            by_cases t : blocked s a
            · rcases t with (x|v)|u
              · exact k.dead _ x
              · exact k.rest _ v diff
              · rw [noTag _ j u] at hit
                contradiction
            · rw [silent a ⟨j,t⟩] at hit; contradiction)
        rw [k.one] at bad
        contradiction
      · simpa using bit
    · exact noTag _ m u
  · exact silent _ ⟨m,b⟩

theorem spanning (h : Valid d L F r level R s) (map : Sphere p d L U W)
    (e : E) (alive : surviving L s e) :
    Path (links p (tree L s)) (p e).1 (p e).2 := by
  classical
  let x := (p e).1
  let c := fun v => decide (Path (links p (tree L s)) x v)
  have mute : Free.null p (tree L s) c := by
    intro a k
    have forward : links p (tree L s) (p a).1 (p a).2 := ⟨a,k,.inl rfl⟩
    have back : links p (tree L s) (p a).2 (p a).1 := ⟨a,k,.inr rfl⟩
    have eq : c (p a).1 = c (p a).2 :=
      decide_eq_decide.mpr ⟨fun u => u.step forward,fun v => v.step back⟩
    rw [delta,eq,Bool.xor_self]
  have quiet := no_cut h map mute e alive
  have eq : c (p e).1 = c (p e).2 := by simpa [delta] using quiet
  have yes : c (p e).1 = true := decide_eq_true Path.nil
  exact of_decide_eq_true (eq.symm.trans yes)

end Reach.Decrement
