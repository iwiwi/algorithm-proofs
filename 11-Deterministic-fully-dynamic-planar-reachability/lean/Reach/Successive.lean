module
public import Reach.Chirality

@[expose] public section

/-! Unbounded composition of clean stretches. The intermediate
orientation can be forgotten. The inverse and forward star maps
compose even if the edge identifiers change at every step. -/
namespace Reach.Tape
open Flux
variable {E J T : Type} {p : Ends Nat E} {q : Ends Nat J} {a : Ends Nat T}
    {r : Dart E → Dart E} {s : Dart J → Dart J} {t : Dart T → Dart T}
    {M : E → Rel Nat} {N : J → Rel Nat} {G : T → Rel Nat}
    {b c : Bool} {u : E → J} {w : J → T} {v : Nat} {x : Dart E}
    {D Z : PredV Nat} {f g : Signal Nat}

theorem meet_site (p : Ends Nat E) (x : Dart E) : meets p x.1 (site p x) := by
  cases l : x.2
  · exact .inl (by simp [site,l])
  · exact .inr (by simp [site,l])

namespace StarChange
variable (h : StarChange p q r s M N u v b)
include h

theorem meet {e : E} (m : meets p e v) : meets q (u e) v := by
  rw [meets,h.ends _ m]; exact m

theorem place (m : site p x = v) : site q (carry u x) = v := by
  have k := h.ends _ (show meets p x.1 v from m ▸ meet_site p x)
  rw [← m]; simp [site,carry,k]

theorem trans (k : StarChange q a s t N G w v c)
    (tail : ∀ x, site p (r x) = site p x) :
    StarChange p a r t M G (w ∘ u) v (b ^^ c) := by
  have spot (x : Dart E) (m : site p x = v) := h.place ((tail x).trans m)
  refine ⟨fun e m => (k.ends _ (h.meet m)).trans (h.ends _ m),
    fun e m => (k.bits _ (h.meet m)).trans (h.bits _ m),
    fun e f l m eq => h.inj e f l m (k.inj _ _ (h.meet l) (h.meet m) eq),?_,?_,?_⟩
  · intro e m
    obtain ⟨j,i,o⟩ := k.onto e m
    obtain ⟨y,z,n⟩ := h.onto j i
    exact ⟨y,z,(congrArg w n).trans o⟩
  · intro eq x m
    change t (carry w (carry u x)) = carry w (carry u (r x))
    cases b <;> cases c <;> try contradiction
    · rw [k.same rfl _ (h.place m),h.same rfl x m]
    · have l := k.reverse rfl _ (spot _ m)
      rw [h.reverse rfl x m] at l
      exact l
  · intro eq x m
    change t (carry w (carry u (r x))) = carry w (carry u x)
    cases b <;> cases c <;> try contradiction
    · rw [← h.same rfl _ m,k.reverse rfl _ (h.place m)]
    · rw [k.same rfl _ (spot _ m),h.reverse rfl _ m]

end StarChange

theorem LocalPatch.trans (h : LocalPatch p q r s M N u D f) (k : LocalPatch q a s t N G w Z g)
    (tail : ∀ x, site p (r x) = site p x) :
    LocalPatch p a r t M G (w ∘ u) (fun x => D x ∨ Z x) (plus f g) := by
  refine ⟨fun x m => (h.clean x (fun e => m (.inl e))).trans
    (k.clean x (fun e => m (.inr e))) tail,?_⟩
  intro e m n
  have l := h.uniform e (fun z => m (.inl z)) (fun z => n (.inl z))
  have eq := (h.clean _ (fun z => m (.inl z))).ends e (.inl rfl)
  have z : g (p e).1 = g (p e).2 := by
    rw [← eq]
    exact k.uniform _ (by rw [eq]; exact fun z => m (.inr z))
      (by rw [eq]; exact fun z => n (.inr z))
  rw [plus,plus,l,z]

end Reach.Tape
