module
public import Reach.Align

@[expose] public section

/-! The star at an old centre and both incidence stars inherit
the same orientation bit, including the transpositions at pins. -/
namespace Reach.Thirds
open Flux Tape
variable {V Y E J : Type} {p : Ends V E} {q : Ends Y J}
    {r : Dart E → Dart E} {s : Dart J → Dart J} {M : Signal (Dart E)} {N : Signal (Dart J)}
    {j : Point V E → Nat} {k : Point Y J → Nat} {u : E → J}
    {v : V} {w : Y} {b : Bool} {x : Dart E}

theorem central_slot (i : Inject j) {z : Dart (Rail E)}
    (a : site (numberedEdges p j) z = j (.inl v)) :
    ∃ x, site p x = v ∧ z = outer x := by
  rw [numberedEdges,relabeled] at a
  have g := i a
  obtain ⟨x,l⟩ := slots z
  rcases l with rfl|rfl|rfl
  · exact ⟨_,Sum.inl.inj g,rfl⟩
  · contradiction
  · rw [site_inner] at g; contradiction

theorem pin_slot (i : Inject j) {z : Dart (Rail E)}
    (a : site (numberedEdges p j) z = j (.inr x)) :
    z = back x ∨ z = inner x := by
  rw [numberedEdges,relabeled] at a
  have g := i a
  obtain ⟨y,l⟩ := slots z
  rcases l with rfl|rfl|rfl
  · contradiction
  · exact .inl (congrArg back (Sum.inr.inj g))
  · rw [site_inner] at g
    exact .inr (congrArg inner (Sum.inr.inj g))

namespace Aligned
variable (h : Aligned p q r s M N j k u v w b) (i : Inject j) (t : Inject k)
include h i t

theorem centre_change :
    StarChange (numberedEdges p j) (numberedEdges q k) (rot r) (rot s)
      (arrows p j M) (arrows q k N) (route u) (j (.inl v)) b := by
  constructor
  · intro e l
    obtain ⟨x,m,rfl⟩ := real_in.mp ((meets_map i).mp l)
    exact (h.spoke m).1
  · intro e l
    obtain ⟨x,m,rfl⟩ := real_in.mp ((meets_map i).mp l)
    exact (h.spoke m).2
  · intro e f l a z
    obtain ⟨x,m,rfl⟩ := real_in.mp ((meets_map i).mp l)
    obtain ⟨y,o,rfl⟩ := real_in.mp ((meets_map i).mp a)
    have e : carry u x = carry u y := Sum.inl.inj z
    have c := h.token m
    rw [e,h.token o] at c
    exact congrArg Sum.inl (Sum.inr.inj (i c)).symm
  · intro f a
    rw [← h.centre] at a
    obtain ⟨y,m,rfl⟩ := real_in.mp ((meets_map t).mp a)
    obtain ⟨x,l,rfl⟩ := h.complete _ m
    exact ⟨.inl x,(meets_map i).mpr (real_in.mpr ⟨_,l,rfl⟩),rfl⟩
  · intro g z a
    obtain ⟨x,m,rfl⟩ := central_slot i a
    exact congrArg outer (h.cyclic g _ m)
  · intro g z a
    obtain ⟨x,m,rfl⟩ := central_slot i a
    exact congrArg outer (h.reflected g _ m)

theorem pin_change (m : site p x = v) :
    StarChange (numberedEdges p j) (numberedEdges q k) (rot r) (rot s)
      (arrows p j M) (arrows q k N) (route u) (j (.inr x)) b := by
  constructor
  · intro e l
    rcases pin_in.mp ((meets_map i).mp l) with rfl|rfl
    · exact (h.spoke m).1
    · exact (h.rail m).1
  · intro e l
    rcases pin_in.mp ((meets_map i).mp l) with rfl|rfl
    · exact (h.spoke m).2
    · exact (h.rail m).2
  · intro e f a g z
    rcases pin_in.mp ((meets_map i).mp a) with rfl|rfl <;>
      rcases pin_in.mp ((meets_map i).mp g) with rfl|rfl <;> first | rfl | contradiction
  · intro f a
    rw [← h.token m] at a
    rcases pin_in.mp ((meets_map t).mp a) with rfl|rfl
    · exact ⟨.inl x,(meets_map i).mpr (pin_in.mpr (.inl rfl)),rfl⟩
    · exact ⟨.inr x.1,(meets_map i).mpr (pin_in.mpr (.inr rfl)),rfl⟩
  · intro _ z a
    rcases pin_slot i a with rfl|rfl <;> rfl
  · intro _ z a
    rcases pin_slot i a with rfl|rfl <;> rfl

theorem star_change {a : Point V E} (m : owner p a = v) :
    StarChange (numberedEdges p j) (numberedEdges q k) (rot r) (rot s)
      (arrows p j M) (arrows q k N) (route u) (j a) b := by
  subst v
  cases a
  · exact h.centre_change i t
  · exact h.pin_change i t rfl

end Aligned
end Reach.Thirds
