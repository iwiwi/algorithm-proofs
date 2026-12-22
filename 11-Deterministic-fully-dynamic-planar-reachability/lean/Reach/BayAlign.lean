module
public import Reach.BaySelection

@[expose] public section

/-! A common choice of first dart in each occupied face, specified by the computed visits. -/
namespace Reach.Bay
open Flux Tape Alg
variable {E F : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {a : Signal Nat} {k : Signal E} {u : E → Nat} {j : Dart E → Nat}
  {L : List E} {W : List F} {i : F → F} {x y z : Dart E} {w : List (Dart E)}
  {t : F} {b : Bool} {n m g : Nat}

variable {X : Type} {g : X → F} {f : Bool → F} {two : Bool}
  {v : X → Dart E} {S : Sheet}

def active (two b : Bool) := b = false ∨ two = true

theorem active_eq (h : Names g f two W) {b c : Bool}
    (a : active two b) (d : active two c) (e : f b = f c) : b=c := by
  cases q : two
  · simp [active,q] at a d; exact a.trans d.symm
  have z := h.distinct q
  cases b <;> cases c <;> simp_all

theorem Aligned.choose (h : Aligned S v j g f two) (n : Names g f two W)
    (u : imageOf g t) : ∃ x, g x = t ∧
      ∀ b, active two b → f b = t → take (rings S) b = orbit (directory S) (j (v x)) := by
  have y : ∃ b, active two b ∧ f b = t := by
    obtain ⟨x,rfl⟩ := u
    rcases n.cover x with e|e
    · exact ⟨false,.inl rfl,e.symm⟩
    cases w : two
    · exact ⟨false,.inl rfl,((n.one w).symm.trans e.symm)⟩
    exact ⟨true,.inr rfl,e.symm⟩
  obtain ⟨b,a,rfl⟩ := y
  obtain ⟨x,y,z⟩ := (h.hit _ a).resolve_left (fun q => q.1 u)
  exact ⟨x,y,fun d u m => (active_eq n u a m).symm ▸ z⟩

theorem Aligned.missed (h : Aligned S v j g f two) (a : active two b) (e : f b = t)
    (m : ¬imageOf g t) : take (rings S) b = [] :=
  ((h.hit b a).resolve_right (fun ⟨_,k,_⟩ => m ⟨_,k.trans e⟩)).2

variable [DecidableEq E] [DecidableEq F]
variable {R : Pin p a k → Pin p a k} {B : Pin p a k → List (Dart E)}

theorem Atlas.deck (h : Atlas p d r a k L i u j S)
    (c : Compression (spin r k) (embed p a k) R B)
    (m : Names (label p a k d i) f two W)
    (z : Aligned S (embed p a k) j (label p a k d i) f two) (t : F) :
    ∃ w v, Visits p (relabel d i) a t w ∧
        (w = [] ∨ ∃ x, Ring (spin r k) x w) ∧
        Loop R (label p a k d i) t v ∧ (v ≠ [] → w = v.flatMap B) ∧
        ∀ b, active two b → f b = t → take (rings S) b = (v.flatMap B).map j := by
  by_cases l : imageOf (label p a k d i) t
  · obtain ⟨x,e,q⟩ := z.choose m l
    obtain ⟨w,r,valid,y,_⟩ := h.runs x.property.1
    obtain ⟨v,o,_,b⟩ := face_loop h.land (gates ..) c e r
    have eq : tag d i x.val = t := e
    rw [eq] at valid
    exact ⟨w,v,valid,.inr ⟨_,r⟩,o,fun _ => b,fun _ d k => (q _ d k).trans (by rw [← b]; exact y)⟩
  obtain ⟨w,o⟩ := h.land.book
  exact ⟨w t,[],o.visits _,o.order _,
    ⟨fun x => ⟨fun g => False.elim (by simp at g),fun g => (l ⟨x,g⟩).elim⟩,.inl rfl⟩,
    fun q => (q rfl).elim,fun b e d => z.missed e d l⟩

end Reach.Bay
