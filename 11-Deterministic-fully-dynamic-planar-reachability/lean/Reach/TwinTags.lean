module
public import Reach.Display

@[expose] public section

/-! Equality of the inflated clusters on a common clean set.
Labels belonging to an old component but never imported can disappear. -/
namespace Reach.Thirds
open Flux Tape
variable {V Y E J : Type} {p : Ends V E} {q : Ends Y J}
    {r : Dart E → Dart E} {s : Dart J → Dart J} {M : Signal (Dart E)} {N : Signal (Dart J)}
    {j : Point V E → Nat} {k : Point Y J → Nat} {u : E → J}
    {v : V} {w : Y} {b : Bool} {x : Dart E}

variable {D C : PredV Nat} {f g a : Signal Nat} {z : Signal V} {t : Signal Y}

theorem Aligned.names (h : Aligned p q r s M N j k u v w b) (l : Nat) :
    incidentNames p j v l ↔ incidentNames q k w l := by
  constructor
  · rintro ⟨y|x,m,rfl⟩
    · change y = v at m; subst y
      exact ⟨.inl w,rfl,h.centre⟩
    exact ⟨.inr (carry u x),h.head _ m,h.token m⟩
  · rintro ⟨y|x,m,rfl⟩
    · change y = w at m; subst y
      exact ⟨.inl v,rfl,h.centre.symm⟩
    obtain ⟨y,a,rfl⟩ := h.complete _ m
    exact ⟨.inr y,a,(h.token a).symm⟩

theorem inflate_members {l : Nat} :
    inflate p j a l = true ↔
      ∃ v, a (tag j v) = true ∧ incidentNames p j v l := by
  rw [inflate_on]
  exact ⟨fun ⟨x,e,m⟩ => ⟨_,m,x,rfl,e⟩,
    fun ⟨v,m,x,e,h⟩ => ⟨x,h,by rw [e]; exact m⟩⟩

def equalStars (p : Ends V E) (q : Ends Y J) (j : Point V E → Nat) (k : Point Y J → Nat)
    (D : PredV Nat) (t : Signal Y) :=
  ∀ v w, tag j v = tag k w → ¬D (tag j v) → t w = true →
    ∀ l, incidentNames p j v l ↔ incidentNames q k w l

theorem stars (i : Inject k) {a : Signal V}
    (matchup : coincides p q r s M N j k u (D ∘ tag j) a (VertexTree.labels q k t)) :
    equalStars p q j k D t := by
  classical
  intro v w e l y
  have hit : VertexTree.labels q k t (tag j v) = true := by
    rw [VertexTree.labels,decide_eq_true_eq]
    exact ⟨.inl w,e.symm,y⟩
  obtain ⟨w',hit⟩ := matchup v l ⟨.inl v,rfl,hit⟩
  have eq : tag k w' = tag k w := hit.centre.trans e
  obtain rfl := tag_inj i eq
  exact hit.names

theorem equalStars.expand (i : Inject k) (e : equalStars p q j k D t)
    (m : inside a (tags j z)) (n : inside a (tags k t)) (clean : freeOf a D) :
    inflate p j a = inflate q k a := by
  funext l
  apply Bool.eq_iff_iff.mpr
  rw [inflate_members,inflate_members]
  constructor
  · rintro ⟨v,g,h⟩
    obtain ⟨w,f,y⟩ := tag_on.mp (n _ g)
    exact ⟨w,f.symm ▸ g,(e v w f.symm (clean _ g) y _).mp h⟩
  · rintro ⟨w,g,h⟩
    obtain ⟨v,f,_⟩ := tag_on.mp (m _ g)
    have r : t w = true := by
      obtain ⟨x,b,y⟩ := tag_on.mp (n _ g)
      exact tag_inj i b ▸ y
    have u : a (tag j v) = true := f.symm ▸ g
    exact ⟨v,u,(e v w f (clean _ u) r _).mpr h⟩

theorem equalStars.lift (inj : Inject k) (e : equalStars p q j k D t)
    {l : Layout} (part : l.Partition) (m : inside l.area (tags j z))
    (n : inside l.area (tags k t)) (clean : freeOf l.area D) :
    l.maps (inflate p j) = l.maps (inflate q k) := by
  induction l with
  | leaf => exact congrArg Layout.leaf (e.expand inj m n clean)
  | fork a c ih =>
    have g (i : Bool) := part.1.sub i
    have eq (i : Bool) := ih i (part.2 i) (fun x h => m x (g i x h))
      (fun x h => n x (g i x h)) (fun x h => clean x (g i x h))
    have h : inflate p j a = inflate q k a := e.expand inj m n clean
    rw [Layout.maps,Layout.maps,h,funext eq]

end Reach.Thirds
