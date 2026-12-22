module
public import Reach.Flanks

@[expose] public section

/-! Two neighboring corners certify the entire expanded star. -/
namespace Reach.Ports
open Flux Tape Thirds Naming
variable {V F E Y K J : Type} {f : Frame V F E} {q : Frame Y K J}
    {M : Signal (Dart E)} {N : Signal (Dart J)}
    {a : Dart E → Nat} {b : Dart J → Nat}
    {x : Dart E} {y : Dart J} {t : Bool}

theorem SamePort.compare (e : SamePort f q M N a b x y t) (i : Inject a) (j : Inject b) :
    Compare f.ends q.ends f.rot q.rot (f.dir M) (q.dir N) a b x y t := by
  have u := e.forward i j
  have v := e.backward i j
  refine ⟨e.tag,?_,?_⟩
  · intro z m
    rcases f.alternatives x false z m with rfl|rfl|rfl
    · exact ⟨_,_,e.center,u.pair,q.ahead _ _⟩
    · change ∃ a b, _ ∧ key f.ends _ (f.rot (f.rot (f.rad x))) = _ ∧ _
      by_cases g : f.r (f.r x) = x
      · rw [f.rad_short g,f.rad_prev]
        exact ⟨_,_,u,e.center.pair,q.short ((e.small i j).mp g) _⟩
      rw [f.rad_long g]
      exact ⟨_,_,u,v.pair,q.between (mt (e.small i j).mpr g) _⟩
    · have l : f.rot (f.sideSlot (!false) x) = f.rad x := f.rad_prev x
      rw [l]
      exact ⟨_,_,v,e.center.pair,q.behind _ _⟩
  intro z m
  rcases q.alternatives y t z m with rfl|rfl|rfl
  · exact ⟨_,f.site_rad x,e.center.pair⟩
  · exact ⟨_,(f.fixed _).trans (f.site_rad x),u.pair⟩
  exact ⟨_,(f.fixed _).symm.trans (by rw [f.rad_prev,f.site_rad]),v.pair⟩

end Reach.Ports
