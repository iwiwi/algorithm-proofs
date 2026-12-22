module
public import Reach.FlipCost

@[expose] public section

/-! Compose two local comparisons using the actual bijection on
each star implicit in the two neighbor-key tests. -/
namespace Reach.Naming
open Flux Tape Thirds
variable {V Y W E J A : Type} {p : Ends V E} {q : Ends Y J} {l : Ends W A}
    {r : Dart E → Dart E} {s : Dart J → Dart J} {t : Dart A → Dart A}
    {M : Signal (Dart E)} {N : Signal (Dart J)} {O : Signal (Dart A)}
    {a : V → Nat} {b : Y → Nat} {c : W → Nat} {x : Dart E} {y : Dart J} {z : Dart A}
    {u : V} {v : Y} {w : W} {i j : Bool}

theorem Paired.compose (h : Paired p q M N a b x y) (d : Paired q l N O b c y z) :
    Paired p l M O a c x z :=
  ⟨h.pair.trans d.pair,h.out.trans d.out,h.back.trans d.back⟩

theorem Compare.locate (h : Compare p q r s M N a b u v i) (inj : Inject b)
    (m : site p x = u) (d : key p a x = key q b y) : site q y = v := by
  apply inj
  rw [← h.root,← m]
  exact (Prod.mk.inj d).1.symm

theorem Compare.follow (d : Compare q l s t N O b c v w j) (k : Inject (key l c))
    {z' : Dart A} (root : site q y = v)
    (h : key q b y = key l c z) (u : key q b (s y) = key l c z') : neighbors t j z z' := by
  obtain ⟨a,b,l,f,r⟩ := d.around _ root
  rwa [k (l.pair.symm.trans h),k (f.symm.trans u)] at r

theorem Compare.compose (h : Compare p q r s M N a b u v i)
    (d : Compare q l s t N O b c v w j)
    (inj : Inject b) (k : Inject (key l c)) (tail : ∀ x, site p (r x) = site p x) :
    Compare p l r t M O a c u w (i ^^ j) := by
  refine ⟨h.root.trans d.root,?_,?_⟩
  · intro x m
    obtain ⟨y,y',a,f,e⟩ := h.around x m
    have m1 := h.locate inj m a.pair
    have m2 := h.locate inj ((tail x).trans m) f
    obtain ⟨z,_,b,_⟩ := d.around y m1
    obtain ⟨z',_,b',_⟩ := d.around y' m2
    refine ⟨z,z',a.compose b,f.trans b'.pair,?_⟩
    cases i
    · change s y = y' at e
      subst y'
      rw [Bool.false_xor]
      exact d.follow k m1 b.pair b'.pair
    change s y' = y at e
    subst y
    have g := d.follow k m2 b'.pair b.pair
    cases j <;> exact g
  intro z m
  obtain ⟨y,w,q⟩ := d.onto _ m
  obtain ⟨x,b,h⟩ := h.onto _ w
  exact ⟨_,b,h.trans q⟩

end Reach.Naming
