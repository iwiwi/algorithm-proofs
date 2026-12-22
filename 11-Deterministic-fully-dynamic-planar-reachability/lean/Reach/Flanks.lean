module
public import Reach.PortCycle

@[expose] public section

/-! Match a port using only the adjacent corners of the original
logical embedding and the names of the radial endpoints. -/
namespace Reach.Ports
open Flux Tape Thirds Naming
variable {V F E Y K J : Type} {f : Frame V F E} {q : Frame Y K J}
    {M : Signal (Dart E)} {N : Signal (Dart J)}
    {a : Dart E → Nat} {b : Dart J → Nat}
    {x : Dart E} {y : Dart J} {t : Bool}

structure SamePort (f : Frame V F E) (q : Frame Y K J)
    (M : Signal (Dart E)) (N : Signal (Dart J)) (a : Dart E → Nat) (b : Dart J → Nat)
    (x : Dart E) (y : Dart J) (t : Bool) : Prop where
  tag : a x = b y
  far : a (twin x) = b (twin y)
  out : M x = N y
  back : M (twin x) = N (twin y)
  next : a (f.r x) = b (q.prevOrNext t y)
  prev : a (f.prev x) = b (q.prevOrNext (!t) y)

namespace SamePort
variable (e : SamePort f q M N a b x y t) (i : Inject a) (j : Inject b)
include e

theorem center :
    Paired f.ends q.ends (f.dir M) (q.dir N) a b (f.rad x) (q.rad y) := by
  refine ⟨Prod.ext ?_ ?_,e.out,e.back⟩
  · change a (site f.ends (f.rad x)) = b (site q.ends (q.rad y))
    rw [f.site_rad,q.site_rad,e.tag]
  · change a (site f.ends (f.rad (twin x))) = b (site q.ends (q.rad (twin y)))
    rw [f.site_rad,q.site_rad,e.far]

theorem adjacent (s : Bool) :
    a (f.prevOrNext s x) = b (q.prevOrNext (t ^^ s) y) := by
  cases s
  · simpa [Frame.prevOrNext] using e.next
  simpa [Frame.prevOrNext] using e.prev

include i j

theorem fixed : f.r x = x ↔ q.r y = y := by
  rw [← q.is_single t]
  exact ⟨fun k => j (e.next.symm.trans ((congrArg a k).trans e.tag)),
    fun k => i (e.next.trans ((congrArg b k).trans e.tag.symm))⟩

theorem small : f.r (f.r x) = x ↔ q.r (q.r y) = y := by
  rw [← f.is_double false,← q.is_double t]
  exact ⟨fun k => j (e.next.symm.trans ((congrArg a k).trans e.prev)),
    fun k => i (e.next.trans ((congrArg b k).trans e.prev.symm))⟩

theorem pairs (s : Bool) : Paired f.ends q.ends (f.dir M) (q.dir N) a b
    (f.sideSlot s x) (q.sideSlot (t ^^ s) y) := by
  by_cases h : f.r x = x
  · rw [f.one_slot h,q.one_slot ((e.fixed i j).mp h)]
    exact e.center
  obtain ⟨u,v,w,z⟩ := f.slot_info h s M
  obtain ⟨m,n,h,k⟩ := q.slot_info (mt (e.fixed i j).mpr h) (t ^^ s) N
  exact ⟨by simp only [key,Naming.first,u,v,m,n,e.tag,e.adjacent],w.trans h.symm,z.trans k.symm⟩

theorem forward :
    Paired f.ends q.ends (f.dir M) (q.dir N) a b (f.rot (f.rad x)) (q.sideSlot t y) := by
  have h := e.pairs i j false
  rw [Bool.xor_false] at h; exact h

theorem backward :
    Paired f.ends q.ends (f.dir M) (q.dir N) a b (f.undo (f.rad x)) (q.sideSlot (!t) y) := by
  have h := e.pairs i j true
  rw [Bool.xor_true] at h; exact h

end SamePort
end Reach.Ports
