module

public import Interval.RegisterPages

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Registers

open Storage (after entry Account Banks Sees Pathway valid)

variable {u : Scale} {h : Heap τ} {m d : Nat}

theorem ArrayFit.fork (ok : ArrayFit u h) (d : Nat) (x : Point τ) (p q : Ptr τ) :
    Pointer (2*u.cap) d (Phys.fork h x p q).value := by
  change h.length ≤ 2*u.cap
  have := ok.limit
  omega

theorem ArrayFit.balance (ok : ArrayFit u h) (d : Nat) (x : Point τ) (p q : Ptr τ) :
    Pointer (2*u.cap) d (Phys.balance h x p q).value := by
  have := ok.limit
  unfold Phys.balance Phys.rotateL Phys.rotateR
  repeat' split
  all_goals
    simp only [Phys.twist,Phys.fork,Phys.push,Pointer,List.length_append,List.length_cons,
      List.length_nil]
    omega

theorem ArrayFit.join (ok : ArrayFit u h) (p q : Ptr τ) :
    Phys.ht h p + Phys.ht h q + 1 ≤ u.cap := by
  have := ok.limit
  have := ok.ht p
  have := ok.ht q
  omega

theorem ArrayFit.parent (ok : ArrayFit u h) (d : Nat) (x : Token τ) (t : Two τ)
    (l r : Rgn τ) : RegionFit u.cap d (Phys.parent h x t l r).value := by
  have := ok.limit
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  all_goals
    simp only [Phys.parent,Op.same,Phys.index,Phys.directory,Phys.pair,Phys.push,
      Pointer,List.length_append,List.length_cons,List.length_nil]
    omega

theorem ArrayFit.save (ok : ArrayFit u h) (d rank : Nat) (r : Rgn τ) (p : Ptr τ) :
    Pointer u.cap d (Phys.save h rank r p).value := by
  change h.length ≤ u.cap
  have := ok.limit
  omega

end Registers
end Engine
end Interval.Live
