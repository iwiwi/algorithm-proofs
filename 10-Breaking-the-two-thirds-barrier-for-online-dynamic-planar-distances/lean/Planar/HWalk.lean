module
public import Planar.HAction

@[expose] public section

namespace Planar.SCPU.Heap
open Cell

namespace Store
variable (s : Store)

end Store

variable {K i j k : Nat} {s : Store} {p : Names} {x y z : Cell}

theorem Room.single (h : Room K s p 6) (v : Ptr p i x) (w : Ptr p j y) :
    Builds K s p 6 (s.single i j) (pair x (pair y nil)) ∧ SafeSingle K s i j := by
  have l := h.less (show 3 ≤ 6 by decide)
  obtain ⟨q,d,u⟩ := l.link w (Ptr.ofNil h.1)
  have r := h.after d (show 3+3 ≤ 6 by decide)
  exact ⟨d.also (r.link (d.lift v) u) (by decide),l.can_link w (Ptr.ofNil h.1),
    r.can_link (d.lift v) u⟩

theorem Room.double (h : Room K s p 9) (v : Ptr p i x) (w : Ptr p j y) (u : Ptr p k z) :
    Builds K s p 9 (s.double i j k) (pair x (pair y (pair z nil))) ∧ SafeDouble K s i j k := by
  obtain ⟨⟨q,d,t⟩,a⟩ := (h.less (show 6 ≤ 9 by decide)).single w u
  have r := h.after d (show 6+3 ≤ 9 by decide)
  exact ⟨d.also (r.link (d.lift v) t) (by decide),a,r.can_link (d.lift v) t⟩

theorem Ptr.leaf (v : Ptr p i (pair x nil)) (h : Valid K s p) : s.count i = 0 := by
  rw [Store.count,ite_eq_left (((v.right h).zero h).mpr rfl)]

theorem Ptr.one (v : Ptr p i (pair x (pair y nil))) (h : Valid K s p) :
    s.count i = 1 ∧ Ptr p (s.frame i) x ∧ Ptr p (s.first i) y := by
  refine ⟨?_,v.left h,(v.right h).left h⟩
  rw [Store.count,ite_eq_right (fun e => by cases ((v.right h).zero h).mp e),
    ite_eq_left ((((v.right h).right h).zero h).mpr rfl)]

theorem Ptr.two (v : Ptr p i (pair x (pair y (pair z nil)))) (h : Valid K s p) :
    s.count i = 2 ∧ Ptr p (s.frame i) x ∧ Ptr p (s.first i) y ∧ Ptr p (s.second i) z := by
  refine ⟨?_,v.left h,(v.right h).left h,((v.right h).right h).left h⟩
  rw [Store.count,ite_eq_right (fun e => by cases ((v.right h).zero h).mp e),
    ite_eq_right (fun e => by cases (((v.right h).right h).zero h).mp e)]

end Planar.SCPU.Heap
