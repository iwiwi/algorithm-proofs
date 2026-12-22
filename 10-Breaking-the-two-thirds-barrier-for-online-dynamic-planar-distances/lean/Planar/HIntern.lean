module
public import Planar.HNumber

@[expose] public section

namespace Planar.SCPU.Heap
open Cell

variable {K n i j : Nat} {s : Store} {p : Names} {x y : Cell} {z : Int}

theorem Room.can (h : Room K s p 3) (v : p.edge x) (d : x ≠ nil) :
    Can K s (p.node x) := by
  obtain ⟨q,a,b⟩ := h.make v d
  have g := h.2
  refine ⟨h.fits,h.1.range v.1,h.1.range v.2,?_,
    a.ok.fits (Nat.le_trans a.load g),b.addr a.ok⟩
  intro l;have m := h.1.capacity;rw [l,List.length_nil] at m;unfold load at g;omega

theorem Room.can_link (h : Room K s p 3) (v : Ptr p i x) (w : Ptr p j y) :
    Can K s ⟨.link,i,j⟩ := by
  rw [v.2,w.2];exact h.can (x:=pair x y) ⟨v.1,w.1⟩ (by intro;contradiction)

theorem Room.num_safe {z : Int} (h : Room K s p (3*(chain z).length)) :
    SafeNum K s z := by
  rw [chain] at h
  rw [SafeNum]
  by_cases g : z = 0
  · subst z
    rw [dite_eq_left rfl,List.length_singleton,Nat.mul_one] at h
    rw [dite_eq_left rfl]
    have r := h.can (x:=atom 0) ⟨.inl (by simp [lhs]),.inl rfl⟩ (by intro;contradiction)
    simpa [Names.node,material,lhs,rhs,tag,h.1.null] using r
  simp only [dite_eq_right g,List.length_cons,Nat.mul_add,Nat.mul_one] at h ⊢
  have u : Room K s p (3*(chain (up z)).length) := h.less (by omega)
  obtain ⟨q,d,b⟩ := u.number_exact
  have w : Room K (s.number (up z)).1 q 3 := h.after d (by omega)
  have r := w.can (x:=atom z) ⟨by rw [lhs,ite_eq_right g];exact b.1,.inl rfl⟩ (by intro;contradiction)
  simp only [Names.node,material,lhs,rhs,tag,ite_eq_right g,w.1.null,←b.2] at r
  exact ⟨Room.num_safe u,r⟩
termination_by z.natAbs
decreasing_by exact up_lt g

theorem Room.embed (h : Room K s p (3*x.weight)) :
    Builds K s p (3*x.weight) (s.embed x) x ∧ SafeInput K s x := by
  induction x generalizing s p with
  | nil => exact ⟨Builds.keep h.1 (Ptr.ofNil h.1) _,h.fits⟩
  | atom z => exact ⟨h.number,(h.less (Nat.mul_le_mul_left 3 (bit_count z))).num_safe⟩
  | pair x y l r =>
    rw [weight] at h
    rw [Store.embed,SafeInput,weight]
    obtain ⟨⟨q,a,b⟩,e⟩ := l (h.less (by omega))
    obtain ⟨⟨u,d,f⟩,k⟩ := r (h.after a (by omega))
    have v := a.thenDo d
    have m : Room K _ _ 3 := h.after v (by omega)
    exact ⟨v.also (m.link (d.lift b) f) (by omega),e,k,m.can_link (d.lift b) f⟩

theorem Room.input (v : Ptr p s.root x) {a b : Nat} (h : Room K s p (io a b)) :
    Builds K s p (io a b) (s.input a b) (args x a b) ∧ SafeArgs K s a b := by
  let y := pair (nat a) (nat b)
  have r : 3*y.weight + 3 = io a b := by simp only [io,y,nat,weight];omega
  obtain ⟨⟨q,d,t⟩,u⟩ := (h.less (show 3*y.weight ≤ io a b by omega)).embed
  have m := h.after d (Nat.le_of_eq r)
  exact ⟨d.also (m.link (d.lift v) t) (Nat.le_of_eq r),u,m.can_link (d.lift v) t⟩

end Planar.SCPU.Heap
