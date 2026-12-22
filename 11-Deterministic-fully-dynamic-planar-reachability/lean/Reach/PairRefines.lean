module
public import Reach.PairNecessary

@[expose] public section

/-! Every face of a compatible extension stays inside each individual cut. The proof checks the successor from every dart, including the cutting endpoints. -/
namespace Reach.Chords
open Wagner Flux Tape
variable {X Y : Type} {a b c d x y z : X} {f g : X → X}
  {s t u : Rig X}

theorem Ext.fixed (e : Ext s t) (p : Fresh s t x) : t.face x = s.face (t.t x) := by
  rw [Rig.face,Rig.face,e.same,Function.comp_apply,Function.comp_apply,(e.flip p).1]

theorem Ext.unchanged (e : Ext s t) (p : ¬Fresh s t x) : t.face x = s.face x := by
  rw [Rig.face,Rig.face,e.same,Function.comp_apply,Function.comp_apply,e.same_at p]

theorem Ext.at (e : Ext s t) (h : Fresh s t a) :
    t.face a = cut s t a a ∧ t.face (t.t a) = cut s t a (t.t a) := by
  rw [e.fixed h,e.fixed (e.flip h),t.inv,cut,twist,twist,trade_left,trade_right]
  exact ⟨rfl,rfl⟩

theorem cut_else (h : x ≠ a) (k : x ≠ t.t a) : cut s t a x = s.face x := by
  rw [cut,twist,trade_else h k]

theorem off (h : x ≠ a) (k : x ≠ t.t a) : t.t x ≠ a ∧ t.t x ≠ t.t a :=
  ⟨fun z => k ((t.inv _).symm.trans (congrArg t.t z)),fun z => h (t.mate z)⟩

theorem Ext.inside (e : Ext s t) (k : Compatible s t) (p : Fresh s t a) (x : X) :
    Orbit (cut s t a) x (t.face x) := by
  by_cases w : x=a
  · rw [w,(e.at p).1]; exact orbit_edge ..
  by_cases v : x=t.t a
  · rw [v,(e.at p).2]; exact orbit_edge ..
  by_cases u : Fresh s t x
  · rw [e.fixed u,←cut_else (off w v).1 (off w v).2]
    exact (k.free p u w v).step rfl
  rw [e.unchanged u,←cut_else w v]
  exact orbit_edge ..

theorem Ext.refines (e : Ext s t) (k : Compatible s t) (p : Fresh s t a) (h : Orbit t.face x y) :
    Orbit (cut s t a) x y :=
  h.expand (fun z w q => (show t.face z = w from q) ▸ e.inside k p z)

theorem smaller_info (p : Fresh s (t.unpair a) x) :
    x ≠ a ∧ x ≠ t.t a ∧ Fresh s t x ∧ (t.unpair a).t x = t.t x := by
  have v : x ≠ a := fun h => p.2 (h.symm ▸ t.unpair_l a)
  have w : x ≠ t.t a := fun h => p.2 (h.symm ▸ t.unpair_r a)
  exact ⟨v,w,⟨p.1,by rw [←t.unpair_other v w]; exact p.2⟩,t.unpair_other v w⟩

theorem Compatible.less (q : Compatible s t) (a : X) : Compatible s (t.unpair a) := by
  constructor
  · intro x p
    obtain ⟨_,_,m,d⟩ := smaller_info p
    rw [d]; exact q.coface m
  intro x y p k h n
  obtain ⟨_,_,m,d⟩ := smaller_info p
  obtain ⟨_,_,u,v⟩ := smaller_info k
  rw [d] at n
  rw [cut,d,v]
  exact q.free m u h n

end Reach.Chords
