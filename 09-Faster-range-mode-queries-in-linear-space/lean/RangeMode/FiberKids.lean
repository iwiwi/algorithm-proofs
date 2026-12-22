module

public import RangeMode.FiberCycle

@[expose] public section

namespace RangeMode.Fiber
open Probe Packed Thin Digits

theorem distinct {x : Bag} {f : Data} (hn : x.Nodup)
    (hu : ∀ a ∈ x, ∀ b ∈ x, f a = f b → a=b) : (x.map f).Nodup := by
  induction x with
  | nil => simp
  | cons a x ih =>
    obtain ⟨hm,hn⟩ := List.nodup_cons.mp hn
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hn (fun _ ha _ hb => hu _ (by simp [ha]) _ (by simp [hb]))⟩
    intro hg
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hg
    exact hm ((hu _ (by simp [hb]) _ (by simp) he) ▸ hb)

namespace Graph
namespace Core
variable {g : Graph} {d : Nat}

theorem children {z : g.Core d} {k r x : Nat} (hs : g.Local k) (hr : 3*r+4 < k)
    (hx : z.reach r x) :
    ∃ vs : Bag, vs.Nodup ∧ d-1 ≤ vs.length ∧
      ∀ y ∈ vs, z.reach (r+1) y ∧ g.nbr y (z.parent y) = x := by
  classical
  let E := g.atV x z.E
  let f := fun e => decide (z.child x e)
  let A := E.filter f
  let B := E.filter fun e => !(f e)
  have he : E.Nodup := List.Nodup.sublist List.filter_sublist z.uniq
  have hd : d < E.length := z.deg _ (inside hx)
  have ha (e : Nat) (h : e ∈ A) : e ∈ E ∧ z.child x e := by
    simpa [A,f] using h
  have hb (e : Nat) (h : e ∈ B) : e ∈ E ∧ ¬z.child x e := by
    simpa [B,f] using h
  have hn : B.Nodup := List.Nodup.sublist List.filter_sublist he
  have hl : B.length ≤ 2 := by
    by_cases hu : ∃ e ∈ B, ¬z.tree e
    · obtain ⟨a,hu,hv⟩ := hu
      apply count_sub (y := [z.parent x,a]) hn
      intro e hm
      obtain ⟨h,hf⟩ := hb _ hm
      by_cases ht : z.tree e
      · exact List.mem_cons.mpr (Or.inl (two_cases h hf ht).symm)
      · exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr
          (no_two hs hr hx h (hb a hu).1 ht hv)))
    · apply count_sub (y := [z.parent x,0]) hn
      intro e hm
      obtain ⟨h,hf⟩ := hb _ hm
      have ht : z.tree e := Classical.byContradiction fun hh => hu ⟨_,hm,hh⟩
      exact List.mem_cons.mpr (Or.inl (two_cases h hf ht).symm)
  have hsum : A.length+B.length=E.length := halves _ _
  refine ⟨A.map (g.nbr x),?_,by rw [List.length_map]; omega,?_⟩
  · apply distinct (List.Nodup.sublist List.filter_sublist he)
    intro a h₁ b h₂ heq
    exact (ha a h₁).2.2.symm.trans (by rw [heq]; exact (ha b h₂).2.2)
  · intro y hy
    obtain ⟨e,h,rfl⟩ := List.mem_map.mp hy
    obtain ⟨hg,_,hf⟩ := ha e h
    exact ⟨extend hx hg,by rw [hf]; exact (symmetric (touch.mp hg).2).2⟩

end Core
end Graph

end RangeMode.Fiber
