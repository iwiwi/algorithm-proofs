module

public import RangeMode.FiberTree

@[expose] public section

namespace RangeMode.Fiber
open Probe Packed Thin Digits

namespace Graph
namespace Core
variable {g : Graph} {d : Nat}

def tree (z : g.Core d) (e : Nat) := ∃ x, g.touches x e ∧ x ≠ z.root ∧ z.parent x=e

structure Cover (z : g.Core d) where
  E : Bag
  V : Bag
  src : z.root ∈ V
  uniq : E.Nodup
  len : V.length = E.length+1
  ok : ∀ e ∈ E, e < g.N ∧ g.u e ∈ V ∧ g.v e ∈ V ∧ z.tree e

def start (z : g.Core d) : z.Cover where
  E := []
  V := [z.root]
  src := by simp
  uniq := by simp
  len := rfl
  ok := by simp

namespace Cover
variable {z : g.Core d}

theorem join (v : z.Cover) {x e : Nat} (he : e ∈ g.atV x z.E)
    (h₀ : x ≠ z.root) (hp : z.parent x = e) (hv : g.nbr x e ∈ v.V) :
    ∃ w : z.Cover, x ∈ w.V ∧ v.V ⊆ w.V ∧ w.E.length ≤ v.E.length+1 := by
  by_cases h : x ∈ v.V
  · exact ⟨v,h,fun _ hh => hh,Nat.le_succ _⟩
  obtain ⟨ht,hx⟩ := touch.mp he
  have ha := ends hx
  have hn : e ∉ v.E := by
    intro hg
    obtain ⟨_,hu,hw,_⟩ := v.ok e hg
    rcases ha with ⟨ha,_⟩ | ⟨ha,_⟩ <;> apply h <;> rw [← ha] <;> assumption
  have hh (b : Nat) (hb : b ∈ e::v.E) :
      b < g.N ∧ g.u b ∈ x::v.V ∧ g.v b ∈ x::v.V ∧ z.tree b := by
    rcases List.mem_cons.mp hb with rfl|hb
    · refine ⟨(z.ok _ ht).1,?_,?_,⟨x,hx,h₀,hp⟩⟩
      · rcases ha with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> simp [h₁,h₂,hv]
      · rcases ha with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> simp [h₁,h₂,hv]
    · obtain ⟨hm,hu,hw,hd⟩ := v.ok _ hb
      exact ⟨hm,List.mem_cons_of_mem x hu,List.mem_cons_of_mem x hw,hd⟩
  exact ⟨⟨e::v.E,x::v.V,List.mem_cons_of_mem _ v.src,List.nodup_cons.mpr ⟨hn,v.uniq⟩,
    by simpa using v.len,hh⟩,List.mem_cons_self,fun _ h => List.mem_cons_of_mem _ h,Nat.le_refl _⟩

theorem add (v : z.Cover) {r x : Nat} (h : z.reach r x) :
    ∃ w : z.Cover, x ∈ w.V ∧ v.V ⊆ w.V ∧ w.E.length ≤ v.E.length+r := by
  induction r generalizing x with
  | zero =>
    rw [reach] at h
    exact ⟨v,h.symm ▸ v.src,fun _ hh => hh,Nat.le_refl _⟩
  | succ r ih =>
    by_cases hx : x=z.root
    · exact ⟨v,hx.symm ▸ v.src,fun _ hh => hh,Nat.le_add_right _ _⟩
    obtain ⟨he,hd⟩ := z.near _ _ h hx
    obtain ⟨w,hw,hs,hl⟩ := ih hd
    obtain ⟨u,hu,hs',hl'⟩ := w.join he hx rfl hw
    exact ⟨u,hu,fun _ h => hs' (hs h),by omega⟩

end Cover

end Core
end Graph

end RangeMode.Fiber
