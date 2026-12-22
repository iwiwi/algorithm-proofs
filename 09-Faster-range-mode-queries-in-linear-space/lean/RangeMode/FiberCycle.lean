module

public import RangeMode.FiberCover

@[expose] public section

namespace RangeMode.Fiber
open Probe Packed Thin Digits

namespace Graph
namespace Core
variable {g : Graph} {d : Nat}

theorem no_two {z : g.Core d} {k r x : Nat} (hs : g.Local k) (hr : 3*r+4 < k)
    (hx : z.reach r x) {a b : Nat} (ha : a ∈ g.atV x z.E) (hb : b ∈ g.atV x z.E)
    (hu : ¬z.tree a) (hv : ¬z.tree b) : a=b := by
  apply Classical.byContradiction; intro hn
  obtain ⟨u,hx',_,hl⟩ := z.start.add hx
  obtain ⟨v,ha',h₁,hm⟩ := u.add (extend hx ha)
  obtain ⟨w,hb',h₂,hq⟩ := v.add (extend hx hb)
  have ht : x ∈ w.V := h₂ (h₁ hx')
  have hp {e : Nat} (he : e ∈ g.atV x z.E) (hf : g.nbr x e ∈ w.V) :
      e < g.N ∧ g.u e ∈ w.V ∧ g.v e ∈ w.V := by
    obtain ⟨he,hx⟩ := touch.mp he
    refine ⟨(z.ok _ he).1,?_⟩
    rcases ends hx with ⟨h₃,h₄⟩|⟨h₃,h₄⟩ <;> simp [h₃,h₄,ht,hf]
  have hne : (a::b::w.E).Nodup := by
    have hna : a ∉ w.E := fun h => hu (w.ok _ h).2.2.2
    have hnb : b ∉ w.E := fun h => hv (w.ok _ h).2.2.2
    simp [hn,hna,hnb,w.uniq]
  have hh (e : Nat) (he : e ∈ a::b::w.E) : e < g.N ∧ g.u e ∈ w.V ∧ g.v e ∈ w.V := by
    rcases List.mem_cons.mp he with rfl|he
    · exact hp ha (h₂ ha')
    rcases List.mem_cons.mp he with rfl|he
    · exact hp hb hb'
    obtain ⟨he,h₃,h₄,_⟩ := w.ok e he; exact ⟨he,h₃,h₄⟩
  change u.E.length ≤ 0+r at hl
  have hg := hs _ _ hne (by simp only [List.length_cons]; omega) hh
  have := w.len
  simp only [List.length_cons] at hg; omega

def child (z : g.Core d) (x e : Nat) := g.nbr x e ≠ z.root ∧
  z.parent (g.nbr x e) = e

theorem two_cases {z : g.Core d} {x e : Nat} (he : e ∈ g.atV x z.E)
    (hn : ¬ z.child x e) (ht : z.tree e) : z.parent x=e := by
  obtain ⟨y,hy,hy',hp⟩ := ht
  have hh : y=x ∨ y=g.nbr x e := by
    unfold touches at hy
    rcases ends (touch.mp he).2 with h|h <;> omega
  rcases hh with rfl|rfl
  · exact hp
  exact False.elim (hn ⟨hy',hp⟩)

end Core
end Graph

end RangeMode.Fiber
