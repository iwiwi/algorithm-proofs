module

public import RangeMode.FamilyPass

@[expose] public section

namespace RangeMode.Family
open Probe Packed Thin Digits Deep

open Deep.Sim

def matchAll (p : Sim) (C : Nat) (pick seeds : Vec) (i j : Nat) : List Nat → Mem → Work Vec
  | [],_ => ⟨p.all,16+16*p.A⟩
  | w::ws,m =>
    let prev := matchAll p C pick seeds i j ws (view m ((pool p C).stepSize w))
    Work.charge (128+prev.time) (pass p C w pick (seeds w) m i j prev.val)

theorem chain_spec {p : Sim} {C i j : Nat} {X Y X' Y' : Book} {pick seeds : Vec} {ws : List Nat} {m : Mem}
    (hw : p.safe ws) (hx : p.Fits X) (hy : p.Fits Y)
    (h₁ : (pool p C).Fits X') (h₂ : (pool p C).Fits Y')
    (hx' : Covers p C pick X X') (hy' : Covers p C pick Y Y')
    (hz : ∀ w ≤ p.t, seeds w = p.seedAt w X Y i j)
    (hm : Agrees ((pool p C).space ws) m ((pool p C).image X' Y' ws)) (hi : i < p.G) (hj : j < p.G) :
    let u := matchAll p C pick seeds i j ws m
    p.Live (X i) (Y j) u.val ∧ 2^(head ws)*p.miss (X i) (Y j) u.val ≤ 6*p.D ∧
    (head ws = p.t → p.Equal (X i) (Y j) u.val) ∧ u.time ≤ p.time ws := by
  induction ws generalizing m with
  | nil =>
    have := p.start (X i) (Y j)
    have := p.ht
    simp only [head,matchAll,Nat.pow_zero,Nat.one_mul,all_live,true_and,time,List.length_nil,
      Nat.zero_mul,Nat.add_zero]
    exact ⟨by omega,fun h => False.elim (by omega),Nat.le_refl _⟩
  | cons w ws ih =>
    rw [safe] at hw
    obtain ⟨hs,hu,_,ht⟩ := ih hw.2.2 (right_part hm)
    obtain ⟨ha,hb,hc,hd⟩ := pass_spec hw.1 hx hy h₁ h₂ hx' hy' (left_part hm) hi hj hs (slope hw.2.1 hu)
    rw [matchAll,head,hz w hw.1.hi]
    refine ⟨ha,hb,hc,?_⟩
    simp only [time,List.length_cons,Work.charge] at ht ⊢
    rw [Nat.succ_mul ws.length]
    omega

theorem match_ok {p : Sim} {C i j : Nat} {X Y X' Y' : Book} {pick seeds : Vec} {ws : List Nat} {m : Mem}
    (hw : p.safe ws) (hl : head ws = p.t) (hx : p.Fits X) (hy : p.Fits Y)
    (h₁ : (pool p C).Fits X') (h₂ : (pool p C).Fits Y')
    (hx' : Covers p C pick X X') (hy' : Covers p C pick Y Y')
    (hz : ∀ w ≤ p.t, seeds w = p.seedAt w X Y i j)
    (hm : Agrees ((pool p C).space ws) m ((pool p C).image X' Y' ws)) (hi : i < p.G) (hj : j < p.G) :
    let u := matchAll p C pick seeds i j ws m
    (∀ r < p.A, u.val r < 2^p.t) ∧ p.Equal (X i) (Y j) u.val ∧ u.time ≤ p.time ws := by
  obtain ⟨hs,_,he,ht⟩ := chain_spec hw hx hy h₁ h₂ hx' hy' hz hm hi hj
  exact ⟨hs.bound,he hl,ht⟩

end RangeMode.Family
