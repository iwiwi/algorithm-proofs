module

public import RangeMode.TwinSignal

@[expose] public section

namespace RangeMode.Twin
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

namespace Grid

def types (p : Grid) := p.s.z.types
def entries (p : Grid) := p.s.delay*p.types*p.s.contexts
def volume (p : Grid) := p.entries*p.bins.size

def bank (p : Grid) (P : Prefixes) (rev : Bool) : Mem :=
  pack p.bins.size fun u =>
    let q := u%p.s.contexts
    let v := q/p.s.seeds/p.s.rad/p.s.rad
    let l := u/p.s.contexts/p.types
    let c := u/p.s.contexts%p.types
    p.bins.store ((p.z rev).lookup P l v c) (p.s.pane P 0 (!rev) q)

def address (p : Grid) (P : Prefixes) (rev : Bool) (g h z : Nat) :=
  let u := (p.z rev).left g h
  let v := (p.z rev).right g h
  let l := p.phase P rev u v
  let c := p.a.cut P g h z
  let m := p.s.modulus P g h c
  let t := p.s.salt P 0 g h c
  pair p.s.contexts (pair p.types l ((p.z rev).code P l u v)) (p.s.code v m (c%m) t)

theorem assigned {p : Grid} {P : Prefixes} {rev : Bool} {g h : Nat} {a : Mem}
    (ha : Agrees p.volume a (p.bank P rev)) (hg : g < p.G) (hh : h < p.G)
    (he : g ≤ h) (hl : p.lost P g h = false) (z : Nat) :
    Agrees p.bins.size (view a (p.address P rev g h z*p.bins.size))
      (if rev then p.lmem P g h z else p.rmem P g h z) := by
  let u := (p.z rev).left g h
  let v := (p.z rev).right g h
  let l := p.phase P rev u v
  let c := p.a.cut P g h z
  let m := p.s.modulus P g h c
  let t := p.s.salt P 0 g h c
  have hv : v < p.G := by unfold v Zone.right; split <;> assumption
  have hm : 0 < m ∧ m < p.s.rad := mod_range p.s.ηp _ _ _ _
  have hi := Nat.lt_trans (Nat.mod_lt c hm.1) hm.2
  have ht : t < p.s.seeds := seed_bound ..
  have hc : p.s.code v m (c%m) t < p.s.contexts :=
    pair_lt (pair_lt (pair_lt hv hm.2) hi) ht
  have hd : (p.z rev).code P l u v < p.types := (p.z rev).code_lt ..
  have hx : p.address P rev g h z < p.entries :=
    pair_lt (pair_lt (phase_spec he hl rev).1 hd) hc
  have hh' := pack_at ha hx
  unfold bank at ha
  dsimp only [address,Screen.pane] at hh'
  simp only [c,m,t,u,v,l] at hc hd ht hi hm hh'
  simp only [pair_fst hc,pair_snd hc,pair_fst hd,pair_snd hd] at hh'
  simp only [Screen.code,pair_fst ht,pair_snd ht,pair_fst hi,pair_snd hi,
    pair_fst hm.2,pair_snd hm.2] at hh'
  cases rev <;> exact hh'

end Grid

end RangeMode.Twin
