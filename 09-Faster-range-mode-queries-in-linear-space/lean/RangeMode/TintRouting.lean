module

public import RangeMode.TintCatalog

@[expose] public section

namespace RangeMode.Tint
open Probe Packed Thin Digits Deep Fringe Ladder Meet Clip Sweep

namespace Catalog

variable {z : Catalog} {u : Family} {a : Mem} {i : Nat}

def X (z : Catalog) (a : Mem) (d : Link) := view (z.Apos a) (d.first*z.p.big)
def Y (z : Catalog) (a : Mem) (d : Link) :=
  switched z.p (view (z.Bpos a) (d.other*extended z.p)) (z.header a) d.shift
def V (z : Catalog) (a : Mem) (d : Link) := view (z.Fpos a) (d.third*z.p.smallCap)

theorem salt_eq (hm : Agrees z.words a (z.write u)) :
    z.saltsAt a = z.salts u := by
  funext j
  rw [saltsAt,header,left_part (right_part (right_part hm)) _ (Nat.mod_lt j z.p.gp),
    Int.toNat_natCast,salts,Nat.mod_mod]; rfl

theorem connect (hm : Agrees z.words a (z.write u)) (h : z.Valid u i) :
    Data (blend z.p z.R u.raw i) z.p (z.saltsAt a)
      (z.X a (u.route i)) (z.Y a (u.route i)) (z.V a (u.route i)) := by
  have hw := right_part (right_part (right_part hm))
  have ha := pack_at (left_part hw) h.first
  have hb := pack_at (left_part (right_part hw)) h.other
  have hv := pack_at (right_part (right_part hw)) h.third
  have ht := switched_ok (legal z.p z.R u.raw) hb (left_part (right_part hm)) (u.route i).shift
  rw [salt_eq hm]
  refine ⟨ha,ht,?_⟩
  dsimp only [strip] at hv
  rw [h.agree] at hv
  exact hv

theorem inputs {L l : Nat} (h : Range z.p z.R L)
    (hi : i < z.R) (hg : Register l z.p.t) (hj : (u.raw i).Good z.p l)
    (hm : Agrees z.words a (z.write u)) :
    Works (blend z.p z.R u.raw i) z.p (z.saltsAt a) := by
  rw [salt_eq hm]
  have hh := selected h hi (allowed h hi hg hj)
  constructor
  · intro j hl; rw [salts,Nat.mod_eq_of_lt hl]; exact hh.1 j hl
  · apply Nat.le_trans _ hh.2
    exact Nat.le_of_eq (total_congr fun j hl => by rw [salts,Nat.mod_eq_of_lt hl]; rfl)

theorem query_ok {L l : Nat} (h : Range z.p z.R L)
    (hi : i < z.R) (hg : Register l z.p.t) (hj : (u.raw i).Good z.p l)
    (hm : Agrees z.words a (z.write u)) (hv : z.Valid u i) (g : Vec) :
    let v := z.run a i g
    v.time ≤ 170000000000*z.p.B ∧
    ∀ k < z.p.span, (u.raw i).F k → (u.raw i).hit k → g k ≤ g v.val := by
  have hd := Link.get_eq (pack_at (left_part hm) hi)
  obtain ⟨ht,hx⟩ := Tint.query_ok (allowed h hi hg hj) (inputs h hi hg hj hm) (connect hm hv) g
  change (z.queryWith a (u.route i) g).time ≤ _ at ht
  simp only [run,hd]
  exact ⟨by have := z.p.bp; omega,fun _ hk hf he => hx _ hk hf (hit _ _ he)⟩

end Catalog

end RangeMode.Tint
