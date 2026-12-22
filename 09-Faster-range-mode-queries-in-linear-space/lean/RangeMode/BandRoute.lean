module

public import RangeMode.BandFilters

@[expose] public section

namespace RangeMode.Band
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

namespace Strip
variable {q : Common} {z : Strip q} {P : Prefixes} {g h k : Nat}

variable {i j e : Nat} {left : Bool} {a : Mem}

theorem route_ok (hi : i < q.Q) (hj : j < q.Q) :
    let g := q.a.b.anchor i
    let h := q.a.b.anchor j
    (z.family P left e).route (id left i j q) =
      ⟨z.addr P left g h,z.addr P (!left) g h,z.slot left (endpoint left i j),q.a.cut P g h e⟩ := by
  cases left <;> simp [family,id,route,endpoint,pair_fst hi,pair_snd hi,pair_fst hj,pair_snd hj]

theorem linked (hij : i ≤ j) (hj : j < q.Q)
    (hl : z.grid.lost P (q.a.b.anchor i) (q.a.b.anchor j) = false) (left : Bool) (e : Nat) :
    z.cat.Valid (z.family P left e) (id left i j q) ∧
    (z.family P left e).raw (id left i j q)=
      z.raw P left (q.a.b.anchor i) (q.a.b.anchor j) e (block left i j/z.p.u) := by
  have hi := Nat.lt_of_le_of_lt hij hj
  have hg : q.a.b.anchor i < z.G := Frame.anchor_lt hi
  have hh : q.a.b.anchor j < z.G := Frame.anchor_lt hj
  have he : q.a.b.anchor i ≤ q.a.b.anchor j := Nat.div_le_div_right hij
  have ha := card_spec hg hh he hl left left
  have hb := card_spec hg hh he hl left (!left)
  have hv := filter_ok (v := endpoint left i j) (by unfold endpoint; split <;> assumption) z P left
  have hw : (z.grid.z left).right (q.a.b.anchor i) (q.a.b.anchor j) =
      q.a.b.anchor (endpoint left i j) := by cases left <;> rfl
  constructor
  · constructor
    · rw [route_ok hi hj]; exact ha.1
    · rw [route_ok hi hj]; exact hb.1
    · rw [route_ok hi hj]; exact hv.1
    · rw [route_ok hi hj]
      dsimp only [family]
      rw [hv.2,ha.2,hw]
  · rw [Tint.Family.raw,route_ok hi hj]
    dsimp only [family]
    rw [hv.2,ha.2,hb.2]; rfl

def scan (z : Strip q) (a : Mem) (left : Bool) (i j : Nat) (f : Vec) :=
  z.cat.run a (id left i j q) f

theorem scan_ok {A : List Nat} (hp : q.a.b.Monotone (q.P A)) (hij : i ≤ j) (hj : j < q.Q)
    (hl : z.grid.lost (q.P A) (q.a.b.anchor i) (q.a.b.anchor j) = false) (he : e < 4)
    (ha : Agrees z.cat.words a (z.cat.write (z.family (q.P A) left e))) (f : Vec) :
    let g := q.a.b.anchor i
    let h := q.a.b.anchor j
    let v := z.scan a left i j f
    v.time ≤ 170000000000*q.B ∧
    ∀ k, z.select (q.P A) (block left i j/z.p.u) k →
      z.grid.mask (q.P A) true h g k → q.a.free (q.P A) g k →
      z.grid.mask (q.P A) false g h k →
      q.a.b.quotient (q.P A) g k+q.a.cut (q.P A) g h e=q.a.b.quotient (q.P A) h k →
      f k ≤ f v.val := by
  obtain ⟨hv,hr⟩ := linked hij hj hl left e
  have hi := Nat.lt_of_le_of_lt hij hj
  have hg : q.a.b.anchor i ≤ q.a.b.anchor j := Nat.div_le_div_right hij
  have hh := (z.cat.scheduled z.range z.register _).2 _ ha _ (id_lt hi hj) hv
    (by rw [hr]; exact ready hp hg hl he) f
  rw [hr] at hh
  have ht : (z.scan a left i j f).time ≤ 170000000000*z.bins.B := hh.1
  rw [z.eqB'] at ht
  refine ⟨ht,?_⟩
  intro k hk h₁ h₂ h₃ h₄
  exact hh.2 k (Nat.lt_of_lt_of_le (Twin.Grid.limit h₁) (Nat.le_trans z.zone z.grid.sp))
    hk ((hit_iff hp).mpr ⟨h₁,h₂,h₃,h₄⟩)

end Strip

end RangeMode.Band
