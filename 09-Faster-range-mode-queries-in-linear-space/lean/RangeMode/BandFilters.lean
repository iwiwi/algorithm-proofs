module

public import RangeMode.BandOffset

@[expose] public section

namespace RangeMode.Band
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

namespace Strip
variable {q : Common} {z : Strip q} {P : Prefixes} {g h k : Nat}

/-- A right end at a grid cut uses the preceding block, with
the labels of the actual end. -/
def point (left : Bool) (v : Nat) := if left then v else v-1

def slot (z : Strip q) (left : Bool) (v : Nat) :=
  pair 2 (v/z.p.u) (v/z.p.u-point left v/z.p.u)

def filter (z : Strip q) (P : Prefixes) (left : Bool) (a : Nat) : Tint.Card :=
  ⟨z.select P (a/2-a%2),encode left P (q.a.b.anchor (a/2*z.p.u)) q⟩

theorem same (z : Strip q) (v : Nat) :
    q.a.b.anchor (v/z.p.u*z.p.u)=q.a.b.anchor v := by
  obtain ⟨d,hd⟩ := z.divides
  rw [Frame.anchor,Frame.anchor,hd,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
    Nat.mul_div_cancel _ z.p.hu]

theorem prior (z : Strip q) (left : Bool) (v : Nat) :
    point left v/z.p.u ≤ v/z.p.u ∧ v/z.p.u-point left v/z.p.u < 2 := by
  have h₀ : point left v ≤ v ∧ v ≤ point left v+1 := by unfold point; split <;> omega
  have h₁ := z.p.up (point left v)
  have h₂ : v/z.p.u < (point left v/z.p.u+1)+1 := by
    apply (Nat.div_lt_iff_lt_mul z.p.hu).mpr
    rw [Nat.succ_mul]
    have := z.p.hu; unfold Ladder.Span.hi at h₁; omega
  exact ⟨Nat.div_le_div_right h₀.1,by omega⟩

theorem filter_ok {v : Nat} (hv : v < q.Q) (z : Strip q) (P : Prefixes) (left : Bool) :
    z.slot left v < z.cat.F ∧ z.filter P left (z.slot left v) =
      ⟨z.select P (point left v/z.p.u),encode left P (q.a.b.anchor v) q⟩ := by
  obtain ⟨h₀,h₁⟩ := z.prior left v
  refine ⟨pair_lt (Ladder.Span.covers (by rw [z.eqQ]; exact hv)) h₁,?_⟩
  rw [filter,slot,pair_fst h₁,pair_snd h₁,z.same,
    Nat.sub_sub_self h₀]

def endpoint (left : Bool) (i j : Nat) := if left then i else j
def block (left : Bool) (i j : Nat) := point left (endpoint left i j)
def id (left : Bool) (i j : Nat) (q : Common) :=
  pair q.Q (q.a.b.anchor (endpoint (!left) i j)) (endpoint left i j)

def route (z : Strip q) (P : Prefixes) (left : Bool) (e i : Nat) : Tint.Link :=
  let v := i%q.Q
  let w := q.a.b.anchor v
  let g := if left then w else i/q.Q
  let h := if left then i/q.Q else w
  ⟨z.addr P left g h,z.addr P (!left) g h,z.slot left v,q.a.cut P g h e⟩

def family (z : Strip q) (P : Prefixes) (left : Bool) (e : Nat) : Tint.Family :=
  ⟨z.cards P left left,z.cards P left (!left),z.filter P left,z.route P left e⟩

theorem id_lt {i j : Nat} {left : Bool} (hi : i < q.Q) (hj : j < q.Q) :
    id left i j q < z.cat.R := by
  have h₁ : endpoint left i j < q.Q := by unfold endpoint; split <;> assumption
  have h₂ : endpoint (!left) i j < q.Q := by unfold endpoint; split <;> assumption
  rw [id,show z.cat.R=z.G*q.Q from Nat.mul_comm ..]
  exact pair_lt (Frame.anchor_lt h₂) h₁

end Strip

end RangeMode.Band
