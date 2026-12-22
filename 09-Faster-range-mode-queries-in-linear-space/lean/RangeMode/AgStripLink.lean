module

public import RangeMode.AgStripPlan

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Thin

def issueCount (a : Band.Params) := a.common.Q*a.G

structure LinkSafe (a : Band.Params) (j : Nat) (v : Tint.Link) : Prop where
  first : v.first<patternCount a*a.G
  other : v.other<patternCount a*a.G
  third : v.third<a.cuts j*2
  shift : v.shift≤a.N

theorem issue_pair (a : Band.Params) : issueCount a=a.G*a.Q := by
  rw [issueCount,a.eq_q,Nat.mul_comm]

theorem issue_space (a : Band.Params) : issueCount a≤a.W := by
  simpa [issue_pair] using a.Garea (show 0≤60 by decide)

theorem issue_parts {a : Band.Params} {k : Nat} (hk : k<issueCount a) :
    k/a.common.Q<a.G ∧ k%a.common.Q<a.common.Q := by
  have hp : 0<a.common.Q := Nat.lt_of_lt_of_le a.common.a.dp a.common.dq
  exact ⟨(Nat.div_lt_iff_lt_mul hp).mpr (by rw [Nat.mul_comm]; exact hk),Nat.mod_lt _ hp⟩

theorem issue_anchor {a : Band.Params} {k : Nat} (hk : k<issueCount a) :
    a.core.b.anchor (k%a.common.Q)<a.G :=
  anchor_valid (Nat.lt_of_lt_of_eq (issue_parts hk).2 a.eq_q)

variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {x y j k d : I → Nat} {hi : ∀ i, j i<(a i).u} {v : I → Tint.Link}

theorem StripPlan.addrBound (_h : StripPlan e a A j hi) (r : Bool)
    (i : I) {x y : Nat} (hx : x<(a i).G) (hy : y<(a i).G) :
    ((a i).strip (j i) (hi i)).addr ((a i).common.P (A i)) r x y<patternCount (a i)*(a i).G := by
  let z := Geometry.strip (a i) (j i) (hi i)
  exact Digits.pair_lt (pattern_lt z (A i) r ((z.grid.z r).left x y)
    ((z.grid.z r).right x y)) (z.right_lt r hx hy)

theorem StripPlan.addr (h : StripPlan e a A j hi) (r : Bool)
    (hx : Know e x) (hu : ∀ i, x i<(a i).G) (hy : Know e y) (hw : ∀ i, y i<(a i).G) :
    Eval e (fun i => ((a i).strip (j i) (hi i)).addr ((a i).common.P (A i)) r (x i) (y i))
      (fun i => edgeWork (a i) 9) := by
  let z i := Geometry.strip (a i) (j i) (hi i)
  have hv := h.right r hx hy
  have hp := h.pattern r (h.left r hx hy) (fun i => (z i).left_lt r (hu i) (hw i))
    hv (fun i => (z i).right_lt r (hu i) (hw i))
  apply hp.letVal
  intro g hf ht
  have u := h.pull hf
  exact ((ht.addr.pair (hv.pull hf).addr u.G.addr u.room).know
    (u.nat (fun i => Nat.le_trans (Nat.le_of_lt (h.addrBound r _ (hu i) (hw i)))
      (Nat.le_trans (large_limit _) (a i).QN)))).eval _

theorem StripPlan.slot (h : StripPlan e a A j hi) (left : Bool) (hx : Know e x)
    (hu : ∀ i, x i<(a i).common.Q) :
    Know e (fun i => ((a i).strip (j i) (hi i)).slot left (x i)) := by
  have hs := h.stride h.levelNo
  have hp : Know e (fun i => Band.Strip.point left (x i)) := by
    cases left
    · exact hx.sub h.room.one
    exact hx
  have hv := hx.div hs
  apply (hv.addr.pair (hv.sub (hp.div hs)).addr h.room.two.addr h.room).know
  apply h.broad
  intro i
  have ht := (Band.Strip.filter_ok (hu i) ((a i).strip (j i) (hi i))
    ((a i).common.P (A i)) left).1
  change _ < (a i).cuts (j i)*2 at ht
  exact Nat.le_trans (Nat.le_of_lt ht)
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans (cutsQ _ (Nat.le_of_lt (hi i))) (a i).QN))
      (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by decide)))

structure LinkData (e : Env I) (a : I → Band.Params) (j : I → Nat) (v : I → Tint.Link) : Prop where
  safe : ∀ i, LinkSafe (a i) (j i) (v i)
  first : Eval e (fun i => (v i).first) (fun i => edgeWork (a i) 9)
  other : Eval e (fun i => (v i).other) (fun i => edgeWork (a i) 9)
  third : Know e (fun i => (v i).third)
  shift : Know e (fun i => (v i).shift)

theorem StripPlan.route (h : StripPlan e a A j hi) (left : Bool)
    (hd : Know e d) (hk : Know e k) (hu : ∀ i, k i<issueCount (a i)) :
    LinkData e a j (fun i => ((a i).strip (j i) (hi i)).route
      ((a i).common.P (A i)) left (d i) (k i)) := by
  let v i := k i%(a i).common.Q
  let w i := (a i).core.b.anchor (v i)
  let x i := if left then w i else k i/(a i).common.Q
  let y i := if left then k i/(a i).common.Q else w i
  have hv := hk.mod h.commonQ
  have hw := h.anchor hv
  have hh := hk.div h.commonQ
  have hx : Know e x := by unfold x; cases left <;> assumption
  have hy : Know e y := by unfold y; cases left <;> assumption
  have h₁ (i) : x i < (a i).G := by
    cases left
    · exact (issue_parts (hu i)).1
    exact issue_anchor (hu i)
  have h₂ (i) : y i < (a i).G := by
    cases left
    · exact issue_anchor (hu i)
    exact (issue_parts (hu i)).1
  refine ⟨?_,h.addr left hx h₁ hy h₂,h.addr (!left) hx h₁ hy h₂,
    h.slot left hv (fun i => (issue_parts (hu i)).2),h.cut hx h₁ hy h₂ hd⟩
  intro i
  exact ⟨h.addrBound left i (h₁ i) (h₂ i),h.addrBound (!left) i (h₁ i) (h₂ i),
    (Band.Strip.filter_ok (issue_parts (hu i)).2 ((a i).strip (j i) (hi i))
      ((a i).common.P (A i)) left).1,h.cutBound i (x i) (y i) (d i)⟩

theorem LinkData.write (h : LinkData e a j v) (he : Room e) (s : I → Nat) :
    Writes e (fun _ => 4) (fun i => (v i).words) (fun i => edgeWork (a i) 9) s := by
  apply (((Writes.single he h.first).join (Writes.single he h.other)).join
    ((Writes.single he (h.third.eval _)).join (Writes.single he (h.shift.eval _)))).congr
  intro i k hk; change k<4 at hk
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl <;> rfl

end RangeMode.AG
