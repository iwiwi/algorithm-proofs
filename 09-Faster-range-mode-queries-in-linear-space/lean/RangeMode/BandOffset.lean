module

public import RangeMode.BandLists

@[expose] public section

namespace RangeMode.Band
open Probe Packed Thin Digits Deep Fringe Ladder Sweep

namespace Strip
variable {q : Common} {z : Strip q} {P : Prefixes} {g h k : Nat}

def raw (z : Strip q) (P : Prefixes) (left : Bool) (g h e b : Nat) : Tint.Raw :=
  ⟨z.target P left g h,z.target P (!left) g h,z.select P b,
    encode left P ((z.grid.z left).right g h) q,encode left P ((z.grid.z (!left)).right g h) q,
    q.a.cut P g h e⟩

theorem flipped {left : Bool} {c : Nat} (hp : q.a.b.Monotone P) (hk : k < q.s.U) :
    encode left P ((z.grid.z (!left)).right g h) q k+c =
    encode left P ((z.grid.z left).right g h) q k ↔
    q.a.b.quotient P g k+c=q.a.b.quotient P h k := by
  have := raw_bound hp hk g
  have := raw_bound hp hk h
  cases left
  · change encode false P g q k+c=encode false P h q k ↔ _
    simp [encode,hk]
  · change encode true P h q k+c=encode true P g q k ↔ _
    simp [encode,hk]; omega

theorem hit_iff {left : Bool} {e b : Nat} (hp : q.a.b.Monotone P) :
    (z.raw P left g h e b).hit k ↔
      z.grid.mask P true h g k ∧ q.a.free P g k ∧ z.grid.mask P false g h k ∧
      q.a.b.quotient P g k+q.a.cut P g h e=q.a.b.quotient P h k := by
  by_cases hk : k < q.s.U
  · have he := flipped (z := z) (left := left) (g := g) (h := h)
      (c := q.a.cut P g h e) hp hk
    simp only [Tint.Raw.hit,raw,Bool.and_eq_true,decide_eq_true_eq,he]
    have hl : z.target P true g h k = (z.grid.mask P true h g k && q.a.free P g k) := rfl
    have hr : z.target P false g h k = (z.grid.mask P false g h k && true) := rfl
    cases left <;> simp [hl,hr] <;> grind
  constructor
  · intro hx
    have hh : z.target P left g h k := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hx).1).1
    exact False.elim (hk (inside hh))
  · intro hx
    exact False.elim (hk (Nat.lt_of_lt_of_le (Twin.Grid.limit hx.1) z.zone))

theorem ready {A : List Nat} {left : Bool} {b e : Nat} (hp : q.a.b.Monotone (q.P A))
    (he : g ≤ h) (hl : z.grid.lost (q.P A) g h = false) (hx : e < 4) :
    (z.raw (q.P A) left g h e b).Good z.kit q.a.b.p.l := by
  refine ⟨many he hl left,many he hl (!left),z.few A b,bound hp _ _,bound hp _ _,?_,?_⟩
  · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Frame.center_lt hp q.a.dp _ _)
  · let u := z.raw (q.P A) left g h e b
    have hb (k : Nat) (hk : u.hit k) : k < q.s.U :=
      Nat.lt_of_lt_of_le (Twin.Grid.limit ((hit_iff hp).mp hk).1) z.zone
    change weight z.bins.span u.hit ≤ z.bins.B
    rw [trim (D := z.bins.span) (d := q.s.U) z.grid.sp hb,z.eqB']
    apply Nat.le_trans _ (Ref.Core.thin (Twin.Grid.free hl))
    apply count_le
    intro k _ hk
    have hv := (hit_iff hp).mp hk
    exact Bool.and_eq_true_iff.mpr ⟨hv.2.1,(q.a.edge_iff ..).mpr ⟨e,hx,hv.2.2.2⟩⟩

end Strip

end RangeMode.Band
