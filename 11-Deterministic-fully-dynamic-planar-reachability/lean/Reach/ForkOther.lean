module
public import Reach.ForkExtrema

@[expose] public section

/-! Sibling minima and strict thresholds. Empty siblings cannot witness a lower return. -/
namespace Reach.LR
open Word Alg
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I} {V B E : Type}
  {F : Family V B E} {a b c : B} {e f l t : E} {s : E → Bool}
  {i j x y : Nat}
namespace Layout
noncomputable section
variable (D : Layout F)

theorem lower (k : F.ret a e) : lo (D.localSpan a) ≤ F.height e := by
  obtain ⟨_,_,u,p,_⟩ := D.extrema k; rw [p]; exact (u.limits _ k).1

theorem upper (k : F.ret a e) : F.height e ≤ hi (D.localSpan a) := by
  obtain ⟨_,_,u,_,p,_⟩ := D.extrema k; rw [p]; exact (u.limits _ k).2

theorem low_lt (k : x ≤ F.gate (F.owner a)) :
    lo (D.localSpan a) < x ↔ ∃ e, F.ret a e ∧ F.height e < x := by
  constructor
  · intro h
    by_cases m : ∃ e, F.ret a e
    · obtain ⟨l,t,p,y,_⟩ := D.extrema m.choose_spec
      exact ⟨_,p.low,y ▸ h⟩
    rw [(D.empty m).1] at h
    exact False.elim (Nat.not_lt_of_ge k h)
  rintro ⟨e,m,p⟩
  exact Nat.lt_of_le_of_lt (D.lower m) p

theorem high_gt :
    x < hi (D.localSpan a) ↔ ∃ e, F.ret a e ∧ x < F.height e := by
  constructor
  · intro h
    by_cases m : ∃ e, F.ret a e
    · obtain ⟨l,t,p,_,y,_⟩ := D.extrema m.choose_spec
      exact ⟨_,p.high,y ▸ h⟩
    rw [(D.empty m).2] at h
    omega
  rintro ⟨e,m,p⟩
  exact Nat.lt_of_lt_of_le p (D.upper m)

theorem floor_iff (k : x ≤ F.gate (F.owner a)) :
    (D.row a).2 < x ↔ ∃ b, F.rivals a b ∧ lo (D.localSpan b) < x := by
  let o := other D.spans (D.localSpan a)
  have q : Range.Top false lo (fun z => z ∈ D.spans ∧ rival (D.localSpan a) z) o :=
    Range.selected ..
  change lo (o.getD (D.arm a,gate (D.arm a),0,0)) < x ↔ _
  constructor
  · intro t
    cases d : o with
    | none =>
      rw [d] at t
      change gate (D.arm a) < x at t
      rw [D.level] at t
      omega
    | some z =>
      rw [d] at q t
      obtain ⟨b,rfl⟩ := (D.spans_iff _).mp q.1.1
      exact ⟨b,(D.rival_iff ..).mp q.1.2,t⟩
  rintro ⟨b,m,h⟩
  have p : D.localSpan b ∈ D.spans ∧ rival (D.localSpan a) (D.localSpan b) :=
    ⟨(D.spans_iff _).mpr ⟨_,rfl⟩,(D.rival_iff ..).mpr m⟩
  obtain ⟨z,d,_,l⟩ := q.witness p
  rw [d]; exact Nat.lt_of_le_of_lt (l _ p) h

theorem dominant (r : F.rivals a b) (u : F.ret a e) :
    lo (D.localSpan b) < F.height e ↔ Dominates F.height (F.ret a) (F.ret b) e := by
  rw [D.low_lt (a:=b) (by rw [←r.1]; exact Nat.le_of_lt u.2)]
  exact ⟨fun k => ⟨u,k⟩,fun k => k.2⟩

theorem force_iff (a : B) (e : E) :
    force (D.row a) (D.leaf e) ↔
      ∃ b, F.rivals a b ∧ Dominates F.height (F.ret a) (F.ret b) e := by
  change (holds (D.arm a) (D.leaf e) ∧ (D.row a).2 < ht (D.leaf e)) ↔ _
  rw [D.inside,D.height]
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨b,r,t⟩ := (D.floor_iff (Nat.le_of_lt k.2)).mp h
    exact ⟨_,r,(D.dominant r k).mp t⟩
  rintro ⟨b,r,t⟩
  exact ⟨t.1,(D.floor_iff (Nat.le_of_lt t.1.2)).mpr ⟨_,r,(D.dominant r t.1).mpr t⟩⟩

end
end Layout

end Reach.LR
