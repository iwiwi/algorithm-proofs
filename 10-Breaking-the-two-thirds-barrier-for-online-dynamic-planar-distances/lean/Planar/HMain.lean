module
public import Planar.HWidth

@[expose] public section

namespace Planar.SCPU.Heap
open Target
variable {n m k P B J A Q W : Nat} {v : Device} {s : Store}
  {g : Map n m k} {w : Weights m} {p : Cmd} {f : Feed} {a : Bool} {r : Receipt}

theorem SafeCall.space (h : SafeCall (v.cap n) p s f a r) (inside : InDevice v p)
    (room : v.words n ≤ P) : UsesSpace v n P p s f a r := by
  obtain ⟨b,d,g,o⟩ := Device.fits room inside
  exact ⟨b,d,g,o,h,h.finite⟩

theorem Served.within {l : List (Request n m)} {t ds b q}
    (h : Served v J Q s l t ds b q) (d : v.words n ≤ P) : Within v P J Q s l := by
  induction h with
  | done s h => exact h.bank
  | edit c z _ y => exact ⟨_,c.executed,z,c.space (.inr (.inl rfl)) d,y⟩
  | ask c z _ _ y => exact ⟨_,c.executed,z,c.space (.inr (.inr rfl)) d,y⟩

theorem Answers.guarantee (u : Answers g w v W P B J A Q) :
    Guarantee g w v W P B J A Q := by
  obtain ⟨d,r,h,p,c,k⟩ := u
  refine ⟨d,r,h,p,c.space (.inl rfl) d,fun xs l => ?_⟩
  obtain ⟨t,ds,i,j,a,s,x,y,o⟩ := k xs l
  exact ⟨s.within d,t,ds,i,j,a,x,y,o⟩

/-- End-to-end exact online result, including a logarithmic address width,
    online state invariant, total update cost with a separate initial credit,
    and independent worst-case caps on edits and queries. -/
theorem exact_distances :
    ∀ density degree : Nat, ∃ (v : Device) (b h width : Nat), ∀ n, 2 ≤ n →
      let F := (n.log2+2)^h
      ∃ P B J A Q : Nat, P ≤ n^b * F ∧ wordRange P density degree n < 2^(width*(n.log2+2)) ∧
        B^23 ≤ n^24 * F^23 ∧ J^23 ≤ n^17 * F^23 ∧
        A^23 ≤ n^15 * F^23 ∧ Q^23 ≤ n^15 * F^23 ∧
        ∀ m k, m ≤ density*n → k ≤ n → ∀ g : Map n m k, spherical g →
          ∀ w : Weights m, (∀ e, w e ≤ n^degree) →
            Nonempty (Service g w v (n^degree) P B J A Q) ∧
            Guarantee g w v (n^degree) P B J A Q := by
  intro D E
  obtain ⟨v,b,h,d⟩ := online_exact D E
  refine ⟨v,b,h,b+h+D+E+8,fun n two => ?_⟩
  obtain ⟨P,B,J,A,Q,p,b₀,j₀,a₀,q₀,y⟩ := d n two
  refine ⟨P,B,J,A,Q,p,log_words p D E,b₀,j₀,a₀,q₀,?_⟩
  intro m k s f g ok w l
  obtain ⟨u,r⟩ := y m k s f g ok w l
  exact ⟨u,r.guarantee⟩

end Planar.SCPU.Heap
