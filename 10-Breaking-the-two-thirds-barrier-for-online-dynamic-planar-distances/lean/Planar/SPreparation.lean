module
public import Planar.SGeometry
public import Planar.SCertificate

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell
variable {I J : Type} {G : Ctx I} {H : Ctx J} {r : J → I}
   {X : I → Cell} {s t : I → Nat}

/-- A change of the budget parameter alone. The machine receives the same cells. -/
def prepare (G : Ctx I) : Ctx I := ⟨fun i => 2^G.size i,G.env⟩

theorem prepare_log (G : Ctx I) (i : I) : G.prepare.log i = G.size i+2 := by
  simp [log,prepare,Nat.log2_two_pow]

theorem preparing (G : Ctx I) : G.prepare.Small G.size :=
  ⟨1,by intro i;rw [scale,G.prepare_log,Nat.pow_one];omega⟩


theorem Small.pow (h : G.Small s) (k : Nat) : G.Small (fun i => s i^k) := by
  obtain ⟨a,e⟩ := h
  exact ⟨a*k,fun i => by rw [scale,Nat.pow_mul];exact Nat.pow_le_pow_left (e i) k⟩

theorem log_le (G : Ctx I) (i : I) : G.log i ≤ G.prepare.log i := by
  rw [prepare_log]
  exact Nat.add_le_add_right (Nat.log2_le_self _) _

theorem Small.prepare (p : G.Small s) : G.prepare.Small s := by
  obtain ⟨e,k⟩ := p
  exact ⟨e,fun i => Nat.le_trans (k i) (Nat.pow_le_pow_left (G.log_le i) _)⟩

theorem Count.prepare (p : G.Count s) : G.prepare.Count s := Small.prepare p

theorem Fast.prepare (p : G.Fast X) : G.prepare.Fast X := by
  obtain ⟨u,e,h⟩ := p
  refine ⟨u,e,fun i => ?_⟩
  obtain ⟨k,f,l⟩ := h i
  exact ⟨_,f,Nat.le_trans l (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (G.log_le i) _))⟩

theorem Idx.prepare (p : G.Idx s) : G.prepare.Idx s := ⟨p.1.prepare,p.2.prepare⟩
theorem Access.prepare (p : Access G H r) : Access G.prepare H.prepare r :=
  ⟨fun j => congrArg (2^·) (p.size j),p.env.prepare⟩

theorem polynomial_iff : G.Polynomial t ↔ G.prepare.Small t := by
  simp only [Polynomial,Small,scale,prepare_log]


theorem count_prepared (p : G.prepare.Small s) : G.Count s :=
  (polynomial_iff.mpr p).count

theorem slow_iff : G.Slow X ↔ G.prepare.Fast X := by
  constructor
  · rintro ⟨e,u,f,h⟩
    refine ⟨u,f+(e+0+1),fun i => ?_⟩
    obtain ⟨k,c,v⟩ := h i
    refine ⟨k,c,Nat.le_trans v ?_⟩
    rw [Nat.mul_one,←scale_add]
    apply Nat.mul_le_mul (Nat.pow_le_pow_left (G.log_le i) f)
    have l := G.prepare.join e 0 i
    simp only [scale,prepare_log,Nat.pow_zero] at l ⊢
    exact l
  · rintro ⟨u,e,h⟩
    refine ⟨e,u,0,fun i => ?_⟩
    obtain ⟨k,c,v⟩ := h i
    refine ⟨k,c,Nat.le_trans v ?_⟩
    simp only [Nat.zero_add,Nat.mul_one,scale,Nat.pow_zero,Nat.one_mul,prepare_log]
    exact Nat.le_succ _

theorem Paid.slow (p : G.Paid X t) (q : G.prepare.Small t) : G.Slow X := by
  obtain ⟨e,h⟩ := polynomial_iff.mpr q
  exact ⟨e,p.le h⟩

end Planar.SCPU.Ctx
