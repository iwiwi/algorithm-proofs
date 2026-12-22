module
public import Reach.TermBlock

@[expose] public section

/-! Sequencing and fan-out. Copying the input and retaining the first result use two stack slots. -/
namespace Reach.Word
open Model
variable {w s t u i j k n : Nat} {M N Q : Mem} {p : Code}
variable {f g : Block} {a b c : Nat} {op : BOp}
variable {lo a b c e i j p q r x0 y0 z0 : Nat} {x y z : Data} {d h : Term}

theorem sim_seq (p : Sim w d x t y) (q : Sim w h y u z) :
    Sim w (.seq d h) x (t+u+1) z := by
  intro s lo i M g v l k b m
  simp only [Term.width] at k
  obtain ⟨U,e,a,r⟩ := p g v l (by omega) (by omega) m
  obtain ⟨N,f,c,j⟩ := q e.ok (e.safe v) l (by omega) (by omega) r
  exact ⟨N,(e.chain f).weaken (by omega),by omega,j⟩

theorem clone_arg (g : Good w s lo M) (v : Safe w M) (l : first ≤ i) (h : i<j) (k : j<lo)
    (m : Stored lo M (M i) x) :
    ∃ U, Act w s lo i (move j i) M U 1 ∧ U ptr=M ptr ∧
      Stored lo U (U j) x ∧ (∀ r, r ≠ j → U r=M r) := by
  have z := act_reg g l (Nat.le_of_lt h) k (g.copy k (Nat.lt_trans h k) (v i))
  exact ⟨_,z,move_ptr (Nat.le_trans l (Nat.le_of_lt h)) _ _,
    by rw [put_eq]; exact z.old m,fun _ n => put_ne (Ne.symm n) _ _⟩

theorem sim_both (p : Sim w d x t y) (q : Sim w h x u z) :
    Sim w (.both d h) x (t+u+1) (.pair y z) := by
  intro s lo i M g v l k b m
  simp only [Term.width] at k
  have l₁ : first ≤ i+1 := by omega
  have l₂ : first ≤ i+2 := by omega
  obtain ⟨A,ca,pa,a,sa⟩ := clone_arg g v l (Nat.lt_succ_self _) (by omega) m
  obtain ⟨B,cb,pb,y₁⟩ := p ca.ok (ca.safe v) l₁ (by omega) (by omega) a
  have kb : B i = M i := (cb.keep l (Nat.lt_succ_self _)
    (Nat.le_trans (by omega) ca.ok.floor)).trans (sa _ (by omega))
  have v₁ := cb.trim (Nat.le_succ i)
  have r := ca.chain v₁
  have j : Stored lo B (B i) x := by rw [kb]; exact r.old m
  obtain ⟨C,cc,pc,a₂,sc⟩ := clone_arg cb.ok (r.safe v) l (by omega : i<i+2) (by omega) j
  obtain ⟨D,cd,pd,z₁⟩ := q cc.ok (cc.safe (r.safe v)) l₂ (by omega) (by omega) a₂
  have v₂ := cd.trim (by omega : i ≤ i+2)
  have kt : D (i+1) = B (i+1) := (cd.keep l₁ (by omega)
    (Nat.le_trans (by omega) cc.ok.floor)).trans (sc _ (by omega))
  have r₂ : Stored lo D (D (i+1)) y := by rw [kt]; exact cd.old (cc.old y₁)
  obtain ⟨N,f,c,r₃⟩ := pack_word cd.ok l (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) r₂ z₁
  exact ⟨N,(ca.chain (v₁.chain (cc.chain (v₂.chain f)))).weaken (by omega),by omega,r₃⟩

end Reach.Word
