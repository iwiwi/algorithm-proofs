module
public import Planar.SDimension

@[expose] public section

namespace Planar.SCPU
open QCircuit QCircuit.Layout QPiece Cell
open scoped Classical

structure Settings where
  d : Nat
  z : Nat
  pos : 0 < z

namespace Settings
variable (a : Settings) (W : Nat) (s : Drawing) (k : Nat)

def plan : CutPlan := ⟨s.b,.holes,a.d,a.z^k,Nat.pow_pos a.pos⟩
noncomputable def batch := (a.plan s k).make
noncomputable def branch := s.branch (a.batch s k)
noncomputable def next (i : (a.batch s k).C.I) := s.sub (a.batch s k) W i

noncomputable def stairs : (s : Drawing) → (k : Nat) → Ladder W s.site k
  | s,0 => .bottom s.site
  | s,k+1 => .node (a.branch s k) (fun i => stairs (a.next W s k i) k)

noncomputable def static : Drawing → Nat → Cell
  | s,0 => s.site.blueprint W
  | s,k+1 => pair (s.site.blueprint W) (pair (s.navigation (a.batch s k))
    ((a.batch s k).ids.record (fun i => static (a.next W s k i) k)))

theorem witness : ∃ v : Frontier a.d (a.z^k) s.b.p .holes, (a.batch s k).C = v.pack :=
  (a.plan s k).valid.witness

theorem proper (room : s.b.p.holes ≤ 50) :
    ∀ i, fits ((a.batch s k).C.child i) a.d (a.z^k) ∧ ((a.batch s k).C.child i).holes ≤ 50 := by
  obtain ⟨v,e⟩ := a.witness s k
  rw [e]
  exact v.proper room

theorem ht (i : (a.batch s k).C.I) : height (a.next W s k i).b.p.h ≤ height s.b.p.h :=
  Nat.mul_le_mul_left 128 (Nat.add_le_add_right (log_mon ((a.batch s k).vol i)) 9)

theorem fits_all (room : s.b.p.holes ≤ 50) (d : 0 < a.d) (h : height s.b.p.h ≤ a.d)
    (size : fits s.b.p a.d (a.z^k)) : (a.stairs W s k).Fits a.d a.z := by
  induction k generalizing s with
  | zero => rw [Nat.pow_zero] at size;exact size
  | succ k ih =>
    obtain ⟨v,t⟩ := a.witness s k
    rw [stairs,Ladder.Fits.eq_def]
    refine ⟨Room.ofFrontier size a.pos d (Nat.le_trans (fuel_le _ _) h) v t,fun i => ?_⟩
    exact ih (a.next W s k i) (a.proper s k room i).2 (Nat.le_trans (a.ht W s k i) h)
      (a.proper s k room i).1

theorem branches (room : s.b.p.holes ≤ 50) (d : 0 < a.d) (h : height s.b.p.h ≤ a.d)
    (j : (a.batch s k).C.I) : (a.stairs W (a.next W s k j) k).Fits a.d a.z :=
  a.fits_all W (a.next W s k j) k (a.proper s k room j).2 d
    (Nat.le_trans (a.ht W s k j) h) (a.proper s k room j).1

theorem bound (d : 0 < a.d) (h : height s.b.p.h ≤ a.d) :
    let C := (a.batch s k).C
    C.sum Piece.h + a.z^k*C.sum Piece.marks ≤ 2*mass (a.z^k) s.b.p ∧
    a.z^k*C.dimension ≤ 2*mass (a.z^k) s.b.p ∧
    area a.d (a.z^k)*C.len ≤ area a.d (a.z^k)+2*a.d*mass (a.z^k) s.b.p := by
  obtain ⟨v,e⟩ := a.witness s k
  rw [e];exact v.bound (Nat.pow_pos a.pos) d (Nat.le_trans (fuel_le _ _) h)

end Settings
end Planar.SCPU
