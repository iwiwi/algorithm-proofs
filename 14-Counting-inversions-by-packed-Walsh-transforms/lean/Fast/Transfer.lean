module

public import Fast.Partial

@[expose] public section
namespace Fast
open Mat

variable {F I J D : Type} [Field F] [Fintype D] [DecidableEq D]
  [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

abbrev Grid (I J D : Type) := Shape J D (Axis I)
abbrev Rot (D : Type) [Fintype D] := Ortho (Option D)
abbrev Mask (D : Type) := Option D → Bool

/-- A single query acts jointly on the selected main axis and all auxiliary axes. -/
def query (F I D : Type) [Field F] [Fintype I] [DecidableEq I] [Fintype D] (j : J) :=
  along j (power (Option D) (axisH F I))


/-- One source-destination block of a label transfer. -/
def block (F I : Type) [Field F] [Fintype I] [DecidableEq I] (s t : Rot D) (j : J) :=
  along j (re (power (Option D) (axisH F I)) (s.lift I) (t.lift I))

omit [DecidableEq D] in
theorem block_same (s : Rot D) (j : J) : block F I s s j = query F I D j := by
  rw [block,Ortho.lift_axis,query]

omit [DecidableEq D] in
theorem block_common (s t r : Rot D) (j : J) :
    block F I (s.trans r) (t.trans r) j = block F I s t j := by
  unfold block
  rw [Ortho.lift_trans,Ortho.lift_trans]
  change along j (re (re (power (Option D) (axisH F I)) (r.lift I) (r.lift I)) (s.lift I) (t.lift I)) = _
  rw [Ortho.lift_axis]

omit [DecidableEq D] in
theorem block_re (s t : Rot D) (j : J) :
    block F I s t j = re (query F I D j) (applyLocal j (s.lift I)) (applyLocal j (t.lift I)) :=
  along_re _ _ _ _

def shuttle (s t : Rot D) (j : J) (I : Type) : Equiv.Perm (Grid I J D) :=
  (applyLocal j (t.lift I)).trans (applyLocal j (s.lift I)).symm

theorem factor_block (s t : Rot D) (B : Mask D) (hs : Avoid s B)
    (ht : Avoid t (fun i => !(B i))) (j : J) :
    block F I s t j =
      (fullEnd t (fun i => !(B i)) F I J ⊚
        re (idm F (Grid I J D)) (applyLocal j (s.lift I)) (applyLocal j (t.lift I))) ⊚
      fullEnd s B F I J := by
  rw [← ht.along j,← hs.along j,← along_perm,← along_mul,← along_mul]
  rw [inside,inside,mul_re,mul_re,mul_id,partH_mul]
  rfl

theorem factor_act (s t : Rot D) (B : Mask D) (hs : Avoid s B)
    (ht : Avoid t (fun i => !(B i))) (j : J) (x : Grid I J D → F) :
    act (block F I s t j) x =
      act (fullEnd t (fun i => !(B i)) F I J)
        (fun i => act (fullEnd s B F I J) x (shuttle s t j I i)) := by
  rw [factor_block s t B hs ht,act_mul,act_mul]
  congr 1
  funext i
  rw [act_re,act_id]
  rfl

/-- A support class has one change of coordinates per label. On each supported
pair the two changes agree and the distinguished directions are separated. -/
structure Aligned {V : Type} (S : V → Rot D) (a : Mat F V V) where
  mask : Mask D
  align : V → Rot D
  good : ∀ w v, a w v ≠ 0 →
    align v = align w ∧ Avoid ((S v).trans (align v)) mask ∧
    Avoid ((S w).trans (align w)) (fun i => !(mask i))

namespace Aligned
variable {V : Type} {S : V → Rot D} {a : Mat F V V} (g : Aligned S a)

def rr (v : V) := (S v).trans (g.align v)

noncomputable def port (s : Rot D) (B : Mask D) (F I J : Type)
    [Field F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] :
    Mat F (Grid I J D) (Grid I J D) := by
  classical
  exact if Avoid s B then fullEnd s B F I J else idm F _

theorem port_good {s : Rot D} {B : Mask D} (h : Avoid s B) :
    port s B F I J = fullEnd s B F I J := by
  classical
  simp [port,h]

theorem port_rate [Nonempty J] {c : ℕ} (h : Rate (axisH F I) c) (s : Rot D) (B : Mask D) :
    Rate (port s B F I J) (Fintype.card (Option D)*c) := by
  classical
  unfold port
  split
  · exact Avoid.cost (by assumption) h
  · exact (Rate.idm _ _).more (Nat.zero_le _)

noncomputable def src (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (v : V) := port (g.rr v) g.mask F I J

noncomputable def dst (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (v : V) := port (g.rr v) (fun i => !(g.mask i)) F I J

theorem entry (j : J) {w v : V} (h : a w v ≠ 0) (x : Grid I J D → F) :
    act (block F I (S v) (S w) j) x =
      act (g.dst I J w) (fun i => act (g.src I J v) x (shuttle (g.rr v) (g.rr w) j I i)) := by
  obtain ⟨e,hs,ht⟩ := g.good w v h
  unfold src dst rr
  rw [port_good hs,port_good ht,← factor_act _ _ _ hs ht,e,block_common]

end Aligned
end Fast
