module

public import RangeMode.AgRing

@[expose] public section

namespace RangeMode.AG
open Thin Digits Probe Packed Deep Fringe Ladder

open Dense

def signedProbe (a : Band.Params) (A : List Nat) (m : Mem) (x y c d : Nat) :=
  (Dense.probe a.core (a.common.P A) (Dense.read a.core m)
    (view m (Dense.fieldWords a.core)) x y c d).val

theorem probe_count {a : Band.Params} {A : List Nat} {m : Mem} {x y c d : Nat}
    (hm : Agrees (Dense.words a.core) m (Dense.image a.core (a.common.P A)))
    (hx : x<a.Q) (hy : y<a.Q) (hc : c<Dense.classes a.core) (hd : d<a.groups) :
    let p := signedProbe a A m x y c d
    0≤p ∧ p.natAbs ≤ a.d := by
  let P := a.common.P A
  let b := a.core
  have hn : b.b.P.n = a.Q := b.b.hn.trans a.GQ
  have hw : b.b.P.w = a.Q := b.b.hw.trans a.GQ
  have he : b.b.P.d = a.d := b.b.hd.trans a.dim
  have h := Dense.read_ok (left_part hm)
  simp only [Dense.words,Dense.image,Dense.area,Dense.products] at hm
  have hp := pack_at (pack_at (right_part hm) hc) (show d<a.core.b.groups from hd)
  let F := Dense.L b P (Dense.describe b P) c
  let H := Dense.R b P (Dense.describe b P) c d
  have eq : signedProbe a A m x y c d = RangeMode.entry a.d F H x y := by
    unfold signedProbe
    rw [←he]
    apply Bulk.Product.query_eq (X:=F) (Y:=H) _ _ hp (by rwa [hn]) (by rwa [hw])
    · intro i hi k hk
      rw [b.b.hn] at hi
      rw [b.b.hd] at hk
      rw [Dense.L,Dense.matrix,Dense.left,h.tag _ (Frame.anchor_lt hi) _ hk]
      rfl
    intro i hi k hk
    rw [b.b.hw] at hi
    rw [b.b.hd] at hk
    rw [Dense.R,Dense.matrix,Dense.right,h.position _ (Dense.col_lt hc) _ (Frame.anchor_lt hi) _ hk]
    rfl
  rw [eq]
  refine ⟨(sumI_positive (fun k _ => Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))).1,?_⟩
  have hF : Mat F 1 := fun _ _ => bit_le _
  have hH : Mat H 1 := fun _ _ => bit_le _
  simpa using entry_bound (hF.limit a.Q a.d) (hH.limit a.Q a.d) hx hy

theorem probe_eval {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
    {m : I → Mem} {x y c d t : I → Nat}
    (s : Scalars e a) (hm : ∀ i, Agrees (Dense.words (a i).core) (m i)
      (Dense.image (a i).core ((a i).common.P (A i))))
    (hx : ∀ i, x i<(a i).Q) (hy : ∀ i, y i<(a i).Q)
    (hc : ∀ i, c i<Dense.classes (a i).core) (hd : ∀ i, d i<(a i).groups)
    (kd : Know e d)
    (h : RingEval e (fun i => signedProbe (a i) (A i) (m i) (x i) (y i) (c i) (d i)) t) :
    Eval e (fun i => voteAt (a i) (A i) (m i) (x i) (y i) (c i) (d i)) t := by
  have hh (i : I) := probe_count (hm i) (hx i) (hy i) (hc i) (hd i)
  have h₀ := h.natural (fun i => (hh i).1)
    (s.nat (x:=fun i => (signedProbe (a i) (A i) (m i) (x i) (y i) (c i) (d i)).natAbs)
      (fun i => Nat.le_trans (hh i).2 (Nat.le_trans (a i).dq (a i).QN)))
  have h₁ : Word e (fun i => d i+1) := by
    apply s.nat
    intro i
    have hg : (a i).groups ≤ (a i).d := by
      rw [←(a i).partition]; exact Nat.le_mul_of_pos_right _ (a i).core.b.he
    exact Nat.le_trans (hd i) (Nat.le_trans hg (Nat.le_trans (a i).dq (a i).QN))
  exact ((Know.zero _).eval _).choose h₀ ((kd.add s.room.one h₁).eval _) ((Know.zero _).eval _)

end RangeMode.AG
