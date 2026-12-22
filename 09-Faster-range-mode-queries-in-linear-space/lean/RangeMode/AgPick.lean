module

public import RangeMode.AgLayerQuery

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Ladder

variable {I : Type} {e : Env I} {a : I → Band.Params} {y : I → Nat}

theorem Scalars.lastWord (h : Scalars e a) : Word e (fun i => (a i).u+1) :=
  h.logWord (by
    intro i; have := (a i).distance; have := (a i).ord
    unfold Band.Params.L; omega)

theorem Scalars.levels (h : Scalars e a) : Know e (fun i => (a i).stack.u+1) :=
  h.lastIndex.add h.room.one h.lastWord

theorem Scalars.pick (h : Scalars e a) (hy : Know e y) (hb : ∀ i, y i≤(a i).N) :
    Eval e (fun i => ((a i).stack.target (y i)).val) (fun i => (a i).B) := by
  let v i j := (Ladder.pick (a i).stack.F (2*y i) j).val
  have hu : Know e (fun i => 4*(2*y i)) :=
    (h.largeLit 8 (by decide) hy hb).congr (fun _ => by omega)
  refine Eval.mono (sweep (a:=v) (t:=fun _ => 0) h.room h.lastIndex (Know.zero _) ?_) ?_
  case refine_2 =>
    intro i
    change (a i).u*(0+1)≤_
    have := (a i).ord; have := (a i).ur; have := (a i).room
    omega
  intro J g f j hf hj hi hv
  have hg := h.pull hf
  have hq := hg.frequency hj (fun i => Nat.le_of_lt (hi i))
  have hk := hj.add hg.room.one (hg.lastWord.le fun i => Nat.le_succ_of_le (hi i))
  apply ((hu.pull hf).ltIf hq hk hv).congr
  intro i
  dsimp only [v]
  rw [Ladder.pick]
  split <;> rfl

theorem seekBound (a : Band.Params) {A : List Nat} {x y : Nat} {m : Mem}
    (ha : Agrees (a.level 0).p.z.lc m ((a.level 0).p.z.table A))
    (ho : x≤y) (hj : y<a.common.Q) :
    ((a.level 0).p.seek m x y).val.freq≤a.N := by
  have hh := Ladder.Span.seek_ok (p:=(a.level 0).p) ho (by rw [Band.Layer.eqQ]; exact hj) ha
  rw [hh.exact]
  apply Nat.le_trans (Nat.min_le_left ..)
  rw [levelCourse _ _ (Nat.zero_le _)]
  change 2^(a.q-a.v-a.r-2*0)≤a.N
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show a.q-a.v-a.r-2*0≤a.q by omega)) a.QN

end RangeMode.AG
