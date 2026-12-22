module

public import RangeMode.AgRoute

@[expose] public section

namespace RangeMode.AG
open Thin Digits Probe Packed Deep Fringe Ladder

theorem common (a : Band.Params) (A : List Nat) :
    Fine.Bounded (bits a) (a.common.words A) (a.common.write A) := by
  let P := a.common.P A
  apply cat _ (engine a a.grid rfl P)
  apply cat (restrict _ (menus a P))
  apply cat (screen a P)
  apply cat (desk a P)
  exact cat (restrict _ (patch a a.grid rfl P false)) (restrict _ (patch a a.grid rfl P true))

theorem rim (a : Band.Params) (A : List Nat) :
    Fine.Bounded (bits a) (a.last.size A) (a.last.write A) := by
  apply cat _ (common a A)
  apply restrict; apply wide_array; intro g
  exact codes a _

theorem strip (a : Band.Params) (i : Nat) (hi : i<a.u)
    {A : List Nat} (hn : A.length < a.common.Q*a.common.B) :
    let z := a.strip i hi
    Fine.Bounded (bits a) (z.size A) (z.write A) := by
  intro z
  let P := a.common.P A
  apply cat _ (engine a z.grid rfl P)
  exact cat (restrict _ (menus a P)) (filters a i hi (Thinner.Common.mono (q:=a.common.env) hn))

theorem voting_image (a : Band.Params) {A : List Nat} (hn : A.length < a.N) (i : Nat) :
    Fine.Bounded (bits a) ((a.level i).size A) ((a.level i).write A) := by
  unfold Band.Params.level
  split
  · rename_i hi
    exact strip a i hi (by rw [a.covered,a.QB]; exact hn)
  exact rim a A

theorem word {n : Nat} {c : Bulk.Core} {a : Band.Params} (h : Fine.Linked c n a) :
    Concrete.width n = bits a := by
  unfold bits Concrete.width RAM.words; rw [h.schedule.top]

/-- Every payload cell has a magnitude representable at the input word width.
This includes padding in compact tapes and unused transition records. -/
theorem payload {A : List Nat} {c : Bulk.Core} {a : Band.Params}
    (h : Fine.Linked c A.length a) (keys : ∀ x ∈ A, x<2^Concrete.width A.length) :
    Fine.Fits (Concrete.width A.length) (Fine.read (Fine.data a.board A)) := by
  apply (Fine.payload_width h keys).mpr
  intro i _
  rw [word h]
  exact voting_image a (by rw [Band.Params.N,h.schedule.top]; exact Nat.lt_log2_self) i

end RangeMode.AG
