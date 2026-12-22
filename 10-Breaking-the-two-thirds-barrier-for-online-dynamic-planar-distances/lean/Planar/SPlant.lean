module
public import Planar.SFork
public import Planar.QPlant

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell
open Planar.QMinimum (Tree Score)
universe u
variable {I J : Type u} {G : Ctx I} {H : Ctx J} {f : J → I}
    {t : I → Tree} {i m h b : I → Nat} {d : I → Score} {p : I → QBisect.Test}

theorem Tr.beforeRow (a : G.Tr t) (j : G.Idx i) :
    G.Probes (fun w => (t w).beforeRow (i w)) := by
  intro J H g k e x
  have y := (a.pull e).pick x
  refine (y.present.and (y.num.lt (j.pull e))).same ?_
  intro w
  dsimp only [Tree.beforeRow]
  cases (t (g w)).pick (k w) <;> rfl

theorem Tr.beginAt (a : G.Tr t) (n : G.Idx m) (j : G.Idx i) :
    G.Idx (fun w => (t w).beginAt (m w) (i w)) :=
  bisect (a.beforeRow j.increment) n
theorem Tr.endAt (a : G.Tr t) (n : G.Idx m) (j : G.Idx i) :
    G.Idx (fun w => (t w).endAt (m w) (i w)) :=
  bisect (a.beforeRow j) n

theorem Tr.flag {c : I → Bool} (x : G.Idx i) (z : G.Test c) :
    G.Tr (fun w => Tree.flag (i w) (c w)) :=
  Tr.choose z (Tr.tip x) (Tr.void _)

theorem combine_bound (d : Score) (m : Nat) (l r : Tree) :
    Tree.bound (Tree.combine d m l r) ≤ max m (max (Tree.bound l) (Tree.bound r)) := by
  unfold Tree.combine
  rw [Tree.bound]
  have := cut_limit (Tree.test d l r) m
  omega

theorem plant_limit (d : Score) (m : Nat) (p : QBisect.Test) (k a z : Nat) (e : a ≤ z) :
    (Tree.plant d m p k a z).height ≤ k ∧ Tree.bound (Tree.plant d m p k a z) ≤ max m z := by
  have base (a z i : Nat) (e : a ≤ z) : (if a < z then Tree.flag a (p a) else Tree.void).height ≤ i ∧
      Tree.bound (if a < z then Tree.flag a (p a) else Tree.void) ≤ max m z := by
    unfold Tree.flag;split <;> try split
    all_goals simp only [Tree.height,Tree.bound];omega
  induction k generalizing a z with
  | zero => exact base a z 0 e
  | succ k ih =>
    rw [Tree.plant];split
    · have u := ih a ((a+z)/2) (by omega)
      have v := ih ((a+z)/2) z (by omega)
      have w := combine_bound d m (Tree.plant d m p k a ((a+z)/2))
        (Tree.plant d m p k ((a+z)/2) z)
      constructor
      · simp only [Tree.combine,Tree.height];omega
      · omega
    · exact base a z _ e

namespace Divide
def value (d : I → Score) (m : I → Nat) (p : I → QBisect.Test) (s : Slot h b) :=
  Tree.plant (d s.i) (m s.i) (p s.i) s.k s.a s.z

theorem tree {s : J → Slot h b} (e : Access G H (fun j => (s j).i))
    (c : G.Small h) (n : G.Count b) (u : G.Count m)
    (a : H.Fast (fun j => Tree.store (value d m p (s j)))) :
    H.Tr (fun j => value d m p (s j)) := by
  refine ⟨a,(c.pull e).le ?_,((u.max n).pull e).mono ?_⟩
  · exact fun j => Nat.le_trans (plant_limit _ _ _ _ _ _ (s j).low).1 (s j).fuel
  · intro j
    refine Nat.le_trans (plant_limit _ _ _ _ _ _ (s j).low).2 ?_
    have := (s j).high;omega

theorem plant (a : G.Grid d) (u : G.Idx m) (x : G.Probes p)
    (k : G.Small h) (n : G.Count b) :
    (ctx G h b).Paid (fun s => Tree.store (value d m p s)) work := by
  let K := ctx G h b
  have z := read k.count n
  have j := access G h b
  apply forkFast z.more (fun s => left s.val) (fun s => right s.val)
    ((z.left.pair z.right).use Subtype.val) _ _ (fun _ => ⟨rfl,rfl⟩) pay
    (fun _ => Nat.le_max_left ..)
  · have v := Tr.choose (z.a.lt z.z) (Tr.flag z.a (x j z.a)) (Tr.void _)
    apply Fast.same (v.rep.use Subtype.val)
    rintro ⟨s,e⟩
    simp only [value,decide_eq_true_eq]
    cases w : s.k with
    | zero => rfl
    | succ r =>
      simp [more,w] at e
      rw [Tree.plant,ite_eq_right (Nat.not_lt.mpr e)]
  · let Y := fun s : Live h b => pair (Tree.store (value d m p (left s.val)))
       (Tree.store (value d m p (right s.val)))
    let V := (K.use (Subtype.val : Live h b → _)).extend Y
    have e : Access G V (fun s => s.val.i) := (j.comp (Access.use K _)).ext
    have l := tree (s:=fun s : Live h b => left s.val) (d:=d) (p:=p)
      e k n u.2 V.here.right.left
    have r := tree (s:=fun s : Live h b => right s.val) (d:=d) (p:=p)
      e k n u.2 V.here.right.right
    apply Fast.same (Tr.combine (d:=fun s : Live h b => d s.val.i) (a.pull e) (u.pull e) l r).rep
    rintro ⟨s,q⟩
    simp only [value,left,right,mid]
    cases w : s.k with
    | zero => simp [more,w] at q
    | succ g =>
      simp [more,w] at q
      simp only [Nat.add_sub_cancel, Tree.plant,ite_eq_left q]

end Divide

theorem plant (a : G.Grid d) (u : G.Idx m) (x : G.Probes p)
    (k : G.Idx h) (s : G.Small h) (n : G.Idx b) :
    G.Paid (fun i => Tree.store (Tree.plant (d i) (m i) (p i) (h i) 0 (b i))) b := by
  have r := (Divide.plant a u x s n.2).pull (Divide.beginHere k n)
  refine r.weaken ⟨1,fun i => ?_⟩
  simp only [Divide.work,Divide.start,scale,Nat.pow_one]
  have := Nat.mul_le_mul_right (b i+1) (G.log_pos i)
  omega
end Planar.SCPU.Ctx
