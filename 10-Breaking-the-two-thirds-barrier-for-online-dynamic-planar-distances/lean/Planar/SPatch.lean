module
public import Planar.SCache

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell
open Planar.QMinimum (Tree Score Cache)
universe u
variable {I : Type u} {G : Ctx I} {t s : I → Tree} {c : I → Cache}
    {l r h b D B : I → Nat} {d : I → Score} {z : I → Option Nat}

namespace Patch
open QMinimum.Cache (outside covered ends)
structure State (h b D B : I → Nat) where
  x : Divide.Slot h b
  t : Tree
  s : Tree
  c : Cache
  t₁ : t.height ≤ D x.i
  s₁ : s.height ≤ D x.i
  t₂ : Tree.bound t ≤ B x.i
  s₂ : Tree.bound s ≤ B x.i
  c₂ : Memo.bound c ≤ B x.i

abbrev S (h b D B : I → Nat) := State h b D B

def left (v : S h b D B) : S h b D B :=
  ⟨Divide.left v.x,v.t.left,v.s.left,(Cache.push v.t v.c).1,
    Nat.le_trans (Tree.left_short _) v.t₁,Nat.le_trans (Tree.left_short _) v.s₁,
    Nat.le_trans (Tree.left_bound _) v.t₂,Nat.le_trans (Tree.left_bound _) v.s₂,
    Nat.le_trans (Nat.le_max_left ..) (Nat.le_trans (Memo.push_bound v.t v.c)
       (Nat.max_le.mpr ⟨v.t₂,v.c₂⟩))⟩

def right (v : S h b D B) : S h b D B :=
  ⟨Divide.right v.x,v.t.right,v.s.right,(Cache.push v.t v.c).2,
    Nat.le_trans (Tree.right_short _) v.t₁,Nat.le_trans (Tree.right_short _) v.s₁,
    Nat.le_trans (Tree.right_bound _) v.t₂,Nat.le_trans (Tree.right_bound _) v.s₂,
    Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (Memo.push_bound v.t v.c)
       (Nat.max_le.mpr ⟨v.t₂,v.c₂⟩))⟩

def more (l r : I → Nat) (v : S h b D B) :=
  decide (0 < v.x.k) && !decide (outside (l v.x.i) (r v.x.i) v.x.a v.x.z) &&
    !decide (covered (l v.x.i) (r v.x.i) v.x.a v.x.z)
def work (l r : I → Nat) (v : S h b D B) :=
  1+2*v.x.k*ends (l v.x.i) (r v.x.i) v.x.a v.x.z
def value (d : I → Score) (l r : I → Nat) (z : I → Option Nat) (v : S h b D B) :=
  Cache.patch (d v.x.i) (l v.x.i) (r v.x.i) (z v.x.i) v.x.k v.x.a v.x.z v.t v.s v.c

theorem pay (v : S h b D B) (q : more l r v = true) :
    1+work l r (left v) + work l r (right v) ≤ work l r v := by
  simp [more] at q
  obtain ⟨⟨k,out⟩,cov⟩ := q
  have low := Cache.interior out cov
  have sum := Nat.mul_le_mul_left (2*(v.x.k-1))
    (Cache.ends_split (l:=l v.x.i) (r:=r v.x.i) (a:=v.x.a) (b:=v.x.z))
  rw [Nat.mul_add] at sum
  have e : 2*v.x.k = 2*(v.x.k-1)+2 := by omega
  simp only [work,left,right,Divide.left,Divide.right,Divide.mid]
  rw [e,Nat.add_mul]
  omega

theorem cap (l r : I → Nat) (v : S h b D B) : work l r v ≤ 1+2*v.x.k*2 := by
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  unfold ends Cache.cut
  split <;> split <;> omega

theorem recurse (d : I → Score) (z : I → Option Nat) (v : S h b D B)
    (p : more l r v = true) :
    Cache.glue (d v.x.i) (value d l r z (left v)) (value d l r z (right v)) = value d l r z v := by
  simp [more] at p
  unfold value
  cases w : v.x.k with
  | zero => omega
  | succ k =>
    conv => rhs; rw [Cache.patch,ite_eq_right p.1.2,ite_eq_right p.2]
    simp only [left,right,Divide.left,Divide.right,Divide.mid,w,Nat.add_sub_cancel]

theorem finish (d : I → Score) (z : I → Option Nat) (v : S h b D B)
    (p : more l r v = false) :
    (if decide (outside (l v.x.i) (r v.x.i) v.x.a v.x.z) then v.c
      else Cache.paint v.s (z v.x.i)) = value d l r z v := by
  unfold value
  cases w : v.x.k with
  | zero => simp only [Cache.patch,decide_eq_true_eq]
  | succ k =>
    rw [Cache.patch]
    simp only [decide_eq_true_eq]
    split
    · rfl
    · rename_i out
      have cov : covered (l v.x.i) (r v.x.i) v.x.a v.x.z := by
        by_cases y : covered (l v.x.i) (r v.x.i) v.x.a v.x.z
        · exact y
        · simp [more,w,y,out] at p
      rw [ite_eq_left cov]

def ctx (G : Ctx I) (h b D B : I → Nat) :=
  ((Divide.ctx G h b).use (State.x (D:=D) (B:=B))).extend
    (fun v => pair (Tree.store v.t) (pair (Tree.store v.s) (Memo.store v.c)))

theorem access (G : Ctx I) (h b D B : I → Nat) :
    Access G (ctx G h b D B) (fun x => x.x.i) :=
  (Divide.access G h b).comp (extend_access ..)

theorem limit (d : I → Score) (l r : I → Nat) (z : I → Option Nat) (v : S h b D B) :
    Memo.bound (value d l r z v) ≤ max (B v.x.i) ((z v.x.i).getD 0) := by
  refine Nat.le_trans (Memo.patch_bound ..) ?_
  have := v.t₂;have := v.s₂;have := v.c₂;omega

theorem run (a : G.Grid d) (o : G.Idx l) (q : G.Idx r) (g : G.Opt z)
    (k : G.Small h) (n : G.Count b) (dep : G.Small D) (lim : G.Count B) :
    (ctx G h b D B).Fast (fun v => Memo.store (value d l r z v)) := by
  let K := ctx G h b D B
  have w := Divide.read k.count n
  have e : Access (Divide.ctx G h b) K State.x := extend_access ..
  have u := access G h b D B
  have y := dep.pull u
  have f := lim.pull u
  have t : K.Tr State.t := ⟨K.here.right.left,y.le State.t₁,f.mono State.t₂⟩
  have s : K.Tr State.s := ⟨K.here.right.right.left,y.le State.s₁,f.mono State.s₂⟩
  have c : K.Box State.c := ⟨K.here.right.right.right,f.mono State.c₂⟩
  obtain ⟨l₁,r₁⟩ := c.push t
  have m₁ := (w.left.pull e).pair (t.left.rep.pair (s.left.rep.pair l₁.rep))
  have m₂ := (w.right.pull e).pair (t.right.rep.pair (s.right.rep.pair r₁.rep))
  have out : K.Test (fun v => decide (outside (l v.x.i) (r v.x.i) v.x.a v.x.z)) :=
    (((w.z.pull e).le (o.pull u)).or ((q.pull u).le (w.a.pull e))).same
      (by intro v;apply Bool.eq_iff_iff.mpr;simp [outside])
  have cov : K.Test (fun v => decide (covered (l v.x.i) (r v.x.i) v.x.a v.x.z)) :=
    (((o.pull u).le (w.a.pull e)).and ((w.z.pull e).le (q.pull u))).same
      (by intro v;apply Bool.eq_iff_iff.mpr;simp [covered])
  have test := (((Idx.const _ 0).lt (w.k.pull e)).and out.neg).and cov.neg
  have fuel := (k.pull u).le (t:=fun v => v.x.k) (fun v => v.x.fuel)
  have sc := Small.const K 2
  have cost := ((Small.const K 1).add ((sc.mul fuel).mul sc)).le (cap l r)
  refine Paid.quick (forkFast (P:=more l r) test (fun v => left v.val) (fun v => right v.val)
    ((m₁.pair m₂).use Subtype.val) ?_ ?_ (fun _ => ⟨rfl,rfl⟩)
    (fun v => pay v.val v.property) (fun v => Nat.le_add_right ..)) cost
  · apply Fast.same ((Box.choose out c (Box.paint s (g.pull u))).rep.use Subtype.val)
    exact fun v => congrArg Memo.store (finish d z v.val v.property)
  · let L := {v : S h b D B // more l r v = true}
    let V := (K.use (Subtype.val : L → _)).extend (fun v =>
      pair (Memo.store (value d l r z (left v.val))) (Memo.store (value d l r z (right v.val))))
    have a₁ : Access G V (fun v => v.val.x.i) := u.comp (extend_access ..)
    have width := (lim.max g.bound).pull a₁
    have first : V.Box (fun v => value d l r z (left v.val)) :=
      ⟨V.here.right.left,width.mono (fun _ => limit ..)⟩
    have last : V.Box (fun v => value d l r z (right v.val)) :=
      ⟨V.here.right.right,width.mono (fun _ => limit ..)⟩
    apply Fast.same (Box.glue (d:=fun v : L => d v.val.x.i) (a.pull a₁) first last).rep
    exact fun v => congrArg Memo.store (recurse d z v.val v.property)

end Patch

theorem Box.patch (a : G.Grid d) (o : G.Idx l) (q : G.Idx r) (g : G.Opt z)
    (k : G.Idx h) (small : G.Small h) (n : G.Idx b)
    (x : G.Tr t) (y : G.Tr s) (v : G.Box c) :
    G.Box (fun i => Cache.patch (d i) (l i) (r i) (z i) (h i) 0 (b i) (t i) (s i) (c i)) := by
  let D := fun i => (t i).height+(s i).height
  let B := fun i => max (max (Tree.bound (t i)) (Tree.bound (s i))) (Memo.bound (c i))
  let init : I → Patch.State h b D B := fun i =>
    ⟨Divide.start h b i,t i,s i,c i,Nat.le_add_right ..,Nat.le_add_left ..,
      Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..),
      Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..),Nat.le_max_right ..⟩
  have lim : G.Count B := (x.bound.max y.bound).max v.bound
  have res := Patch.run a o q g small n.2 (x.depth.add y.depth) lim
  exact ⟨res.pull (r:=init) ⟨fun _ => rfl,
     (Divide.beginHere k n).env.pair (x.rep.pair (y.rep.pair v.rep))⟩,
     (lim.max g.bound).mono (fun i => Patch.limit d l r z (init i))⟩

end Planar.SCPU.Ctx
