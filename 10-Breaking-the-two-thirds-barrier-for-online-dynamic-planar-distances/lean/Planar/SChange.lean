module
public import Planar.SPlant

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell
open Planar.QMinimum (Tree Score)
universe u
variable {I : Type u} {G : Ctx I} {t : I → Tree} {j m h b : I → Nat}
    {d : I → Score} {p : I → Bool}

theorem change_limit (d : Score) (m i : Nat) (p : Bool) (k a z : Nat) (t : Tree) :
    (Tree.change d m i p k a z t).height ≤ k+t.height ∧
    Tree.bound (Tree.change d m i p k a z t) ≤ max m (max i (Tree.bound t)) := by
  have base (k : Nat) (t : Tree) : (Tree.flag i p).height ≤ k+t.height ∧
      Tree.bound (Tree.flag i p) ≤ max m (max i (Tree.bound t)) := by
    unfold Tree.flag;split <;> simp only [Tree.height,Tree.bound] <;> omega
  induction k generalizing a z t with
  | zero => exact base 0 t
  | succ k ih =>
    rw [Tree.change];split
    · have h₁ := Tree.left_short t
      have h₂ := Tree.right_short t
      have b₁ := Tree.left_bound t
      have b₂ := Tree.right_bound t
      dsimp only
      split
      · have u := ih a ((a+z)/2) t.left
        have v := combine_bound d m (Tree.change d m i p k a ((a+z)/2) t.left) t.right
        constructor
        · simp only [Tree.combine,Tree.height];omega
        · omega
      · have u := ih ((a+z)/2) z t.right
        have v := combine_bound d m t.left (Tree.change d m i p k ((a+z)/2) z t.right)
        constructor
        · simp only [Tree.combine,Tree.height];omega
        · omega
    · exact base _ _

namespace Edit
structure State (t : I → Tree) (h b : I → Nat) where
  s : Divide.Slot h b
  y : Tree
  dep : y.height ≤ (t s.i).height
  lim : Tree.bound y ≤ Tree.bound (t s.i)

def goL (x : State t h b) : State t h b :=
  ⟨Divide.left x.s,x.y.left,Nat.le_trans (Tree.left_short _) x.dep,
    Nat.le_trans (Tree.left_bound _) x.lim⟩
def goR (x : State t h b) : State t h b :=
  ⟨Divide.right x.s,x.y.right,Nat.le_trans (Tree.right_short _) x.dep,
    Nat.le_trans (Tree.right_bound _) x.lim⟩
def next (j : I → Nat) (x : State t h b) :=
  if j x.s.i < Divide.mid x.s then goL x else goR x
def value (d : I → Score) (m j : I → Nat) (p : I → Bool) (x : State t h b) :=
  Tree.change (d x.s.i) (m x.s.i) (j x.s.i) (p x.s.i) x.s.k x.s.a x.s.z x.y

theorem next_i (j : I → Nat) (x : State t h b) : (next j x).s.i = x.s.i := by
  unfold next;split <;> rfl
theorem next_k (j : I → Nat) (x : State t h b) : (next j x).s.k = x.s.k-1 := by
  unfold next;split <;> rfl

theorem recurse (d : I → Score) (m j : I → Nat) (p : I → Bool) (x : State t h b)
    (e : Divide.more x.s = true) :
    let y := value d m j p (next j x)
    let q := decide (j x.s.i < Divide.mid x.s)
    Tree.combine (d x.s.i) (m x.s.i) (if q then y else x.y.left) (if q then x.y.right else y) =
      value d m j p x := by
  simp only [value,next,decide_eq_true_eq]
  cases u : x.s.k with
  | zero => simp [Divide.more,u] at e
  | succ k =>
    simp [Divide.more,u] at e
    conv => rhs;rw [Tree.change,ite_eq_left e]
    unfold Divide.mid
    split <;> simp only [goL,goR,Divide.left,Divide.right,Divide.mid,u,Nat.add_sub_cancel] <;> (split <;> first | rfl | contradiction)

def ctx (G : Ctx I) (t : I → Tree) (h b : I → Nat) :=
  ((Divide.ctx G h b).use (State.s (t:=t))).extend (fun x => Tree.store x.y)
theorem access (G : Ctx I) (t : I → Tree) (h b : I → Nat) :
    Access G (ctx G t h b) (fun x => x.s.i) :=
  (Divide.access G h b).comp (extend_access ..)

theorem tree (a : G.Tr t) (h b : I → Nat) : (ctx G t h b).Tr State.y :=
  ⟨(ctx G t h b).here.right,(a.depth.pull (access G t h b)).le State.dep,
    (a.bound.pull (access G t h b)).mono State.lim⟩

theorem limit (d : I → Score) (m j : I → Nat) (p : I → Bool) (x : State t h b) :
    (value d m j p x).height ≤ h x.s.i+(t x.s.i).height ∧
    Tree.bound (value d m j p x) ≤ max (m x.s.i) (max (j x.s.i) (Tree.bound (t x.s.i))) := by
  have u := change_limit (d x.s.i) (m x.s.i) (j x.s.i) (p x.s.i) x.s.k x.s.a x.s.z x.y
  have := x.s.fuel;have := x.dep;have := x.lim
  unfold value;omega

theorem run (a : G.Grid d) (u : G.Idx m) (o : G.Idx j) (q : G.Test p) (v : G.Tr t)
    (k : G.Small h) (n : G.Count b) :
    (ctx G t h b).Fast (fun s => Tree.store (value d m j p s)) := by
  let K := ctx G t h b
  have r := Divide.read k.count n
  have e : Access (Divide.ctx G h b) K State.s := extend_access ..
  have s := access G t h b
  have test := (o.pull s).lt (r.mid.pull e)
  have y := tree v h b
  have z := (k.pull s).le (t:=fun x => x.s.k) (fun x => x.s.fuel)
  refine Paid.quick (unrollFast (r.more.pull e) (fun x => next j x.val) ?_ ?_ ?_ ?_ ?_) z
  · have l := (r.left.pull e).pair y.left.rep
    have b₁ := (r.right.pull e).pair y.right.rep
    apply Fast.same ((cond test l b₁).use Subtype.val)
    intro x
    simp only [next,decide_eq_true_eq]
    split <;> rfl
  · apply Fast.same ((Tr.flag (o.pull s) (q.pull s)).rep.use Subtype.val)
    rintro ⟨x,f⟩
    dsimp only [value]
    cases w : x.s.k with
    | zero => rfl
    | succ z =>
      simp [Divide.more,w] at f
      rw [Tree.change,ite_eq_right (Nat.not_lt.mpr f)]
  · let L := {x : State t h b // Divide.more x.s = true}
    let V := (K.use (Subtype.val : L → _)).extend (fun x => Tree.store (value d m j p (next j x.val)))
    have o₁ : Access K V Subtype.val := extend_access ..
    have e₁ := s.comp o₁
    have x : V.Tr (fun x => value d m j p (next j x.val)) := by
      refine ⟨V.here.right,((k.add v.depth).pull e₁).le ?_,
        ((u.2.max (o.2.max v.bound)).pull e₁).mono ?_⟩
      · intro x;simpa only [next_i] using (limit d m j p (next j x.val)).1
      · intro x;simpa only [next_i] using (limit d m j p (next j x.val)).2
    have c := test.pull o₁
    have w := y.pull o₁
    apply Fast.same (Tr.combine (d:=fun x : L => d x.val.s.i) (a.pull e₁) (u.pull e₁)
      (Tr.choose c x w.left) (Tr.choose c w.right x)).rep
    exact fun x => congrArg Tree.store (recurse _ _ _ _ _ x.property)
  · intro x; change G.size (next j x.val).s.i = G.size x.val.s.i; rw [next_i]
  · rintro ⟨x,g⟩
    dsimp only
    rw [next_k]
    simp [Divide.more] at g;omega

def init (t : I → Tree) (h b : I → Nat) (i : I) : State t h b :=
  ⟨Divide.start h b i,t i,Nat.le_refl _,Nat.le_refl _⟩

end Edit

theorem Tr.change (a : G.Grid d) (u : G.Idx m) (o : G.Idx j) (q : G.Test p) (v : G.Tr t)
    (c : G.Idx h) (k : G.Small h) (n : G.Idx b) :
    G.Tr (fun i => Tree.change (d i) (m i) (j i) (p i) (h i) 0 (b i) (t i)) :=
  ⟨(Edit.run a u o q v k n.2).pull (r:=Edit.init t h b)
    ⟨fun _ => rfl,(Divide.beginHere c n).env.pair v.rep⟩,
   (k.add v.depth).le (fun _ => (change_limit ..).1),
   (u.2.max (o.2.max v.bound)).mono (fun _ => (change_limit ..).2)⟩

end Planar.SCPU.Ctx
