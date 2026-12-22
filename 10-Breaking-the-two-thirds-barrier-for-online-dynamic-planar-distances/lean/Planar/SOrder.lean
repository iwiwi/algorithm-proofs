module
public import Planar.SBinary

@[expose] public section

namespace Planar.SCPU
open Cell QBox
open scoped Classical

def box (r : QBox.Box) := pair (seq nat r.rows) (seq nat r.cols)

theorem halves_length (k : Nat) (X : List Nat) :
    (halves k X).length ≤ 1+4*k*X.length := by
  induction k generalizing X with
  | zero => simp [halves]
  | succ k ih =>
    rw [halves];split
    · simp
    rename_i h
    have p := List.length_pos_iff.mpr h
    have s := Nat.add_le_add (ih (QBox.left X k)) (ih (QBox.right X k))
    rw [List.length_cons,List.length_cons,List.length_append]
    rw [show ∀ a b : Nat, 1+a+(1+b) = 2+(a+b) by intros;omega,
      ←Nat.mul_add,sum_length] at s
    rw [Nat.mul_succ,Nat.add_mul];omega

namespace Ctx
open Binary
variable {I : Type} {G : Ctx I} {A : I → Type} {L : ∀ i, List (A i)}
    {a : ∀ i, A i → Nat} {code : ∀ i, A i → Cell} {h n : I → Nat} {X : I → List Nat}

theorem Keys.order (keys : G.Keys L code a) (u : G.Small h) (k : G.Idx h)
    (xs : G.Fast (fun i => seq (code i) (L i))) :
    G.Paid (fun i => seq (code i) (Radix.order (a i) (h i) (L i))) (fun i => (L i).length) := by
  let v := fun j : State L h => Radix.order (a j.i) j.k j.xs
  let Y := fun j => seq (code j.i) (v j)
  apply Binary.run keys u k xs Y
  · let H := (Binary.ctx G L code h).on (fun v => more v = false)
    apply Fast.same H.here.right.right
    rintro ⟨x,p⟩
    change seq (code x.i) x.xs = seq (code x.i) (Radix.order _ x.k x.xs)
    cases z : x.k
    · rfl
    · simp [more,z] at p;rw [p,Radix.nil]
  · let H := ret G L code a h Y
    let l := fun j : Live L h => v (Binary.left a j.val)
    let r := fun j : Live L h => v (Binary.right a j.val)
    have m := append (G:=H) (A:=fun j => A j.val.i) (L:=l) (R:=r)
      (code:=fun j => code j.val.i) H.here.right.left H.here.right.right
    refine Paid.same (m.le ?_) ?_
    · intro j
      unfold l v
      refine Nat.le_trans (Nat.le_of_eq (Radix.perm (a j.val.i) (Binary.left a j.val).k (Binary.left a j.val).xs).length_eq) ?_
      exact List.length_filter_le ..
    · intro j
      simp only [Y,l,r,v,Binary.left,Binary.right]
      have := active j
      cases p : j.val.k with
      | zero => omega
      | succ k => simp only [Nat.add_sub_cancel,Radix.order]

theorem ordered (xs : G.Fast (fun i => seq nat (X i))) (lim : G.Idx n)
    (h : ∀ i, QBox.inside (X i) (n i)) :
    G.Paid (fun i => seq nat (QFast.order (X i))) (fun i => (X i).length) :=
  ((Keys.num lim.2 h).order (lim.2.log.add (Small.const _ 1)) lim.log2.increment xs).same
    (fun i => congrArg _ (Radix.order_eq (h i).block))

theorem halves (xs : G.Fast (fun i => seq nat (X i))) (lim : G.Idx n)
    (h : ∀ i, QBox.inside (X i) (n i)) :
    G.Paid (fun i => seq box (QBox.halves (QBox.depth (n i)) (X i))) (fun i => (X i).length) := by
  let d := fun i => QBox.depth (n i)
  let B := fun _ : I => Nat
  let a := fun _ : I => @id Nat
  let c := fun _ : I => nat
  let Z := @State I B X d
  let Y := fun v : Z => seq box (QBox.halves v.k v.xs)
  have u : G.Small d := lim.2.log.add (Small.const _ 1)
  have y := Keys.num lim.2 h
  apply Binary.run y u lim.log2.increment xs Y
  · let H := (Binary.ctx G X c d).on (fun v => more v = false)
    have t := (idx G X c u).use (Subtype.val : {v : Z // more v = false} → Z)
    have z := H.here.right.right
    apply Fast.same (cond (t.eq (Idx.const _ 0)) ((z.pair z).pair H.null) H.null)
    rintro ⟨x,p⟩
    simp only [H,Binary.ctx,on,use,extend,shift,tl,Y,decide_eq_true_eq]
    cases e : x.k with
    | zero => rfl
    | succ j =>
      simp [more,e] at p
      simp [p,QBox.halves]
  · let H := ret G X c a d Y
    let l := fun j : Live (A:=B) X d => QBox.halves (j.val.k-1) (QBox.left j.val.xs (j.val.k-1))
    let r := fun j : Live (A:=B) X d => QBox.halves (j.val.k-1) (QBox.right j.val.xs (j.val.k-1))
    have b : Access (Binary.ctx G X c d) H Subtype.val := extend_access ..
    have dep := ((Binary.depth G X c u).pull b)
    have m := append (G:=H) (A:=fun _ => QBox.Box) (L:=l) (R:=r) (code:=fun _ => box)
      H.here.right.left H.here.right.right
    have z : H.Paid (fun i => seq box (l i ++ r i)) (fun i => charge i.val) := by
      apply m.product (((Small.const H 4).mul dep).add (Small.const _ 1))
      intro i
      refine Nat.le_trans (halves_length ..) ?_
      have e : (QBox.left i.val.xs (i.val.k-1)).length ≤ i.val.xs.length := List.length_filter_le ..
      have := Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.sub_le i.val.k 1)) e
      simp only [charge,Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.one_mul]
      omega
    have step := (Binary.move y u).pull b
    have lo := step.left.right.right
    have hi := step.right.right.right
    apply Paid.same ((lo.pair hi).pair ((hi.pair lo).pair z))
    intro i
    change pair (box ⟨QBox.left i.val.xs _, QBox.right i.val.xs _⟩)
      (pair (box ⟨QBox.right i.val.xs _, QBox.left i.val.xs _⟩) (seq box (l i ++ r i))) = _
    obtain ⟨q,w⟩ := active i
    unfold Y l r
    cases e : i.val.k with
    | zero => omega
    | succ k => simp only [Nat.add_sub_cancel,QBox.halves,ite_eq_right w,cons]

end Ctx
end Planar.SCPU
