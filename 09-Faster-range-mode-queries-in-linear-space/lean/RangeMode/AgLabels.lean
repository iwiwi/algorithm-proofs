module

public import RangeMode.AgMaskIndex

@[expose] public section

namespace RangeMode.AG
open Packet Bulk

variable {I : Type} {e : Env I} {t n k j x y : I → Nat} {C : I → List Bool}

theorem Know.power (hx : Know e x) (hn : Know e n) (he : Room e)
    (hp : ∀ i, 0<x i) (hw : Word e (fun i => x i^n i)) :
    Eval e (fun i => x i^n i) n := by
  have hz := he.one.congr (y:=fun i => x i^0) (fun _ => (Nat.pow_zero _).symm)
  have go : Eval e (fun i => x i^n i) (fun i => steps (n i) 0) := by
    apply sweep (a:=fun i j => x i^j) (t:=fun _ => 0) he hn hz
    intro J g f j hf _ hj h
    apply (h.mul (hx.pull hf) _).congr (fun _ => (Nat.pow_succ ..).symm)
    intro i
    dsimp only; rw [←Nat.pow_succ,hf.same]
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (hp _) (hj i)) (hw _)
  exact go.mono (fun _ => by simp [steps])

theorem Know.digitQuot (hy : Know e y) (hx : Know e x) (hn : Know e n) (he : Room e) :
    Eval e (fun i => y i/x i^n i) n := by
  have hz := hy.congr (y:=fun i => y i/x i^0) (fun _ => by simp)
  have go : Eval e (fun i => y i/x i^n i) (fun i => steps (n i) 0) := by
    apply sweep (a:=fun i j => y i/x i^j) (t:=fun _ => 0) he hn hz
    intro J g f j hf _ _ h
    exact (h.div (hx.pull hf)).congr (fun _ => by rw [Nat.div_div_eq_div_mul,Nat.pow_succ])
  exact go.mono (fun _ => by simp [steps])

theorem Eval.test (hx : Eval e x t) (hy : Eval e y t) (he : Room e) :
    Switch e (fun i => decide (x i≤y i)) t := by
  have h := hy.choose hx ((Know.zero e).eval t) (he.one.eval t)
  apply ((h.switch he (P:=2) (fun _ => by split <;> decide)).map
    (fun j => decide (j=1))).congr
  intro i
  split
  · rw [decide_eq_false (show ¬x i≤y i by omega)]; rfl
  · rw [decide_eq_true (show x i≤y i by omega)]; rfl

theorem mask_series (hk : Know e k) (hj : Know e j) (he : Room e)
    (hl : ∀ i, j i<2^k i) (hw : Word e (fun i => 2^k i)) :
    Series e (fun i => maskAt (k i) (j i)) (fun _ => 0) := by
  refine ⟨he,hk.congr (fun i => (mask_length (hl _)).symm),?_⟩
  intro J g f x hf hx h
  have hp (i) : x i<k (f i) := by have := h i; rwa [mask_length (hl _)] at this
  have hg := he.pull hf
  have hr := ((hk.pull hf).sub hg.one).sub hx
  have ht := hr.add hg.one (fun i => Nat.lt_of_le_of_lt
    (Nat.le_trans (by have := hp i; omega : k (f i)-1-x i+1≤k (f i))
      (Nat.le_of_lt (Nat.lt_two_pow_self))) (hw.pull hf i))
  have hb := hr.pow ((hw.pull hf).le (fun _ => Nat.pow_le_pow_right (by decide) (by omega)))
  have hu := ht.pow ((hw.pull hf).le
    (fun i => Nat.pow_le_pow_right (by decide) (by have := hp i; omega)))
  apply (Eval.test hb ((hj.pull hf).mod hu) hg).congr
  intro i
  exact (mask_bit (hl (f i)) (hp i)).symm.trans (getD_eq (h i) false)

theorem path_series (q : Tile) (hk : Know e k) (hx : Know e x) (he : Room e)
    (hm : Word e (fun _ => q.M)) :
    Series e (fun i => q.paths (k i) (x i)) k := by
  refine ⟨he,hk.congr (fun _ => (q.path_len ..).symm),?_⟩
  intro J g f j hf hj h
  have hp (i) : j i<k (f i) := by have := h i; rwa [Tile.path_len] at this
  have hg := he.pull hf
  have ha := (Know.lit q.M hm).pull hf
  have ht := ((hx.pull hf).digitQuot ha hj hg).mono
    (s:=fun i => k (f i)) (fun i => Nat.le_of_lt (hp i))
  apply ((ht.mod (ha.eval _)).switch hg (P:=q.M) (fun _ => Nat.mod_lt _ q.hm)).congr
  intro i
  exact (path_digit q (hp i) _).symm.trans (getD_eq (h i) 0)

theorem weight_len (b : List Bool) : weight b≤b.length := by
  induction b with
  | nil => exact Nat.le_refl _
  | cons c b ih => cases c <;> rw [weight,List.length_cons] <;> omega

theorem weight_drop {b : List Bool} {i : Nat} (hi : i<b.length) :
    weight (b.drop i) = weight (b.drop (i+1)) + b[i].toNat := by
  rw [List.drop_eq_getElem_cons hi]
  cases b[i] <;> rfl

theorem Series.count (h : Series e C (fun _ => 0)) (hw : Word e (fun i => (C i).length)) :
    Eval e (fun i => weight (C i)) (fun i => (C i).length) := by
  let a := fun i j => weight ((C i).drop ((C i).length-j))
  have hz : Know e (fun i => a i 0) := (Know.zero e).congr (fun i => by simp [a,weight])
  have go : Eval e (fun i => a i (C i).length) (fun i => steps (C i).length 0) := by
    apply sweep (a:=a) (t:=fun _ => 0) h.room h.length hz
    intro J g f j hf hj hl hv
    let x := fun i => (C (f i)).length-j i-1
    have hx : Know g x := ((h.length.pull hf).sub hj).sub (h.room.pull hf).one
    have hp (i) : x i<(C (f i)).length := by have := hl i; unfold x; omega
    have he (i) : a (f i) (j i+1)=a (f i) (j i)+((C (f i))[x i]'(hp i)).toNat := by
      unfold a
      rw [←Nat.sub_sub,weight_drop (hp i),
        show x i+1=(C (f i)).length-j i by have := hl i; unfold x; omega]
    have hb : Know g (fun i => ((C (f i))[x i]'(hp i)).toNat) := by
      apply ((h.entry hf hx hp).map Bool.toNat).nat
      intro i
      dsimp only
      have := (h.room.pull hf).width i
      cases (C (f i))[x i]'(hp i) <;> exact Nat.lt_trans (by decide) this
    apply (hv.add hb _).congr (fun i => (he i).symm)
    intro i
    dsimp only; rw [←he,hf.same]
    exact Nat.lt_of_le_of_lt (weight_len _) (Nat.lt_of_le_of_lt
      (by rw [List.length_drop]; exact Nat.sub_le ..) (hw _))
  apply (go.mono (s:=fun i => (C i).length) (fun _ => by simp [steps])).congr
  intro i; simp [a]

theorem Series.combine {α β γ δ : Type} {A : I → α} {B : I → List β} {D : I → List γ}
    (h : Series e B t) (g : Series e D t) (a : Switch e A t) (F : α → β → γ → δ)
    (hl : ∀ i, (D i).length=(B i).length) :
    Series e (fun i => List.zipWith (F (A i)) (B i) (D i)) t := by
  refine ⟨h.room,h.length.congr (fun i => by simp [hl]),?_⟩
  intro J g' f j hf hj hp
  have hb (i) : j i<(B (f i)).length := by simpa [hl] using hp i
  have hd (i) : j i<(D (f i)).length := by rw [hl]; exact hb i
  exact (((a.pull hf).zip (h.entry hf hj hb) F).zip (g.entry hf hj hd) (fun G x => G x)).congr
    (fun _ => List.getElem_zipWith.symm)

end RangeMode.AG
