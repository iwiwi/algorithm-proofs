module

public import RangeMode.AgSwitch

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Tensor Probe

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I} {t n x : I → Nat}
  {α β : Type} {v : I → List α}

def steps (n t : Nat) := n*(t+1)

theorem steps_le {n m t s : Nat} (hn : n≤m) (ht : t≤s) : steps n t ≤ steps m s :=
  Nat.mul_le_mul hn (Nat.succ_le_succ ht)

theorem steps_ge (n t : Nat) : n ≤ steps n t :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem sweep {a : I → Tape} (he : Room e) (hn : Know e n)
    (start : Know e (fun i => a i 0))
    (next : ∀ {J : Type} {g : Env J} {f : J → I} {j : J → Nat},
      Refines e g f → Know g j → (∀ i, j i<n (f i)) →
      Know g (fun i => a (f i) (j i)) →
      Eval g (fun i => a (f i) (j i+1)) (fun i => t (f i))) :
    Eval e (fun i => a i (n i)) (fun i => steps (n i) (t i)) := by
  let r := fun i j (_ : Nat) => a i j
  have h := iterate0 (s:=1) (τ:=fun i _ => t i) (v:=r) he hn (fun _ _ => start)
    (fun _ hi => next (e.iter_refines n 1 r) (Know.index e n 1 r) (fun p => p.lt)
      (Know.acc e n 1 r hi)) 0 Nat.zero_lt_one
  apply h.mono
  intro i; rw [steps,total_const,Nat.mul_succ]; omega

/-- One finite choice per position. Selection time is uniform over all
legal positions, with no restriction on the list length. -/
structure Series (e : Env I) (v : I → List α) (t : I → Nat) : Prop where
  room : Room e
  length : Know e (fun i => (v i).length)
  entry : ∀ {J : Type} {g : Env J} {f : J → I} {j : J → Nat},
    Refines e g f → Know g j → ∀ h : ∀ i, j i<(v (f i)).length,
    Switch g (fun i => (v (f i))[j i]'(h i)) (fun i => t (f i))

theorem Series.pull (h : Series e v t) (hf : Refines e g f) :
    Series g (fun i => v (f i)) (fun i => t (f i)) :=
  ⟨h.room.pull hf,h.length.pull hf,fun hg hx hj => h.entry (hf.trans hg) hx hj⟩

theorem Series.map (h : Series e v t) (F : α → β) :
    Series e (fun i => (v i).map F) t := by
  refine ⟨h.room,h.length.congr (fun i => (List.length_map ..).symm),?_⟩
  intro J g f j hf hj hb
  have hl : ∀ i, j i < (v (f i)).length := fun i => by
    have := hb i; rw [List.length_map] at this; exact this
  exact ((h.entry hf hj hl).map F).congr (fun i => (List.getElem_map ..).symm)

theorem Series.mono (h : Series e v t) (ht : ∀ i, t i≤n i) : Series e v n :=
  ⟨h.room,h.length,fun hf hx hi => (h.entry hf hx hi).mono (fun _ => ht _)⟩

variable {L : I → List Axis}

theorem Series.axisAt (h : Series e L t) (hx : Know e x) (hl : ∀ i, x i<(L i).length) :
    Switch e (fun i => axis (L i) (x i)) t :=
  (h.entry (Refines.refl e) hx hl).congr (fun i => (getD_eq (hl i) _).symm)

theorem Series.fold (h : Series e L t) (hx : Know e x) (hl : ∀ i, x i≤(L i).length)
    (D : List Axis → Nat) (A : Axis → Nat) (empty : D []=1)
    (step : ∀ l s, D (l::s)=A l*D s)
    (pos : ∀ i j, 0<D ((L i).drop j))
    (bound : ∀ i j, D ((L i).drop j)<2^(e.a i).w) :
    Eval e (fun i => D ((L i).drop (x i))) (fun i => steps (L i).length (t i)) := by
  let a := fun i j => D ((L i).drop ((L i).length-j))
  let n := fun i => (L i).length-x i
  have hz : Know e (fun i => a i 0) := h.room.one.congr (fun i => by simp [a,empty])
  have hs : Eval e (fun i => a i (n i)) (fun i => steps (n i) (t i)) := by
    apply sweep (t:=t) h.room (h.length.sub hx) hz
    intro J g f j hf hj hjl hacc
    let k := fun i => (L (f i)).length-j i-1
    have hk : Know g k := ((h.length.pull hf).sub hj).sub (h.room.pull hf).one
    have hp (i) : k i<(L (f i)).length := by have := hjl i; unfold k; omega
    have eq (i) : D ((L (f i)).drop (k i)) =
        A (axis (L (f i)) (k i))*a (f i) (j i) := by
      rw [axis_drop (hp i),step]
      have := hjl i
      rw [show k i + 1 = (L (f i)).length-j i by unfold k; omega]
    have hw : Word g (fun i => A (axis (L (f i)) (k i))*a (f i) (j i)) := by
      intro i; dsimp only; rw [←eq,hf.same]; exact bound _ _
    have hh := (((h.pull hf).axisAt hk hp).map A).nat
      (hw.le (fun i => Nat.le_mul_of_pos_right _ (pos _ _)))
    apply (hh.mul (hacc.eval _) hw).congr
    intro i
    rw [←eq]
    simp only [a,k,Nat.sub_sub]
  apply (hs.mono (s:=fun i => steps (L i).length (t i))
    (fun i => steps_le (Nat.sub_le ..) (Nat.le_refl _))).congr
  intro i; simp [a,n,Nat.sub_sub_self (hl i)]

end RangeMode.AG
