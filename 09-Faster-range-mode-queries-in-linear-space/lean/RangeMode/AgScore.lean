module

public import RangeMode.AgJumps

@[expose] public section

namespace RangeMode.AG
open Thin Digits Probe Packed Deep Fringe Ladder

open Jump Sweep

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I} {m : I → Mem}
  {t n x y k d Q r : I → Nat}

theorem Reader.prefixGet (hm : Reader e m) (he : Room e)
    (hp : Know e n) (ht : Know e t) (hd : Know e d) (hq : Know e Q)
    (hk : Know e k) (hx : Know e x)
    (hz : Word e (fun i => 2^t i))
    (hw : Word e (fun i => d i*Q i)) (hj : ∀ i, n i*t i*t i*t i*t i = d i*Q i) :
    Know e (fun i => Four.get (d i) (Q i) (n i) (t i) (m i) (k i) (x i)) := by
  apply hd.casesLE hk
  · apply (Know.zero _).congr
    intro i
    rw [Four.get,ite_eq_left i.property]
  let P := fun i => k i<d i
  let g := e.cut P
  have hl : Word g (fun j => n j.val*t j.val*t j.val*t j.val*t j.val) := by
    intro j; dsimp only; rw [hj]; exact hw _
  have hs : Word g (fun j => Digits.pair (Q j.val) (k j.val) (min (x j.val) (Q j.val))) := by
    intro j
    apply Nat.lt_of_le_of_lt _ (hw _)
    apply Nat.le_trans _ (Nat.mul_le_mul_right (Q j.val) j.property)
    rw [Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.min_le_right _ _) _
  have h₁ := (hm.cut P).four (he.cut P) (hp.cut P) (ht.cut P)
    ((hk.addr.pair (hx.min hq).addr hq.addr he).pull (e.on_refines (Subtype.val : Subtype P → I))
      |>.know hs) (hz.pull (e.on_refines _)) hl
  have h₂ := (hm.cut P).four (he.cut P) (hp.cut P) (ht.cut P)
    ((hk.cut P).mul (hq.cut P) (fun j => Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.le_of_lt j.property)) (hw j.val))) (hz.pull (e.on_refines _)) hl
  apply (h₁.sub h₂).congr
  intro j
  rw [Four.get,ite_eq_right (Nat.not_le.mpr j.property)]

/-- Scalar parameters and physical access needed by the prefix and palette calls. -/
structure Indexing (e : Env I) (a : I → Band.Params) (A : I → List Nat) : Prop where
  room : Room e
  width : ∀ i, (e.a i).w = bits (a i)
  small : ∀ i, (A i).length < (a i).N
  data : Reader e (fun i => Fine.read (Fine.data (a i).board (A i)))
  d : Know e (fun i => (a i).d)
  Q : Know e (fun i => (a i).Q)
  t : Know e (fun i => (a i).t)
  pages : Know e (fun i => (a i).pages)

variable {a : I → Band.Params} {A : I → List Nat}

theorem Indexing.pull (h : Indexing e a A) (hf : Refines e g f) :
    Indexing g (fun j => a (f j)) (fun j => A (f j)) :=
  ⟨h.room.pull hf,fun j => (hf.same j ▸ h.width (f j) : (g.a j).w = bits (a (f j))),
    fun j => h.small (f j),h.data.pull hf,h.d.pull hf,h.Q.pull hf,h.t.pull hf,h.pages.pull hf⟩

theorem eqKey (a : I → Band.Params) (A : I → List Nat) (i : I) :
    (a i).common.p.keyRead (Fine.read (Fine.data (a i).board (A i))) =
      (a i).common.p.key (A i) := by
  apply Base.key_read
  exact left_part (Fine.reads _ _)

theorem Indexing.key (h : Indexing e a A) (hk : Know e k) :
    Know e (fun i => (a i).common.p.key (A i) (k i)) := by
  have hd : Know e (fun i => (a i).common.p.d) :=
    h.d.congr (fun i => (a i).eq_d.symm)
  apply (hk.ltIf hd (h.data.nat hk) (Know.zero _)).congr
  intro i
  rw [←eqKey a A i]; rfl

theorem Indexing.counts (h : Indexing e a A) (hk : Know e k) (hx : Know e x) :
    Know e (fun i => (a i).common.P (A i) (k i) (x i)) := by
  have hz : Word e (fun i => 2^(a i).t) := by
    intro i; rw [h.width]; exact z_small _
  have hw : Word e (fun i => (a i).d*(a i).Q) := by
    intro i
    rw [h.width]
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_trans (a i).dq (a i).QN) (a i).QN)
    rw [←Nat.pow_two]; exact limbs (by decide)
  apply ((h.data.view h.d).prefixGet h.room h.pages h.t h.d h.Q hk hx hz hw
    (fun i => (a i).jumps)).congr
  intro i
  let s := (a i).board
  have hd : s.p.p.d = (a i).d := (a i).eq_d
  have hq : s.Q = (a i).Q := (a i).eq_q
  have hn : (A i).length<s.Q*s.B := by
    rw [hq,show s.B=(a i).B from rfl,(a i).QB]
    exact h.small i
  have hm : Agrees (s.p.p.d+(s.jumps (A i).length+s.f.volume (A i)))
      (Fine.read (Fine.data s (A i)))
      (Thin.append s.p.p.d (s.p.p.keyMem (A i))
        (Thin.append (s.jumps (A i).length) (Four.writeRows s.Q s.pages s.p.a.b.p.t (s.p.P (A i)))
          (s.f.write (A i)))) := Fine.reads _ _
  have hh : Four.get s.p.p.d s.Q s.pages s.p.a.b.p.t
      (view (Fine.read (Fine.data s (A i))) s.p.p.d) = s.p.P (A i) :=
    Four.get_eq (Base.rows (p:=s.p.p) (A:=A i) hn) s.cells (s.p.p.extent (A i))
      (left_part (right_part hm))
  rw [hd,hq] at hh
  exact congrFun (congrFun hh (k i)) (x i)

theorem Indexing.score (h : Indexing e a A) (hx : Know e x) (hy : Know e y) (hk : Know e k) :
    Know e (fun i => RangeMode.score ((a i).common.P (A i)) (x i) (y i) (k i)) :=
  (h.counts hk hy).sub (h.counts hk hx)

end RangeMode.AG
