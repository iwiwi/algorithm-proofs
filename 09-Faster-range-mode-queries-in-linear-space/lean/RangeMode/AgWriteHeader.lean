module

public import RangeMode.AgBack

@[expose] public section

namespace RangeMode.AG
open RAM Machine

theorem four_digits {I : Type} {e : Env I} {a : I → Band.Params} (ht : Timing e a)
    (A : I → List Nat) : Access e (fun _ => 4) (fun i => fields (A i) (a i)) (fun _ => 0) := by
  constructor
  intro J g f j hf hj hi
  have h := ht.pull hf
  apply (hj.eqIf (Know.zero g) h.q (hj.eqIf h.room.one h.b
    (hj.eqIf h.room.two h.r h.v))).congr
  intro i; have := hi i; unfold fields
  split <;> first | rfl | split <;> first | rfl | split <;> first | rfl | split <;> first | rfl | omega

theorem header_outcome (A : List Nat) (a : Band.Params) (m : Tape) :
    outcome (paint m (Concrete.cap A.length) 4 (fields A a)) (Concrete.cap A.length+4)
      (imageBase A.length) (Fine.data a.board A).size (Fine.read (Fine.data a.board A)) =
      install A a m := by
  unfold install writeFields
  rw [show 5=4+1 from rfl,←paint_succ m (fields A a) _ 4,fields4]
  funext j
  change put (paint _ _ _ (image (Fine.data a.board A))) _ _ j = _
  simp only [put,paint]
  by_cases hj : j=Concrete.cap A.length+4
  · rw [ite_eq_left hj,ite_eq_right (by unfold imageBase; omega),ite_eq_left hj]
  simp only [ite_eq_right hj]

namespace Front

def prefixOut := fill back bound (fun _ => 4) digits

theorem writeDigits : Act back prefixOut (fun _ => 4) := by
  have h : Region back bound bound (fun _ => 4) :=
    ⟨backRoom,fun _ => Nat.zero_le _,fun _ => Nat.le_refl _,
      fun i => Nat.le_of_lt (available.limit i),knownBound,timing.lit _ (by decide)⟩
  exact h.constant (four_digits timing (fun i => i.A))

theorem writeHigh {t : Front → Nat}
    (hw : Writes base (fun i => Fine.cells i.a.board i.A) rows t space) :
    Act back out t := by
  have hf : Refines base ((back.replace prefixOut).showing bound) id :=
    back.hold (fun _ => paint_prefix (Nat.le_refl _))
  have hz : Zone (back.replace prefixOut) bound gap start (fun i => 2*i.offset+i.space) :=
    available.safe (fun _ => paint_prefix (Nat.le_refl _))
      (fun i j _ => ite_eq_right (by dsimp only [start,bound,imageBase]; omega))
  have hh : Writes base offset (fun i => Fine.read (Fine.data i.a.board i.A)) t space :=
    (hw.congr (fun i => band_agree i.a i.A)).resize (fun i => band_size i.a i.A)
  have hc := writeDigits.atTime (s:=t) 5 (by intro i; omega)
  apply (hc.thenDo (hh hf hz)).congr
  exact fun i j _ => congrFun (header_outcome i.A i.a i.m) j

theorem makeHigh {t : Subject → Nat} (ht : ∀ i : Subject, i.n≤t i)
    (hw : Writes base (fun i => Fine.cells i.a.board i.A) rows (fun i => t i.toSubject) space) :
    MakeHigh t := by
  apply (known.act (writeHigh hw)).atTime 3
  intro i
  have := ht i.toSubject
  unfold clock; omega

end Front

end RangeMode.AG
