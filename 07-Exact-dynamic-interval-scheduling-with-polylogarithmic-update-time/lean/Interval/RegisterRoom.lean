module

public import Interval.RegisterOpening

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Registers

open Storage (after entry Account Banks Sees Pathway valid)

variable {w : Params} {a : Action τ} {xs : Jobs τ} {b : Nat}
   {c : Banks τ} {v : Done τ} {t h d i : Nat} {es : List (Edit τ.T)}

theorem scratch_bound (l : Device.Ledger w a v c t h d) (le : i ≤ t) :
    scratch (after (entry w a) i) ≤ h := by
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · rw [l.path.endAt,(Scratch.end_size v).1]
    exact Nat.zero_le _
  · obtain ⟨_,_,_,_,ok⟩ := l.path.inside lt
    exact ok

theorem call_bound (cur : Device.Current w xs a b es) :
    (Device.run w a).peak ≤ ceiling w.n :=
  Nat.le_trans cur.peak (capacity_room w).2.1

theorem room_at (tight : Narrow w) (r : Ready w a) (cur : Device.Current w xs a b es)
    (l : Device.Ledger w a v c t h d) (le : i ≤ t) :
    RoomAt (scale w tight) (after (entry w a) i) := by
  have peak := call_bound cur
  obtain ⟨q,valid,clean,size⟩ := all_banks r cur l le
  obtain ⟨sum,bits⟩ := Counter.bounded r i
  have lim := (capacity_room w).2.2
  have elapsed := l.clockBound
  have high := l.peak
  have space := scratch_bound l le
  refine ⟨?_,bits,?_,q,⟨clean,?_⟩,valid⟩
  all_goals simp only [scale]; omega

structure FieldCheck (σ : Scale) (x : Config τ .finished) : Prop where
  room : RoomAt σ x
  values : fields σ σ.cap x

theorem safe (tight : Narrow w) (r : Ready w a) (cur : Device.Current w xs a b es)
    (l : Device.Ledger w a v c t h d) (le : i ≤ t) :
    FieldCheck (scale w tight) (after (entry w a) i) := by
  have val : ∀ δ, i+2 ≤ δ → fields (scale w tight) δ (after (entry w a) i) := by
    induction i with
    | zero => exact fun _ lo => entry_fields tight r lo
    | succ i ih =>
      have lt := Nat.le_of_succ_le le
      exact grow (room_at tight r cur l lt) (ih lt)
  exact ⟨room_at tight r cur l le,val _
    (by have := l.clockBound; have := (capacity_room w).2.2; simp only [scale]; omega)⟩

end Registers
end Engine
end Interval.Live
