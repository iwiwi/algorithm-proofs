module

public import Interval.DeviceTheorem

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

variable {b c e : Banks τ} {x y : Config τ .finished} {h g : Heap τ}
  {t k d B i : Nat}

theorem clean_prefix (r : Phys.Clean B g) (p : h <+: g) : Phys.Clean B h := by
  have step {i : Nat} {a : Cell τ} (u : h[i]? = some a) : g[i]? = some a := by
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp u
    exact List.getElem?_eq_some_iff.mpr ⟨Nat.lt_of_lt_of_le lt p.length_le,
      (p.getElem lt).symm.trans eq⟩
  exact ⟨fun i a u => r.order i a (step u),fun i a u => r.size i a (step u)⟩

structure Earlier (b c : Banks τ) : Prop where
  all : ∀ {g}, Sees b g → Sees c g
  cold : b.cold <+: c.cold
  count : b.count ≤ c.count

theorem Earlier.id (b : Banks τ) : Earlier b b :=
  ⟨fun h => h,List.prefix_refl _,Nat.le_refl _⟩

theorem Earlier.append (u : Earlier b c) (v : Earlier c e) : Earlier b e :=
  ⟨fun h => v.all (u.all h),u.cold.trans v.cold,Nat.le_trans u.count v.count⟩

theorem earlier_move {a : Port} (s : Storage.Shift b a c) : Earlier b c := by
  refine ⟨fun p => p.extend s,?_,s.size.1⟩
  cases s with
  | stay | write => exact List.prefix_refl _
  | freeze eq => rw [eq]; exact List.nil_prefix

theorem earlier (r : Pathway b x c y t k d) : Earlier b c := by
  induction r with
  | one _ _ _ mv _ => exact earlier_move mv
  | append _ _ il ir => exact il.append ir

theorem throughout (r : Pathway b x c y t k d) (le : i ≤ t) :
    ∃ q, valid q (after x i) ∧ Earlier q c := by
  induction r generalizing i with
  | @one b c _ _ _ before mv done =>
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · exact ⟨_,before,earlier_move mv⟩
    · exact ⟨_,done,.id c⟩
  | @append b c e x y z n h d m g f r s il ir =>
    by_cases a : i ≤ n
    · obtain ⟨q,ok,v⟩ := il a
      exact ⟨q,ok,v.append (earlier s)⟩
    · rw [show i = n+(i-n) by omega,Storage.after_add,r.endAt]
      exact ir (by omega)

structure Good (B : Nat) (q : Banks τ) : Prop where
  live : Phys.Clean B q.live
  cold : Phys.Clean B q.cold

theorem Good.seen (v : Good B b) (p : Sees b h) :
    Phys.Clean B h ∧ h.length ≤ b.count := by
  rw [Storage.Banks.count]
  rcases p with l|r
  · exact ⟨clean_prefix v.live l,Nat.le_trans l.length_le (Nat.le_add_left ..)⟩
  · exact ⟨clean_prefix v.cold r,Nat.le_trans r.length_le (Nat.le_add_right ..)⟩

theorem Good.before (v : Good B c) (p : Earlier b c) : Good B b :=
  ⟨(v.seen (p.all (Storage.sees_live b))).1,clean_prefix v.cold p.cold⟩

end Registers
end Engine
end Interval.Live
