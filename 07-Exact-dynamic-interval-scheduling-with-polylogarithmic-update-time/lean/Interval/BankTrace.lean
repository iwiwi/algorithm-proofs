module

public import Interval.BankStep

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Storage

variable {b c e : Banks τ} {x y z : Config τ .finished} {n m h g d : Nat}

/-- Consecutive configurations, recording the allocation cursor and
the number of new records in every transition. The frozen bank remains
charged in full until delivery. -/
inductive Pathway : Banks τ → Config τ .finished → Banks τ → Config τ .finished →
    Nat → Nat → Nat → Prop where
  | one {b c : Banks τ} {a} (i : Instr τ a) (s : Stack τ .finished a)
      (before : valid b (.live i s)) (mv : Shift b .finished c)
      (after : valid c (next (program τ) (.live i s))) :
      Pathway b (.live i s) c (next (program τ) (.live i s))
        1 (scratch (.live i s)) (c.count-b.count)
  | append {b c e x y z n h d m g f} :
      Pathway b x c y n h d → Pathway c y e z m g f →
      Pathway b x e z (n+m) (max h g) (d+f)


theorem Pathway.last (p : Pathway b x c y n h d) : valid c y := by
  induction p with
  | one _ _ _ _ after => exact after
  | append _ _ _ ir => exact ir

theorem Pathway.total (p : Pathway b x c y n h d) :
    b.count + d = c.count ∧ d ≤ 5*n := by
  induction p with
  | one _ _ _ mv _ => have := mv.size; omega
  | append _ _ il ir => omega

theorem trace (steps : Steps (program τ) x y n h) (ok : valid b x) :
    ∃ c d, Pathway b x c y n h d := by
  induction steps generalizing b with
  | one i s =>
    obtain ⟨c,mv,v⟩ := transition ok
    exact ⟨_,_,.one i s ok mv v⟩
  | append _ _ il ir =>
    obtain ⟨c,d,l⟩ := il ok
    obtain ⟨e,f,r⟩ := ir l.last
    exact ⟨e,_,.append l r⟩

/-- Index into the actual driver, from zero at its entry point. -/
def after (x : Config τ .finished) : Nat → Config τ .finished
  | 0 => x
  | i+1 => next (program τ) (after x i)

theorem after_add (x : Config τ .finished) (i j : Nat) :
    after x (i+j) = after (after x i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← Nat.add_assoc,after,ih,after]

theorem Pathway.endAt (p : Pathway b x c y n h d) : after x n = y := by
  induction p with
  | one => rfl
  | append _ _ il ir => rw [after_add,il,ir]

theorem Pathway.inside (p : Pathway b x c y n h d) {i : Nat} (lt : i < n) :
    ∃ q, valid q (after x i) ∧ b.count ≤ q.count ∧ q.count ≤ c.count ∧
      scratch (after x i) ≤ h := by
  induction p generalizing i with
  | @one b c _ _ _ before mv _ =>
    have : i = 0 := by omega
    subst i
    exact ⟨b,before,Nat.le_refl _,mv.size.1,Nat.le_refl _⟩
  | @append b c e x y z n h d m g f r s il ir =>
    have := r.total
    have := s.total
    by_cases le : i < n
    · obtain ⟨q,ok,size⟩ := il le
      exact ⟨q,ok,by omega⟩
    · obtain ⟨q,ok,size⟩ := ir (i:=i-n) (by omega)
      rw [show i = n+(i-n) by omega,after_add,r.endAt]
      exact ⟨q,ok,by omega⟩

end Storage
end Engine
end Interval.Live
