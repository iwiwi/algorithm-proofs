module

public import DynamicLIS.Patch

@[expose] public section

/-! All three online operations including rank-preserving replacement.
    Length can be zero. A slot (possibly empty) is always available. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DynamicLIS
variable {α : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α]

def applyEdit (h : Nat) (s : List (Block α)) : Edit α → Paid (List (Block α))
  | .insert i x => (change h (some x) [] i s).map id
  | .delete i => (change h none [] i s).map id
  | .substitute i x =>
    let a := change h none [] i s
    let b := change h (some x) [] i a.val
    ⟨b.val,a.work + b.work + 1⟩

structure EditSpec (h m : Nat) (s : List (Block α)) (e : Edit α)
    (r : Paid (List (Block α))) : Prop where
  linked : Linked h [] r.val
  text : word r.val = e.apply (word s)
  growth : Growth s r.val 1
  work : r.work ≤ 2 * editBudget h m s.length + 1

theorem applyEdit_spec {h n m : Nat} {s : List (Block α)} {e : Edit α}
    (hs : Linked h [] s) (hp : 0 < s.length) (hm : Small m s)
    (hn : n+1 < 2^h) (he : e.legal n (word s)) :
    EditSpec h m s e (applyEdit h s e) := by
  have hlen : ([] : List α).length + (word s).length + 1 < 2^h := by
    have := he.1
    simp
    omega
  cases e with
  | insert i x =>
    have hi : i + removed (some x) ≤ (word s).length := he.2.1
    have a := change_spec hs .nil hp hi hm hlen
    refine ⟨a.linked,?_,a.growth,?_⟩
    · simpa [Paid.map,applyEdit,fire,removed,Edit.apply] using a.text
    · have := a.work
      simp only [applyEdit,Paid.map]
      omega
  | delete i =>
    have hi : i + removed (none : Option α) ≤ (word s).length := he.2
    have a := change_spec hs .nil hp hi hm hlen
    refine ⟨a.linked,?_,a.growth.mono (Nat.zero_le _),?_⟩
    · simpa [Paid.map,applyEdit,fire,removed,Edit.apply] using a.text
    · have := a.work
      simp only [applyEdit,Paid.map]
      omega
  | substitute i x =>
    have hi : i < (word s).length := he.2
    have hi' : i + removed (none : Option α) ≤ (word s).length := hi
    have a := change_spec hs .nil hp hi' hm hlen
    have hd := fire_delete_len hi
    have k := a.growth.slots
    have h₂ : i + removed (some x) ≤ (word (change h none [] i s).val).length := by
      rw [a.text]
      simp [removed]
      omega
    have b := change_spec a.linked .nil (by rw [k]; exact hp) h₂ (a.growth.small hm)
      (by rw [a.text]; omega)
    refine ⟨b.linked,?_,a.growth.trans b.growth,?_⟩
    · exact b.text.trans (by rw [a.text,fire_substitute hi])
    · have hw : (change h (some x) [] i (change h none [] i s).val).work ≤
            editBudget h m (change h none [] i s).val.length := b.work
      rw [k] at hw
      have := a.work
      simp only [applyEdit]
      omega

end DynamicLIS
