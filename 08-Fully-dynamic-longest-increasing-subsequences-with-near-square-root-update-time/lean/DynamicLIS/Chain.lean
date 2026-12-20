module

public import DynamicLIS.Block

@[expose] public section

/-! Position blocks and the invariant between them. The word function
    is for the specification only. The data structure reads cached outputs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DynamicLIS
variable {α : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α]

def word : List (Block α) → List α
  | [] => []
  | b::bs => b.word ++ word bs

@[simp] theorem word_nil : word ([] : List (Block α)) = [] := rfl
@[simp] theorem word_cons (b : Block α) (bs : List (Block α)) :
    word (b::bs) = b.word ++ word bs := rfl

@[simp] theorem word_append (a b : List (Block α)) :
    word (a ++ b) = word a ++ word b := by
  induction a with
  | nil => simp
  | cons x a ih => simp [ih]

theorem word_map (a : List (Block α)) : (a.map Block.word).flatten = word a := by
  induction a <;> simp_all

theorem word_eq {a b : List (Block α)} (h : a.map Block.word = b.map Block.word) :
    word a = word b := by rw [←word_map,←word_map b,h]

inductive Linked (h : Nat) : List α → List (Block α) → Prop where
  | nil {t} : Linked h t []
  | cons {t b bs} (hb : OK h t b) (ht : Linked h b.out bs) : Linked h t (b::bs)

theorem Linked.head {h : Nat} {t : List α} {b : Block α} {bs : List (Block α)}
    (hc : Linked h t (b::bs)) : OK h t b := by cases hc; assumption

theorem Linked.tail {h : Nat} {t : List α} {b : Block α} {bs : List (Block α)}
    (hc : Linked h t (b::bs)) : Linked h b.out bs := by cases hc; assumption

theorem Linked.append {h : Nat} {t : List α} {a b : List (Block α)}
    (ha : Linked h t a) (hb : Linked h (run t (word a)) b) : Linked h t (a ++ b) := by
  induction ha with
  | nil => exact hb
  | cons hc _ ih =>
    rw [word_cons, run_append,←hc.out] at hb
    exact .cons hc (ih hb)

theorem Linked.split {h : Nat} {t : List α} {a b : List (Block α)}
    (ha : Linked h t (a ++ b)) : Linked h t a ∧ Linked h (run t (word a)) b := by
  induction a generalizing t with
  | nil => exact ⟨.nil,ha⟩
  | cons c a ih =>
    rw [List.cons_append] at ha
    obtain ⟨h₁,h₂⟩ := ih ha.tail
    refine ⟨.cons ha.head h₁,?_⟩
    rw [word_cons,run_append,←ha.head.out]
    exact h₂

def ending : List α → List (Block α) → Paid (List α)
  | t, [] => .unit t
  | _, b::bs => (ending b.out bs).map id

@[simp] theorem ending_work (t : List α) (a : List (Block α)) :
    (ending t a).work = a.length + 1 := by
  induction a generalizing t <;> simp [ending,Paid.unit,Paid.map, *]

theorem Linked.ending {h : Nat} {t : List α} {a : List (Block α)} (ha : Linked h t a) :
    (DynamicLIS.ending t a).val = run t (word a) := by
  induction ha with
  | nil => rfl
  | cons hb _ ih =>
    rw [word_cons,run_append,←hb.out]
    exact ih

/-- Propagate an input difference through all remaining, unedited blocks. -/
def forward (h : Nat) : List α → List α → List (Block α) → Paid (List (Block α))
  | _,_,[] => .unit []
  | t,u,b::bs =>
    let a := pass h t u b
    let r := forward h b.out a.val.out bs
    ⟨a.val :: r.val, a.work + r.work + 1⟩

@[simp] theorem forward_words (h : Nat) (t u : List α) (a : List (Block α)) :
    (forward h t u a).val.map Block.word = a.map Block.word := by
  induction a generalizing t u with
  | nil => rfl
  | cons x a ih => simp only [forward,List.map_cons,pass_word,ih]

@[simp] theorem forward_count (h : Nat) (t u : List α) (a : List (Block α)) :
    (forward h t u a).val.length = a.length := by
  simpa only [List.length_map] using congrArg List.length (forward_words h t u a)

@[simp] theorem forward_word (h : Nat) (t u : List α) (a : List (Block α)) :
    word (forward h t u a).val = word a := word_eq (forward_words _ _ _ _)

theorem forward_spec {h : Nat} {t u : List α} {a : List (Block α)}
    (ha : Linked h t a) (hc : Close t u) (ht : Sorted t) (hu : Sorted u)
    (hn : t.length + (word a).length < 2^h)
    (hm : u.length + (word a).length < 2^h) :
    Linked h u (forward h t u a).val ∧
    (forward h t u a).work ≤ (passRate h + 1) * a.length + 1 := by
  induction ha generalizing u with
  | nil => exact ⟨.nil,by simp [forward,Paid.unit]⟩
  | @cons t b bs hb hh ih =>
    simp only [word_cons,List.length_append] at hn hm
    have h₁ := run_bound ht b.word
    have h₂ := run_bound hu b.word
    have fo : Fits h b.out := by
      rw [hb.out]
      exact ⟨run_sorted ht _,by omega⟩
    obtain ⟨hn',wa⟩ := pass_spec hb ⟨ht,by omega⟩ ⟨hu,by omega⟩ fo hc
    have h₃ : Close b.out (pass h t u b).val.out := by
      rw [hb.out,hn'.out,pass_word]
      exact hc.run ht hu _
    obtain ⟨hl,wr⟩ := ih h₃ fo.sorted
      (by rw [hn'.out,pass_word]; exact run_sorted hu _)
      (by rw [hb.out]; omega) (by rw [hn'.out,pass_word]; omega)
    rw [forward,List.length_cons,Nat.mul_succ]
    exact ⟨.cons hn' hl,by dsimp only; omega⟩

/-- Both full histories have a common smaller input c at this boundary. -/
def bridge (h : Nat) (t c u : List α) (a : List (Block α)) :=
  let l := forward h t c a
  let r := forward h c u l.val
  (⟨r.val,l.work + r.work + 1⟩ : Paid (List (Block α)))

@[simp] theorem bridge_words (h : Nat) (t c u : List α) (a : List (Block α)) :
    (bridge h t c u a).val.map Block.word = a.map Block.word := by
  simp only [bridge,forward_words]

@[simp] theorem bridge_word (h : Nat) (t c u : List α) (a : List (Block α)) :
    word (bridge h t c u a).val = word a := word_eq (bridge_words _ _ _ _ _)

theorem bridge_spec {h : Nat} {t c u : List α} {a : List (Block α)}
    (ha : Linked h t a) (hc : Near c t) (hu : Near c u) (hst : Sorted t) (hsu : Sorted u)
    (hn : t.length + (word a).length < 2^h)
    (hm : u.length + (word a).length < 2^h) :
    Linked h u (bridge h t c u a).val ∧
    (bridge h t c u a).work ≤ 2 * (passRate h + 1) * a.length + 3 := by
  have hs := hst.sublist hc.sub
  have hh : c.length + (word a).length < 2^h := by have := hc.sub.length_le; omega
  obtain ⟨h₁,hw⟩ := forward_spec ha (.inr hc) hst hs hn hh
  obtain ⟨h₂,hv⟩ := forward_spec h₁ (.inl hu) hs hsu (by rw [forward_word]; exact hh)
    (by rw [forward_word]; exact hm)
  refine ⟨h₂,?_⟩
  rw [forward_count] at hv
  simp only [bridge,Nat.mul_assoc]
  omega

end DynamicLIS
