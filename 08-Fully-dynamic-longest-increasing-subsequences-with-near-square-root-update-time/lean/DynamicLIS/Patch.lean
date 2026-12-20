module

public import DynamicLIS.Positions

@[expose] public section

/-! The edited slot is the only slot rebuilt due to an edit. The same
    smaller set certifies both directions, even if the displaced key is x. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DynamicLIS
variable {α : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α]

def meetAt (t w : List α) (o : Option α) (i : Nat) : Paid (List α) :=
  match o.or w[i]? with
  | none => .unit t
  | some x =>
    let a := feed t (w.take i)
    let b := feed (trim a.val x) (w.drop (i + removed o))
    ⟨b.val,a.work + b.work + 1⟩

theorem meetAt_work (t w : List α) (o : Option α) (i : Nat) :
    (meetAt t w o i).work ≤ w.length + 3 := by
  simp only [meetAt]
  split
  · simp [Paid.unit]
  · simp only [feed_work,List.length_take,List.length_drop]
    omega

theorem meetAt_near {t w : List α} {o : Option α} {i : Nat} (ht : Sorted t)
    (hi : i + removed o ≤ w.length) :
    Near (meetAt t w o i).val (run t w) ∧
    Near (meetAt t w o i).val (run t (fire o i w)) := by
  cases o with
  | some x =>
    have hh := one_edit ht (w.take i) (w.drop i) x
    rw [List.take_append_drop] at hh
    simpa only [meetAt,Option.or,fire,Option.toList,removed,Option.isSome,ite_true,
      Nat.add_zero,feed_val,List.append_assoc,List.singleton_append] using hh
  | none =>
    have hi' : i < w.length := hi
    have hh := one_edit ht (w.take i) (w.drop (i+1)) w[i]
    have he : w.take i ++ w[i]::w.drop (i+1) = w := by
      rw [←List.drop_eq_getElem_cons hi',List.take_append_drop]
    rw [he] at hh
    simpa only [meetAt,Option.or,List.getElem?_eq_getElem hi',fire,Option.toList,removed,
      Option.isSome,Bool.false_eq_true,ite_false,feed_val,List.append_nil] using And.symm hh

def patch (h : Nat) (t : List α) (o : Option α) (i : Nat) (b : Block α)
    (bs : List (Block α)) : Paid (List (Block α)) :=
  let c := meetAt t b.word o i
  let a := makeBlock h t (fire o i b.word)
  let r := bridge h b.out c.val a.val.out bs
  ⟨a.val :: r.val,(h+1)*(c.work+1) + a.work + r.work⟩

theorem patch_word (h : Nat) (t : List α) (o : Option α) (i : Nat) (b : Block α)
    (bs : List (Block α)) :
    word (patch h t o i b bs).val = fire o i b.word ++ word bs := by
  simp only [patch,word_cons,makeBlock_word,bridge_word]

theorem patch_growth (h : Nat) (t : List α) (o : Option α) (i : Nat) (b : Block α)
    (bs : List (Block α)) :
    Growth (b::bs) (patch h t o i b bs).val (added o) :=
  Growth.hit (bridge_words _ _ _ _ _) (fire_growth _ _ _)

def editBudget (h m n : Nat) :=
  blockRate h * (m + 2) + (h+1)*(m + 10) + (2 * (passRate h + 1) + 1) * n

theorem patch_spec {h m : Nat} {t : List α} {o : Option α} {i : Nat} {b : Block α}
    {bs : List (Block α)} (ht : Sorted t) (hb : OK h t b) (hl : Linked h b.out bs)
    (hi : i + removed o ≤ b.word.length) (hm : b.word.length ≤ m)
    (hn : t.length + (word (b::bs)).length + 1 < 2^h) :
    Linked h t (patch h t o i b bs).val ∧
    (patch h t o i b bs).work ≤ editBudget h m bs.length := by
  simp only [word_cons,List.length_append] at hn
  have hadd : added o ≤ 1 := by cases o <;> simp [added]
  have hg := fire_growth o i b.word
  have he : (fire o i b.word).length < 2^h := by omega
  have hb' := makeBlock_ok t he
  have h₀ := run_bound ht b.word
  have h₁ := run_bound ht (fire o i b.word)
  obtain ⟨ha,hc⟩ := meetAt_near ht hi
  rw [← hb.out] at ha
  have hs : Sorted b.out := by rw [hb.out]; exact run_sorted ht _
  obtain ⟨hd,hw⟩ := bridge_spec hl ha hc hs (run_sorted ht _)
    (by rw [hb.out]; omega) (by omega)
  simp only [patch,makeBlock_out]
  refine ⟨.cons hb' (by rw [makeBlock_out]; exact hd),?_⟩
  have hp := meetAt_work t b.word o i
  have hc' := Nat.mul_le_mul_left (h+1) (show (meetAt t b.word o i).work+1 ≤ m+4 by omega)
  have hu := makeBlock_work t he
  have hz := Nat.mul_le_mul_left (blockRate h) (show
    (fire o i b.word).length + 1 ≤ m + 2 by omega)
  have hxc : (h+1)*(m+4) + 3 ≤ (h+1)*(m+10) := by
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul]
    omega
  unfold editBudget
  rw [Nat.add_mul (2 * (passRate h + 1)) 1,Nat.one_mul]
  omega

/-- Scan just the slot headers before the edited rank. An insertion at
    a shared endpoint can be assigned to either slot. Here it goes left. -/
def change (h : Nat) (o : Option α) :
    List α → Nat → List (Block α) → Paid (List (Block α))
  | _,_,[] => .unit []
  | t,i,b::bs =>
    if i + removed o ≤ b.word.length then
      (patch h t o i b bs).map id
    else
      (change h o b.out (i-b.word.length) bs).map (b :: ·)

structure ChangeSpec (h m : Nat) (o : Option α) (t : List α) (i : Nat)
    (a : List (Block α)) (r : Paid (List (Block α))) : Prop where
  linked : Linked h t r.val
  text : word r.val = fire o i (word a)
  growth : Growth a r.val (added o)
  work : r.work ≤ editBudget h m a.length

theorem change_spec {h m : Nat} {o : Option α} {t : List α} {i : Nat}
    {a : List (Block α)} (ha : Linked h t a) (ht : Sorted t) (hp : 0 < a.length)
    (hi : i + removed o ≤ (word a).length) (hm : Small m a)
    (hn : t.length + (word a).length + 1 < 2^h) :
    ChangeSpec h m o t i a (change h o t i a) := by
  induction ha generalizing i with
  | nil => simp at hp
  | @cons t b bs hb hl ih =>
    rw [change]
    split
    · rename_i hle
      obtain ⟨h₁,h₂⟩ := patch_spec ht hb hl hle (hm _ (by simp)) hn
      refine ⟨h₁,?_,patch_growth _ _ _ _ _ _,?_⟩
      · simp only [Paid.map,id_eq,patch_word,word_cons,fire_here hle]
      · simp only [Paid.map,editBudget,List.length_cons,Nat.mul_succ] at *
        omega
    · rename_i hgt
      simp only [word_cons,List.length_append] at hi hn
      have hr : removed o ≤ 1 := by cases o <;> simp [removed]
      have h₁ : 0 < bs.length := by
        cases bs with
        | nil => simp at hi; omega
        | cons => simp
      have h₂ : i-b.word.length + removed o ≤ (word bs).length := by omega
      have h₃ : Sorted b.out := by rw [hb.out]; exact run_sorted ht _
      have h₄ : b.out.length + (word bs).length + 1 < 2^h := by
        have := run_bound ht b.word
        rw [hb.out]
        omega
      have hs := ih h₃ h₁ h₂ (hm.sub (List.sublist_cons_self _ _).subset) h₄
      refine ⟨.cons hb hs.linked,?_,hs.growth.skip b,?_⟩
      · simp only [Paid.map,word_cons,hs.text,fire_later hgt]
      · have hw := hs.work
        simp only [Paid.map,editBudget,List.length_cons,Nat.mul_succ] at hw ⊢
        omega

end DynamicLIS
