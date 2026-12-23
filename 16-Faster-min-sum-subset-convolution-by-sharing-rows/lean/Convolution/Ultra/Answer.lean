module

public import Convolution.Ultra.Test

@[expose] public section
set_option autoImplicit false

/-! After a successful check one long addition per row suffices.
Flag updates use only predicted differences. -/

namespace MSSC.Ultra

open Heavy

def offsets (q : Digit) (l : List Item) :=
  Wide.least (l.map (guess q (l.headD blank)))

def tagged (c m : Int) (a : Item) :=
  if c = m then [a.mark 0] else if c = m+1 then [a.mark 1] else []

def advance (q : Digit) (l : List Item) :=
  l.flatMap fun a => tagged (guess q (l.headD blank) a) (offsets q l) a

variable {q : Digit} {r : Rows} {s : Mask} {l : List Item}

theorem attained (q : Digit) (h : 0 < l.length) :
    (∃ a ∈ l, guess q (l.headD blank) a = offsets q l) ∧
    ∀ a ∈ l, offsets q l ≤ guess q (l.headD blank) a := by
  have hv : 0 < (l.map (guess q (l.headD blank))).length := by simpa
  obtain ⟨hm,hb⟩ := Wide.least_spec hv
  exact ⟨List.mem_map.mp hm,fun a ha => hb _ (List.mem_map.mpr ⟨a,ha,rfl⟩)⟩

theorem answer (h : Full q.n r) (ht : exactRows q r) (hs : s ∈ cube q.n) :
    q.val ((r s).headD blank) + offsets q (r s) = q.best r s := by
  obtain ⟨⟨a,ha,e⟩,hu⟩ := Digit.least h hs
  obtain ⟨⟨b,hb,f⟩,hv⟩ := attained q (h _ hs).1
  have := ht s hs a ha
  have := ht s hs b hb
  have := hu b hb
  have := hv a ha
  omega

theorem updated (h : Full q.n r) (ht : exactRows q r) (hs : s ∈ cube q.n) :
    advance q (r s) = q.next r s := by
  rw [Digit.next_on hs,advance]
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro a ha
  have := ht s hs a ha
  have := answer h ht hs
  unfold Digit.keep tagged
  repeat' split
  all_goals first | rfl | omega

end MSSC.Ultra
