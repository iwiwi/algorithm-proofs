module

public import Interval.CensusView

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Census

variable {s t : Slots τ} {ts us : List (Tree τ)} {a b : List (Role τ)} {r : List (Role τ)}
  {n : Nat}

theorem reuse (l : ∀ k, Sound (a++k) → Sound (b++k))
    (eq : pool a = pool b) (views : rows us ⊆ rows ts) :
    Move ⟨ts,a⟩ ⟨us,b⟩ 0 :=
  ⟨l,[],by simp,views,by simp [eq],unchanged (eq ▸ List.Perm.refl _) (by simp)⟩

theorem fresh_slot {before after : List (Row τ)} {v : Row τ}
    (size : (pool b).length ≤ (pool a).length+n)
    (l : ∀ k, Sound (a++k) → Sound (b++k))
    (init : (pool a).Perm (before++after)) (done : (pool b).Perm (v::after)) :
    Move ⟨[],a⟩ ⟨[],b⟩ n :=
  ⟨l,[],by simp,List.Subset.refl _,by simpa using! size,
    after,before,[v],init,done,by simp⟩

theorem Sound.deactivate (ok : Sound (.cursor s::r)) : Sound r := by
  cases ok with
  | cursor _ w => exact w.own _

theorem Sound.descend (ok : Sound (.cursor s::r)) (sub : cells t ⊆ cells s) :
    Sound (.cursor t::r) := by
  cases ok with
  | cursor p w => exact .cursor (sub.trans p) w

theorem Sound.ready (ok : Sound (.shared s::.stop::r)) : Sound r := by
  cases ok with
  | shared _ w => cases w; assumption

theorem focus (sub : cells t ⊆ cells s) :
    Move ⟨[],[.cursor s]⟩ ⟨[],[.cursor t]⟩ 0 :=
  reuse (fun _ h => h.descend sub) rfl (List.Subset.refl _)

theorem release (ts : List (Tree τ)) (s : Slots τ) :
    Move ⟨ts,[.cursor s]⟩ (blank τ) 0 :=
  reuse (fun _ h => h.deactivate) rfl (List.nil_subset _)

theorem copy (t : Tree τ) (s : Slots τ) :
    Move ⟨[t],[.own s]⟩ ⟨[t],[.cursor s,.own s]⟩ 0 := by
  refine reuse (fun _ h => ?_) rfl (List.Subset.refl _)
  cases h with
  | own _ w => exact .cursor (List.Subset.refl _) w

theorem give (t : Tree τ) (s : Slots τ) :
    Move ⟨[t],[.own s]⟩ ⟨[t],[.shared s]⟩ 0 := by
  refine reuse (fun _ h => ?_) rfl (List.Subset.refl _)
  cases h with
  | own _ w => exact .shared _ w

theorem duplicate (t : Tree τ) (s : Slots τ) :
    Move ⟨[t],[.shared s,.stop]⟩ ⟨[t,t],[.shared s,.echo s]⟩ 0 := by
  refine reuse (fun _ h => .echo _ h.ready) rfl ?_
  simp [rows,List.subset_def]

theorem abandon (t : Tree τ) (s : Slots τ) :
    Move ⟨[t],[.shared s,.stop]⟩ ⟨[t,t],[.cursor s,.own s]⟩ 0 := by
  refine reuse (fun _ h => .cursor (List.Subset.refl _) h.ready) rfl ?_
  simp [rows,List.subset_def]

theorem startCall (t : Tree τ) (s : Slots τ) :
    Move ⟨[t],[.own s]⟩ ⟨[t],[.own s,.stop]⟩ 0 := by
  refine reuse (fun _ h => ?_) rfl (List.Subset.refl _)
  cases h with
  | own _ w => exact .own _ (.stop w)

theorem openCall : Move (blank τ) ⟨[],[.stop]⟩ 0 :=
  reuse (fun _ h => .stop h) rfl (List.Subset.refl _)

theorem emptySlot : Move (blank τ) ⟨[],[.own .nil]⟩ 0 :=
  reuse (fun _ h => .own _ h) rfl (List.Subset.refl _)

theorem doneQuery (t : Tree τ) (s : Slots τ) :
    Move ⟨[t],[.own s]⟩ (blank τ) 0 := by
  refine ⟨fun _ h => ?_,[],by simp,List.nil_subset _,by simp [blank,pool],
    [],pool [.own s],[],by simp,List.Perm.refl _,by simp⟩
  cases h; assumption

end Census
end Engine
end Interval.Live
