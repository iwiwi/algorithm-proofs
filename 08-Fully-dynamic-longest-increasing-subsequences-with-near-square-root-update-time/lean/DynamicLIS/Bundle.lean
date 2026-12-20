module

public import DynamicLIS.Increments

@[expose] public section

/-! Full executable static scan with count-tree operations. Each leaf
stores a pointer to a rank curve. The empty tree stores a zero curve.
The zero curve is shared. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DynamicLIS
namespace Jumps
variable {α β : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α]

inductive Bundle (α : Type) where
  | nil (cache : Counts)
  | tip (x : α) (cache : Counts)
  | fork (z : α) (l r : Bundle α) (cache : Counts)
  deriving Repr

namespace Bundle

def root : Bundle α → Counts
  | .nil c | .tip _ c | .fork _ _ _ c => c

def keys : Bundle α → List α
  | .nil _ => []
  | .tip x _ => [x]
  | .fork _ l r _ => keys l ++ keys r

def depth : Bundle α → Nat
  | .nil _ | .tip .. => 0
  | .fork _ l r _ => 1 + max (depth l) (depth r)

def nodes : Bundle α → Nat
  | .nil _ | .tip .. => 1
  | .fork _ l r _ => 1 + nodes l + nodes r

/-- Cached together with root. Construction sees the two child fields. -/
def low : Bundle α → Option α
  | .nil _ => none
  | .tip x _ => some x
  | .fork _ l r _ => (low l).or (low r)

theorem low_eq (s : Bundle α) : s.low = s.keys.head? := by
  induction s with
  | nil | tip => rfl
  | fork _ l r _ il ir =>
    simp only [low,keys,il,ir]
    cases l.keys <;> rfl

end Bundle

def Brief (s : Tree α β) (w k : List α) (c : Counts) : Prop :=
  ∃ t, Group w k t ∧ Encodes s c t

theorem Brief.zero {s : Tree α β} {c : Counts} (hv : Encodes s c []) (w : List α) :
    Brief s w [] c := ⟨[], Group.emptyKeys _,hv⟩

theorem Brief.init {s : Tree α β} {c : Counts} (hv : Encodes s c []) (k : List α) :
    Brief s [] k c := ⟨[], Group.emptyWord _,hv⟩

theorem Brief.outside {s : Tree α β} {c : Counts} {w k : List α} {x : α}
    (hv : Brief s w k c) (hx : x ∉ k) : Brief s (x::w) k c := by
  obtain ⟨_,h₁,h₂⟩ := hv
  exact ⟨_,h₁.outside hx,h₂⟩

theorem Brief.join {s : Tree α β} {w l r : List α} {a b : Counts}
    (ha : Brief s w l a) (hb : Brief s w r b) (hs : Sep l r) :
    Brief s w (l++r) (combine a b 0).val ∧ (combine a b 0).work ≤ s.depth + 1 := by
  obtain ⟨u,gl,cu⟩ := ha
  obtain ⟨v,gr,cv⟩ := hb
  have hl : w.length < 2^w.length := Nat.lt_two_pow_self
  obtain ⟨hc,hw⟩ := cu.merge_of cv gl gr hs hl
  exact ⟨⟨_,gl.join gr hs hl,hc⟩,hw⟩

theorem Brief.profile {s : Tree α β} {w K : List α} {a : Counts} {p : Cut α}
    (ha : Brief s w (above p K) a) (hk : w ⊆ K) : Encodes s a (DynamicLIS.profile w p) := by
  obtain ⟨u,g,h⟩ := ha
  rwa [g.asProfile hk] at h

inductive Sound (s : Tree α β) (w : List α) : Bundle α → Prop where
  | nil {c} (h : Encodes s c []) : Sound s w (.nil c)
  | tip {x c} (h : Brief s w [x] c) : Sound s w (.tip x c)
  | fork {z l r c} (p : Pivot z l.keys r.keys) (hl : Sound s w l) (hr : Sound s w r)
      (h : Brief s w (l.keys ++ r.keys) c) : Sound s w (.fork z l r c)

theorem Sound.brief {s : Tree α β} {w : List α} {v : Bundle α} (hs : Sound s w v) :
    Brief s w v.keys v.root := by
  cases hs with
  | nil h => exact Brief.zero h _
  | tip h => exact h
  | fork _ _ _ h => exact h

theorem Sound.outside {s : Tree α β} {w : List α} {v : Bundle α} {x : α}
    (hs : Sound s w v) (hx : x ∉ v.keys) : Sound s (x::w) v := by
  induction hs with
  | nil h => exact .nil h
  | tip h => exact .tip (h.outside hx)
  | fork p _ _ h il ir =>
    refine .fork p (il ?_) (ir ?_) (h.outside hx)
    · exact fun hh => hx (List.mem_append_left _ hh)
    · exact fun hh => hx (List.mem_append_right _ hh)

def blankBundle (c : Counts) : Tree α β → Bundle α
  | .nil => .nil c
  | .tip x _ => .tip x c
  | .fork z l r _ => .fork z (blankBundle c l) (blankBundle c r) c

theorem blank_keys (c : Counts) (u : Tree α β) : (blankBundle c u).keys = u.keys := by
  induction u with
  | nil | tip => rfl
  | fork _ _ _ _ il ir => simp only [blankBundle,Bundle.keys,Tree.keys,il,ir]

theorem blank_depth (c : Counts) (u : Tree α β) : (blankBundle c u).depth = u.depth := by
  induction u with
  | nil | tip => rfl
  | fork _ _ _ _ il ir => simp only [blankBundle,Bundle.depth,Tree.depth,il,ir]

theorem blank_sound {s : Tree α β} {u : STree α} {c : Counts} {w : List α}
    (hs : Encodes s c []) (hu : Static w u) : Sound s [] (blankBundle c u) := by
  induction hu with
  | nil => exact .nil hs
  | tip => exact .tip (Brief.init hs _)
  | fork p _ _ _ il ir =>
    refine .fork ?_ il ir (Brief.init hs _)
    rwa [blank_keys,blank_keys]

end Jumps
end DynamicLIS
