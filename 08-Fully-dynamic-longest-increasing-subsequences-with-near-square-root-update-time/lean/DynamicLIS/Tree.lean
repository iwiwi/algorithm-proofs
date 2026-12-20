module

public import DynamicLIS.Groups

@[expose] public section

/-! Shape shared by the two trees. A tip stores a profile. Internal nodes
    store either a profile (preprocessing) or one switch key (repair).
    keys, depth and nodes are analysis functions, not traversals in a query. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace DynamicLIS
variable {α : Type} [LT α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [DecidableLT α] [DecidableLE α]

variable {β : Type}

inductive Tree (α β : Type) where
  | nil
  | tip (key : α) (t : List α)
  | fork (pivot : α) (l r : Tree α β) (cache : β)
  deriving Repr

namespace Tree

def keys : Tree α β → List α
  | nil => []
  | tip x _ => [x]
  | fork _ l r _ => keys l ++ keys r

def depth : Tree α β → Nat
  | nil | tip .. => 0
  | fork _ l r _ => 1 + max (depth l) (depth r)

def nodes : Tree α β → Nat
  | nil | tip .. => 1
  | fork _ l r _ => 1 + nodes l + nodes r

end Tree

abbrev STree (α : Type) := Tree α (List α)
abbrev DTree (α : Type) := Tree α (Option α)

def Pivot (x : α) (l r : List α) := (∀ a ∈ l, a < x) ∧ (∀ b ∈ r, x ≤ b)

theorem Pivot.sep {x : α} {l r : List α} (h : Pivot x l r) : Sep l r :=
  fun a ha b hb => Std.lt_of_lt_of_le (h.1 a ha) (h.2 b hb)

theorem Pivot.left {x a : α} {l r : List α} (h : Pivot x l r) (ha : a < x) : a ∉ r :=
  fun hr => Std.not_lt.mpr (h.2 a hr) ha

theorem Pivot.right {x a : α} {l r : List α} (h : Pivot x l r) (ha : ¬a < x) : a ∉ l :=
  fun hl => ha (h.1 a hl)

theorem Pivot.above_left {x : α} {l r : List α} (h : Pivot x l r) {p : Cut α}
    (hp : p.test x = true) : above p (l ++ r) = above p r := by
  have hc : above p l = [] := List.filter_eq_nil_iff.mpr fun a ha => by
    simp [p.down (h.1 a ha) hp]
  rw [above_append,hc,List.nil_append]

theorem Pivot.above_right {x : α} {l r : List α} (h : Pivot x l r) {p : Cut α}
    (hp : ¬p.test x = true) : above p (l ++ r) = above p l ++ r := by
  have hc : above p r = r := List.filter_eq_self.mpr fun b hb => by
    have hn : ¬p.test b = true := fun h' => hp (p.down_le (h.2 b hb) h')
    simp [hn]
  rw [above_append,hc]

/-- Cached maximum over a group of first letters, or the empty group. -/
def agg : STree α → List α
  | .nil => []
  | .tip _ t => t
  | .fork _ _ _ t => t

inductive Static (w : List α) : STree α → Prop where
  | nil : Static w .nil
  | tip {x t} (g : Group w [x] t) : Static w (.tip x t)
  | fork {x l r t} (p : Pivot x l.keys r.keys) (hl : Static w l) (hr : Static w r)
      (g : Group w (l.keys ++ r.keys) t) : Static w (.fork x l r t)

theorem Static.group {w : List α} {s : STree α} (hs : Static w s) :
    Group w s.keys (agg s) := by
  cases hs with
  | nil => exact Group.emptyKeys _
  | tip g => exact g
  | fork _ _ _ g => exact g

theorem Static.sorted {w : List α} {s : STree α} (hs : Static w s) :
    Sorted s.keys := by
  induction hs with
  | nil => exact .nil
  | tip => simp [Tree.keys,Sorted]
  | fork p _ _ _ hl hr => exact List.pairwise_append.mpr ⟨hl,hr,p.sep⟩

theorem Static.outside {w : List α} {s : STree α} {x : α}
    (hs : Static w s) (hx : x ∉ s.keys) : Static (x::w) s := by
  induction hs with
  | nil => exact .nil
  | tip g => exact .tip (g.outside hx)
  | fork p _ _ g hl hr =>
    refine .fork p (hl ?_) (hr ?_) (g.outside hx)
    · exact fun h => hx (List.mem_append_left _ h)
    · exact fun h => hx (List.mem_append_right _ h)

/-- Build empty profiles at all leaves of a balanced tree on k. -/
def blank : Nat → List α → Paid (STree α)
  | 0,k =>
    match k.head? with
    | none => .unit .nil
    | some x => .unit (.tip x [])
  | h+1,k =>
    if k.length < 2 then
      match k.head? with
      | none => .unit .nil
      | some x => .unit (.tip x [])
    else
      let mid := k.length / 2
      match k[mid]? with
      | none => .unit .nil
      | some x =>
        let l := blank h (k.take mid)
        let r := blank h (k.drop mid)
        ⟨.fork x l.val r.val [], l.work + r.work + 1⟩

theorem pivot_split {k : List α} (hs : Sorted k) {i : Nat} {x : α} (hx : k[i]? = some x) :
    Pivot x (k.take i) (k.drop i) := by
  obtain ⟨hi,hx'⟩ := List.getElem?_eq_some_iff.mp hx
  have he : k.drop i = x::k.drop (i+1) := by rw [List.drop_eq_getElem_cons hi,hx']
  have h := sep_append (l := k.take i) (r := k.drop i) (by simpa using hs)
  refine ⟨fun a ha => h a ha x (by simp [he]), ?_⟩
  have hd : Sorted (k.drop i) := hs.drop
  rw [he] at hd ⊢
  intro b hb
  rcases List.mem_cons.mp hb with rfl|hb
  · exact Std.le_refl _
  · exact Std.le_of_lt ((List.pairwise_cons.mp hd).1 b hb)

structure BlankOK (h : Nat) (k : List α) (p : Paid (STree α)) : Prop where
  keys : p.val.keys = k
  static : Static [] p.val
  depth : p.val.depth ≤ h
  count : p.val.nodes = p.work
  bound : p.work ≤ 2 * k.length + 1
  tight : 0 < k.length → p.work + 1 ≤ 2 * k.length

theorem blank_ok {h : Nat} {k : List α} (hs : Sorted k) (hl : k.length ≤ 2^h) :
    BlankOK h k (blank h k) := by
  induction h generalizing k with
  | zero =>
    cases k with
    | nil => exact ⟨rfl,.nil,Nat.le_refl _,rfl,Nat.le_refl _,fun hn => False.elim (Nat.lt_irrefl _ hn)⟩
    | cons x k =>
      have : k = [] := by simpa using hl
      subst k
      exact ⟨rfl,.tip (Group.emptyWord _),Nat.zero_le _,rfl,show 1 ≤ 3 from by decide,fun _ => Nat.le_refl _⟩
  | succ h ih =>
    rw [blank]
    split
    · rename_i hn
      cases k with
      | nil => exact ⟨rfl,.nil,Nat.zero_le _,rfl,Nat.le_refl _,
          fun hp => False.elim (Nat.lt_irrefl _ hp)⟩
      | cons x k =>
        have : k = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hn; omega)
        subst k
        exact ⟨rfl,.tip (Group.emptyWord _),Nat.zero_le _,rfl,show 1 ≤ 3 from by decide,fun _ => Nat.le_refl _⟩
    · rename_i hn
      dsimp only
      split
      · rename_i he
        have := List.getElem?_eq_none_iff.mp he
        omega
      · rename_i x hx
        rw [Nat.pow_succ] at hl
        let i := k.length / 2
        have ll : (k.take i).length = i := by simp only [List.length_take,i]; omega
        have lr : (k.drop i).length = k.length - i := List.length_drop
        have h₁ := ih (k := k.take i) hs.take (by rw [ll]; unfold i; omega)
        have h₂ := ih (k := k.drop i) hs.drop (by rw [lr]; unfold i; omega)
        have b₁ := h₁.tight (by rw [ll]; unfold i; omega)
        have b₂ := h₂.tight (by rw [lr]; unfold i; omega)
        have d₁ := h₁.depth
        have d₂ := h₂.depth
        unfold i at *
        constructor
        · simp only [Tree.keys, h₁.keys, h₂.keys, List.take_append_drop]
        · refine .fork ?_ h₁.static h₂.static (Group.emptyWord _)
          rw [h₁.keys,h₂.keys]
          exact pivot_split hs hx
        · simp only [Tree.depth]
          omega
        · simp only [Tree.nodes,h₁.count,h₂.count]
          omega
        · dsimp only
          omega
        · dsimp only
          omega

end DynamicLIS
