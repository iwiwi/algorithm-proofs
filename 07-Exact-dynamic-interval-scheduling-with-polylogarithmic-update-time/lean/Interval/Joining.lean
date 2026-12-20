module

public import Interval.Rope

@[expose] public section

/-!
Joining descends one spine of the taller tree. Each step performs at
most one local balance operation. The counter is paired with the result.
-/
namespace Interval.Direct.Rope

variable {τ : Domain}

structure Made (τ : Domain) where
  tree : Rope τ
  steps : Nat

def meld (k : Point τ) : Nat → Rope τ → Rope τ → Made τ
  | 0, l, r => ⟨fork k l r,1⟩
  | n+1, l, r =>
      if r.height + 1 < l.height then
        match l with
        | .node _ _ _ x u v =>
          let z := meld k n v r
          ⟨link x u z.tree,1 + z.steps⟩
        | _ => ⟨fork k l r,1⟩
      else if l.height + 1 < r.height then
        match r with
        | .node _ _ _ x u v =>
          let z := meld k n l u
          ⟨link x z.tree v,1 + z.steps⟩
        | _ => ⟨fork k l r,1⟩
      else ⟨fork k l r,1⟩

def join (k : Point τ) (l r : Rope τ) : Made τ :=
  meld k (l.height+r.height+1) l r

structure Joined (X : Times τ) (F : Picture) (a b : Nat) (l r : Rope τ)
    (z : Made τ) : Prop where
  ok : Shows X F a b z.tree
  lower : max l.height r.height ≤ z.tree.height
  upper : z.tree.height ≤ max l.height r.height + 1
  cost : z.steps ≤ 1 + (l.height-r.height) + (r.height-l.height)

variable {X : Times τ} {F : Picture} {a b : Nat} {l r : Rope τ} {k : Point τ}

theorem height_up {u v : Rope τ} (h : Linked X F a b l r u)
    (bal : l.height ≤ v.height+1 ∧ v.height ≤ l.height+1)
    (bounds : v.height ≤ r.height ∧ r.height ≤ v.height+1) :
    max l.height v.height+1 ≤ u.height ∧ u.height ≤ max l.height v.height+2 := by
  have := h.lower
  have := h.upper
  by_cases even : r.height ≤ l.height+1
  · have := h.even (by omega) even; omega
  omega

theorem height_down {u v : Rope τ} (h : Linked X F a b l r u)
    (bal : v.height ≤ r.height+1 ∧ r.height ≤ v.height+1)
    (bounds : v.height ≤ l.height ∧ l.height ≤ v.height+1) :
    max v.height r.height+1 ≤ u.height ∧ u.height ≤ max v.height r.height+2 := by
  have := h.lower
  have := h.upper
  by_cases even : l.height ≤ r.height+1
  · have := h.even even (by omega); omega
  omega

theorem height_node (h : Nat) (e s : Tag τ) (x : Point τ) (u v : Rope τ) :
    (node h e s x u v).height = h := rfl

theorem meld_ok (key : k.Low X) (left : Shows X F a (k.val X) l)
    (right : Shows X F (k.val X) b r) {n : Nat} (room : l.height+r.height < n) :
    Joined X F a b l r (meld k n l r) := by
  induction n generalizing a b l r with
  | zero => omega
  | succ n ih =>
    rw [meld.eq_def]
    dsimp only
    split
    next big =>
      cases left with
      | run => simp [height] at big
      | @fork _ _ x u v low L R bal =>
        rw [height_fork] at big room
        have down := ih R right (by omega)
        have := down.lower
        have := down.upper
        have := down.cost
        have up := linked low L down.ok (by omega) (by omega)
        have range := height_up up bal (by omega)
        refine ⟨up.showPage, ?_, ?_, ?_⟩ <;> simp only [fork, height_node] <;> omega
    split
    next big =>
      cases right with
      | run => simp [height] at big
      | @fork _ _ x u v low L R bal =>
        rw [height_fork] at big room
        have down := ih left L (by omega)
        have := down.lower
        have := down.upper
        have := down.cost
        have up := linked low down.ok R (by omega) (by omega)
        have range := height_down up bal (by omega)
        refine ⟨up.showPage, ?_, ?_, ?_⟩ <;> simp only [fork, height_node] <;> omega
    exact ⟨.fork key left right (by omega), Nat.le_succ _, Nat.le_refl _,
      Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)⟩

theorem join_ok (key : k.Low X) (left : Shows X F a (k.val X) l)
    (right : Shows X F (k.val X) b r) : Joined X F a b l r (join k l r) :=
  meld_ok key left right (Nat.lt_succ_self _)

end Interval.Direct.Rope
