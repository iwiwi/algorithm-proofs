module

public import Interval.Markers

@[expose] public section

/-!
A page is an AVL tree of constant runs. A blank run in a full page
means identity. Internal separators name the first point on the right.
The edge and sample fields are caches. In proofs only, [a,b) is the
range of covered integer positions in the chosen ranking.
-/
namespace Interval.Direct

inductive Rope (τ : Domain) where
  | run (tag : Tag τ)
  | node (ht : Nat) (edge sample : Tag τ) (cut : Point τ) (left right : Rope τ)
deriving Inhabited

namespace Rope

variable {τ : Domain}

def height : Rope τ → Nat
  | .run _ => 0
  | .node h .. => h

def edge : Rope τ → Tag τ
  | .run v | .node _ v .. => v

def sample : Rope τ → Tag τ
  | .run v | .node _ _ v .. => v

def pick : Tag τ → Tag τ → Tag τ
  | some e, _ => some e
  | none, t => t

def fork (k : Point τ) (l r : Rope τ) : Rope τ :=
  .node (max l.height r.height + 1) r.edge (pick l.sample r.sample) k l r

@[simp] theorem height_fork (k : Point τ) (l r : Rope τ) :
    (fork k l r).height = max l.height r.height + 1 := rfl

abbrev Picture := Nat → Entry

/-- Safe contents, cached fields, interval partition and AVL balance. -/
inductive Shows (X : Times τ) (F : Picture) : Nat → Nat → Rope τ → Prop where
  | run {a b : Nat} {t : Tag τ} (nonempty : a < b) (safe : Safe X t)
      (same : ∀ x, a ≤ x → x < b → tagVal X t = F x) : Shows X F a b (.run t)
  | fork {a b : Nat} {k : Point τ} {l r : Rope τ}
      (low : k.Low X) (L : Shows X F a (k.val X) l) (R : Shows X F (k.val X) b r)
      (bal : l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1) :
      Shows X F a b (fork k l r)

variable {X : Times τ} {F G : Picture} {a b : Nat} {t l r : Rope τ} {k : Point τ}

theorem Shows.lt (s : Shows X F a b t) : a < b := by
  induction s with
  | run lt => exact lt
  | fork _ _ _ _ l r => exact Nat.lt_trans l r

theorem Shows.congr (s : Shows X F a b t) (eq : ∀ x, a ≤ x → x < b → F x = G x) :
    Shows X G a b t := by
  induction s with
  | run ne safe same => exact .run ne safe fun x ax xb => (same x ax xb).trans (eq x ax xb)
  | fork low L R bal il ir =>
    exact .fork low (il fun x ax xm => eq _ ax (Nat.lt_trans xm R.lt))
      (ir fun x mx xb => eq _ (Nat.le_trans (Nat.le_of_lt L.lt) mx) xb) bal

theorem Shows.large (s : Shows X F a b t) : a + 2^(t.height/2) ≤ b := by
  induction s with
  | run ne => simp only [height, Nat.zero_div, Nat.pow_zero]; exact ne
  | @fork a b k l r low L R bal il ir =>
    rw [height_fork]
    let n := (max l.height r.height + 1)/2
    by_cases zero : n = 0
    · change a + 2^n ≤ b
      rw [zero]
      exact Nat.lt_trans L.lt R.lt
    have i := Nat.pow_le_pow_right (n := 2) (by decide)
      (show n-1 ≤ l.height/2 by unfold n; omega)
    have j := Nat.pow_le_pow_right (n := 2) (by decide)
      (show n-1 ≤ r.height/2 by unfold n; omega)
    have h : 2^n = 2^(n-1)*2 := by
      rw [← Nat.pow_succ, show (n-1).succ = n by omega]
    change a + 2^n ≤ b
    omega

theorem Shows.height_bound (s : Shows X F a b t) {d : Nat} (w : b < 2^d) :
    t.height < 2*d := by
  have h := s.large
  by_cases le : d ≤ t.height / 2
  · have := Nat.pow_le_pow_right (n := 2) (by decide) le
    omega
  omega

/-- The intermediate tree in a join can have balance factor two. -/
def tiltL (k : Point τ) (l r : Rope τ) : Rope τ :=
  match l with
  | .node _ _ _ x a b =>
    if b.height ≤ a.height then fork x a (fork k b r)
    else match b with
      | .node _ _ _ y c d => fork y (fork x a c) (fork k d r)
      | _ => fork k l r
  | _ => fork k l r

def tiltR (k : Point τ) (l r : Rope τ) : Rope τ :=
  match r with
  | .node _ _ _ x a b =>
    if a.height ≤ b.height then fork x (fork k l a) b
    else match a with
      | .node _ _ _ y c d => fork y (fork k l c) (fork x d b)
      | _ => fork k l r
  | _ => fork k l r

def link (k : Point τ) (l r : Rope τ) : Rope τ :=
  if r.height + 1 < l.height then tiltL k l r
  else if l.height + 1 < r.height then tiltR k l r
  else fork k l r

structure Linked (X : Times τ) (F : Picture) (a b : Nat)
    (l r t : Rope τ) : Prop where
  showPage : Shows X F a b t
  lower : max l.height r.height ≤ t.height
  upper : t.height ≤ max l.height r.height + 1
  even : l.height ≤ r.height + 1 → r.height ≤ l.height + 1 →
    t.height = max l.height r.height + 1

theorem tilt_left (key : k.Low X) (left : Shows X F a (k.val X) l)
    (right : Shows X F (k.val X) b r) (h : l.height = r.height + 2) :
    Linked X F a b l r (tiltL k l r) := by
  cases left with
  | run => simp [height] at h
  | @fork _ _ x u v low L R bal =>
    rw [height_fork] at h
    by_cases le : v.height ≤ u.height
    · rw [show tiltL k (fork x u v) r = fork x u (fork k v r) by
        simp only [tiltL, fork, if_pos le]]
      refine ⟨.fork low L (.fork key R right (by omega)) ?_, ?_, ?_, ?_⟩ <;>
        simp only [height_fork] <;> omega
    cases R with
    | run => simp [height] at le
    | @fork _ _ y c d mid C D cb =>
      simp only [height_fork] at le bal h
      rw [show tiltL k (fork x u (fork y c d)) r = fork y (fork x u c) (fork k d r) by
        simp only [tiltL, fork]; split
        · rename_i q; exact False.elim (le q)
        · rfl]
      refine ⟨.fork mid (.fork low L C (by omega)) (.fork key D right (by omega)) ?_,
        ?_, ?_, ?_⟩ <;> simp only [height_fork] <;> omega

theorem tilt_right (key : k.Low X) (left : Shows X F a (k.val X) l)
    (right : Shows X F (k.val X) b r) (h : r.height = l.height + 2) :
    Linked X F a b l r (tiltR k l r) := by
  cases right with
  | run => simp [height] at h
  | @fork _ _ x u v low L R bal =>
    rw [height_fork] at h
    by_cases le : u.height ≤ v.height
    · rw [show tiltR k l (fork x u v) = fork x (fork k l u) v by
        simp only [tiltR, fork, if_pos le]]
      refine ⟨.fork low (.fork key left L (by omega)) R ?_, ?_, ?_, ?_⟩ <;>
        simp only [height_fork] <;> omega
    cases L with
    | run => simp [height] at le
    | @fork _ _ y c d mid C D cb =>
      simp only [height_fork] at le bal h
      rw [show tiltR k l (fork x (fork y c d) v) = fork y (fork k l c) (fork x d v) by
        simp only [tiltR, fork]; split
        · rename_i q; exact False.elim (le q)
        · rfl]
      refine ⟨.fork mid (.fork key left C (by omega)) (.fork low D R (by omega)) ?_,
        ?_, ?_, ?_⟩ <;> simp only [height_fork] <;> omega

theorem linked (key : k.Low X) (left : Shows X F a (k.val X) l)
    (right : Shows X F (k.val X) b r) (hl : l.height ≤ r.height + 2)
    (hr : r.height ≤ l.height + 2) : Linked X F a b l r (link k l r) := by
  unfold link
  split
  · exact tilt_left key left right (by omega)
  split
  · exact tilt_right key left right (by omega)
  exact ⟨.fork key left right (by omega), Nat.le_succ _, Nat.le_refl _, fun _ _ => rfl⟩

end Rope
end Interval.Direct
