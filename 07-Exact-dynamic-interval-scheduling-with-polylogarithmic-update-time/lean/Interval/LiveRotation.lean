module

public import Interval.LiveAddress

@[expose] public section

namespace Interval.Live
open Direct
open Direct.Rope
variable {τ : Domain}

namespace RAM

variable {h : Heap τ} {l r u v : Rope τ}

def twist (x y z : Point τ) (a : R h l) (b : R h r) (c : R h u) (d : R h v) :
    Run h 3 (fun g => R g (fork y (fork x l r) (fork z u v))) := by
  let ⟨_,i,left⟩ := putR x a b
  let ⟨_,j,right⟩ := putR z (c.up i) (d.up i)
  exact (putR y (left.up j) right).pre (i.add j) (by decide)

def rotateL (k : Point τ) (a : R h l) (b : R h r) :
    Run h 3 (fun g => R g (tiltL k l r)) := by
  cases l with
  | run => exact (putR k a b).budget (by decide)
  | node _ _ _ x p q =>
    let ⟨i,j⟩ := branches a
    simp only [tiltL]
    split
    · let ⟨_,e,w⟩ := putR k j b
      exact (putR x (i.up e) w).pre e (by decide)
    · cases q with
      | run => exact (putR k a b).budget (by decide)
      | node _ _ _ y _ _ =>
        let ⟨c,d⟩ := branches j
        exact twist x y k i c d b

def rotateR (k : Point τ) (a : R h l) (b : R h r) :
    Run h 3 (fun g => R g (tiltR k l r)) := by
  cases r with
  | run => exact (putR k a b).budget (by decide)
  | node _ _ _ x p q =>
    let ⟨i,j⟩ := branches b
    simp only [tiltR]
    split
    · let ⟨_,e,w⟩ := putR k a i
      exact (putR x w (j.up e)).pre e (by decide)
    · cases p with
      | run => exact (putR k a b).budget (by decide)
      | node _ _ _ y _ _ =>
        let ⟨c,d⟩ := branches i
        exact twist k y x a c d j

def relink (k : Point τ) (a : R h l) (b : R h r) :
    Run h 3 (fun g => R g (link k l r)) := by
  unfold link
  split
  · exact rotateL k a b
  · split
    · exact rotateR k a b
    · exact (putR k a b).budget (by decide)

abbrev M (h : Heap τ) (z : Made τ) := Run h (3*z.steps) (fun g => R g z.tree)

def melding (k : Point τ) (n : Nat) (a : R h l) (b : R h r) :
    M h (meld k n l r) := by
  induction n generalizing h l r with
  | zero => exact (putR k a b).budget (by exact (show 1 ≤ 3 by decide))
  | succ n ih =>
    rw [meld.eq_def]
    dsimp only
    split
    · cases l with
      | run => exact (putR k a b).budget (by exact (show 1 ≤ 3 by decide))
      | node _ _ _ x _ _ =>
        let ⟨u,v⟩ := branches a
        let ⟨_,i,c⟩ := ih v b
        exact (relink x (u.up i) c).pre i (by dsimp only; omega)
    · split
      · cases r with
        | run => exact (putR k a b).budget (by exact (show 1 ≤ 3 by decide))
        | node _ _ _ x _ _ =>
          let ⟨u,v⟩ := branches b
          let ⟨_,i,c⟩ := ih a u
          exact (relink x c (v.up i)).pre i (by dsimp only; omega)
      · exact (putR k a b).budget (by exact (show 1 ≤ 3 by decide))

def joining (k : Point τ) (a : R h l) (b : R h r) :
    M h (join k l r) := melding k _ a b

end RAM
end Interval.Live
