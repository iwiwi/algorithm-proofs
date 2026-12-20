module

public import Interval.LiveChain

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Tree Token)
variable {τ : Domain}

/-- Removing a job preserves all batch ranks and never increases any live
batch size. -/
inductive Shrunk : Frames τ → Frames τ → Prop where
  | nil : Shrunk [] []
  | cons {b a : Frame τ} {s t : Frames τ} :
    a.rank = b.rank → a.items.length ≤ b.items.length →
    Shrunk s t → Shrunk (b :: s) (a :: t)

theorem Shrunk.refl (s : Frames τ) : Shrunk s s := by
  induction s with
  | nil => exact .nil
  | cons _ _ ih => exact .cons rfl (Nat.le_refl _) ih

theorem Shrunk.length {s t : Frames τ} (h : Shrunk s t) : t.length = s.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

def Layout (d r : Nat) : Frames τ → Prop
  | [] => True
  | b :: bs => r ≤ b.rank ∧ b.rank ≤ d+1 ∧ b.items.length ≤ 2^b.rank ∧
      Layout d (b.rank + 1) bs

def weight : Frames τ → Nat
  | [] => 0
  | b :: bs => 2^b.rank + weight bs


def fund (d : Nat) : Frames τ → Nat
  | [] => 0
  | b :: bs => Direct.reserve d b.rank * 2^b.rank + fund d bs

variable {d r c : Nat} {p : Pool τ.T} {s t : Frames τ}

theorem Layout.length (l : Layout d r s) : s.length ≤ d+2-r := by
  induction s generalizing r with
  | nil => exact Nat.zero_le _
  | cons b bs ih =>
    obtain ⟨_, _, _, tail⟩ := l
    have := ih tail
    rw [List.length_cons]
    omega

theorem Shrunk.save (le : Shrunk s t) (l : Layout d r s) :
    Layout d r t ∧ weight t = weight s ∧ fund d t = fund d s := by
  induction le generalizing r with
  | nil => exact ⟨True.intro, rfl, rfl⟩
  | @cons b a s t eq len down ih =>
    obtain ⟨minRank, cap, bound, tail⟩ := l
    obtain ⟨l', we, cost⟩ := ih tail
    simp only [Layout, weight, fund, eq, we,cost]
    exact ⟨⟨minRank, cap, Nat.le_trans len bound, l'⟩, True.intro,True.intro⟩

def lag (a : Nat) : Frames τ → Nat
  | [] => 0
  | b :: bs => a + lag (a + 2^b.rank) bs

variable {a : Nat} {X : Times τ} {u : Tree τ}

theorem Layout.lag_sum (l : Layout d r s) (rr : r ≤ d+1) (young : a ≤ 2^r) :
    weight s + 2^r ≤ 2^(d+1) ∨
      (lag a s + 2*2^(d+1) ≤ a + 2*weight s ∧
       s.length + 2^(d+1) ≤ weight s + 1) := by
  induction s generalizing r a with
  | nil =>
    left
    simp only [weight, Nat.zero_add]
    exact Nat.pow_le_pow_right (by decide) rr
  | cons b bs ih =>
    obtain ⟨lo, hi, _, down⟩ := l
    have pos : 0 < 2^b.rank := Nat.pow_pos (by decide)
    have widths := Nat.pow_le_pow_right (n := 2) (by decide) lo
    by_cases high : b.rank = d+1
    · have last : bs = [] := by
        cases bs with
        | nil => rfl
        | cons x xs =>
          obtain ⟨gt, bound, _⟩ := down
          omega
      subst bs
      right
      simp [weight, lag, high, Nat.add_comm]
    have next : a + 2^b.rank ≤ 2^(b.rank+1) := by rw [Nat.pow_succ]; omega
    have h := ih down (by omega) next
    rw [Nat.pow_succ 2 b.rank] at h
    simp only [weight, lag, List.length_cons]
    omega

theorem Layout.age (l : Layout d 0 s) (wt : weight s = 2^(d+1)+a) :
    lag 0 s ≤ 2*a ∧ s.length ≤ a+1 := by
  have h := l.lag_sum (Nat.zero_le _) (Nat.zero_le _)
  simp only [Nat.pow_zero] at h
  omega


theorem frame_phi {t : Tree τ} {A : List Nat} {f : Fresh} {b : Frame τ}
    (layer : Layer X none t p f b.patch A c) (zone : Region X none t p)
    (short : t.height ≤ Direct.height d) (space : A.length ≤ (localJobs X f p).length+2*a)
    (age : a ≤ 2^b.rank) (fit : b.items.length ≤ 2^b.rank) :
    c ≤ Direct.factor d * 2^b.rank := by
  rw [Frame.items,layer.here.payload.items (ord_jobs zone.order X f)] at fit
  have h : 4*(t.height+1)*3 ≤ Direct.factor d := by unfold Direct.factor Direct.height at *; omega
  have bound := Nat.mul_le_mul_left (4*(t.height+1))
    (show A.length ≤ 3*2^b.rank by omega)
  rw [← Nat.mul_assoc] at bound
  exact Nat.le_trans (layer.proportional zone)
    (Nat.le_trans bound (Nat.mul_le_mul_right _ h))

theorem Chain.cap {j : Nat} (ch : Chain X u a s p c) (short : u.height ≤ Direct.height d)
    (bal : u.balanced) (l : Layout d r s) (rank : a ≤ 2^r) (age : a ≤ j)
    (total : a + weight s = 2^(d+1)+j) :
    c ≤ 2048*(u.size+1)+Direct.factor d*(j-a) := by
  induction s generalizing r a p c with
  | nil => rw [ch.2.2]; exact Nat.zero_le _
  | cons b bs ih =>
    obtain ⟨zone,f,A,cl,cb,base,layer,space,eq⟩ := ch
    obtain ⟨lr,hr,live,rest⟩ := l
    have width := Nat.le_trans rank (Nat.pow_le_pow_right (n:=2) (by decide) lr)
    rw [weight] at total
    by_cases last : bs = []
    · subst bs
      have := base.2.2
      have := layer.linear zone bal
      omega
    have below : b.rank+1 ≤ d+1 := by
      cases bs with
      | nil => contradiction
      | cons h tail => exact Nat.le_trans rest.1 rest.2.1
    have prevage : a + 2^b.rank ≤ 2^(b.rank+1) := by rw [Nat.pow_succ]; omega
    have nextAge : a + 2^b.rank ≤ j := by
      rcases rest.lag_sum below prevage with smaller | big
      · rw [Nat.pow_succ 2 b.rank] at smaller
        have := Nat.pow_pos (a := 2) (by decide) (n := b.rank)
        omega
      · have : 0 < bs.length := List.length_pos_iff.mpr last
        omega
    have pay := ih base rest prevage nextAge (by omega)
    have := frame_phi layer zone short space width live
    have e : j-a = 2^b.rank + (j-(a+2^b.rank)) := by omega
    rw [e,Nat.mul_add (Direct.factor d)]
    omega

end Interval.Live
