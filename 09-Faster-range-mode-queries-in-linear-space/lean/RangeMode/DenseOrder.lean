module

public import RangeMode.RefBackup

@[expose] public section

namespace RangeMode.Dense
open Probe Packed Thin Digits Deep Fringe Ladder

/-- Positions of the keys in increasing order of the column difference. -/
def sorted (d : Nat) (f : Nat → Int) :=
  (List.range d).mergeSort (fun i j => decide (f i ≤ f j))

def atRank (d : Nat) (f : Nat → Int) (i : Nat) :=
  ((sorted d f)[i]?).getD 0
def rank (d : Nat) (f : Nat → Int) (k : Nat) :=
  Directory.champion (fun i => bit (decide (atRank d f i = k))) d

theorem sorted_len (d : Nat) (f : Nat → Int) : (sorted d f).length = d := by
  simp [sorted]

theorem ordered (d : Nat) (f : Nat → Int) :
    (sorted d f).Pairwise (fun i j => f i ≤ f j) := by
  have ht : ∀ a b c : Nat, decide (f a ≤ f b) →
      decide (f b ≤ f c) → decide (f a ≤ f c) := by
    simp only [decide_eq_true_eq]; intro a b c h₁ h₂; omega
  have hv : ∀ a b : Nat, decide (f a ≤ f b) || decide (f b ≤ f a) := by
    simp only [Bool.or_eq_true,decide_eq_true_eq]; intro a b; omega
  simpa [sorted] using List.pairwise_mergeSort (le := fun i j => decide (f i ≤ f j))
    ht hv (List.range d)

theorem rank_eq {d k : Nat} (hk : k < d) (f : Nat → Int) :
    rank d f k < d ∧ atRank d f (rank d f k) = k := by
  have hx : k ∈ sorted d f := by simp [sorted,hk]
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hx
  have hu : atRank d f i = k := by
    rw [atRank,List.getElem?_eq_getElem hi,he]; rfl
  rw [sorted_len] at hi
  obtain ⟨hr,hv⟩ := Directory.champion_spec (Nat.zero_lt_of_lt hk)
    (fun i => bit (decide (atRank d f i = k)))
  have hh : bit (decide (atRank d f i = k)) ≤ bit (decide (atRank d f (rank d f k) = k)) :=
    hv i hi
  refine ⟨hr,?_⟩
  apply Classical.byContradiction; intro he
  simp [bit,hu,he] at hh

theorem monotone {d i j : Nat} (f : Nat → Int) (hi : i < j) (hj : j < d) :
    f (atRank d f i) ≤ f (atRank d f j) := by
  rw [← sorted_len d f] at hj
  have hi' := Nat.lt_trans hi hj
  rw [atRank,atRank,List.getElem?_eq_getElem hi',List.getElem?_eq_getElem hj]
  exact List.pairwise_iff_getElem.mp (ordered d f) i j hi' hj hi

theorem rank_mono {d k x : Nat} {f : Nat → Int} (hk : k < d) (hx : x < d)
    (h : rank d f k < rank d f x) : f k ≤ f x := by
  have hv := monotone f h (rank_eq hx f).1
  rwa [(rank_eq hk f).2,(rank_eq hx f).2] at hv

def delta (a : Ref.Core) (P : Prefixes) (u h : Nat) (k : Nat) : Int :=
  a.b.quotient P h k - (a.b.quotient P (a.ref P u) k : Int)

theorem monotone_delta {a : Ref.Core} {P : Prefixes} {i j k x : Nat}
    (h : a.b.Monotone P) (hk : k < a.b.p.D) (hx : x < a.b.p.D)
    (hc : a.b.good P i j k) (hc' : a.b.good P i j x)
    (he : a.free P (a.b.anchor i) k = false) (he' : a.free P (a.b.anchor i) x = false)
    (hu : a.choice P (a.b.anchor i) k = a.choice P (a.b.anchor i) x)
    (hz : a.shift P (a.b.anchor i) k = a.shift P (a.b.anchor i) x)
    (hl : a.b.fine P i k = a.b.fine P i x) (hr : a.b.fine P j k = a.b.fine P j x)
    (hd : delta a P (a.choice P (a.b.anchor i) k) (a.b.anchor j) k ≤
        delta a P (a.choice P (a.b.anchor i) k) (a.b.anchor j) x) :
    score P i j k ≤ score P i j x := by
  obtain ⟨hl₁,hr₁⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hl₂,hr₂⟩ := Bool.and_eq_true_iff.mp hc'
  have el := (Ref.Core.assigned he).2.2
  have er := (Ref.Core.assigned he').2.2
  rw [hu,hz] at el
  rw [hu] at hd
  unfold delta at hd
  have hd' : a.b.quotient P (a.b.anchor j) k + a.b.quotient P (a.b.anchor i) x ≤
      a.b.quotient P (a.b.anchor j) x + a.b.quotient P (a.b.anchor i) k := by omega
  have hh := Nat.mul_le_mul_left a.b.M hd'
  rw [Nat.mul_add,Nat.mul_add] at hh
  rw [score,score,(Frame.fine_spec h hk (i := i) hl₁).1,(Frame.fine_spec h hk (i := j) hr₁).1,
    (Frame.fine_spec h hx (i := i) hl₂).1,(Frame.fine_spec h hx (i := j) hr₂).1,hl,hr]
  omega

end RangeMode.Dense
