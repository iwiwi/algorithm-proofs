module

public import RangeMode.MeetReceive

@[expose] public section

namespace RangeMode.Meet
open Probe Packed Thin Digits Deep Fringe Ladder

structure Items where
  n : Nat
  token : Vec
  key : Vec

namespace Items

def fits (l : Items) (p : Shape) := l.n ≤ p.m ∧ ∀ k < l.n, l.token k < 2^p.b

def someAt (l : Items) (f : Mask) := (List.range l.n).any f

theorem exists_iff (l : Items) (f : Mask) :
    l.someAt f ↔ ∃ k < l.n, f k := by simp [someAt]

def has (l : Items) (x : Nat) := l.someAt fun k => decide (l.token k = x)
def find (l : Items) (p : Shape) (s i u : Nat) :=
  l.someAt fun k => decide (p.val s l.token i k = u)

def trueHits (l r : Items) := weight l.n fun k => r.has (l.token k)
def hits (l r : Items) (p : Shape) (s i : Nat) :=
  weight l.n fun k => r.find p s i (p.val s l.token i k)

def inv (l : Items) (p : Shape) (s u : Nat) :=
  Directory.champion (fun k => bit (decide (p.pos s l.token k = u))) p.m
def live (l : Items) (p : Shape) (s u : Nat) :=
  decide (l.inv p s u < l.n) && decide (p.pos s l.token (l.inv p s u)=u)

theorem inv_eq {l : Items} {p : Shape} {k : Nat} (s : Nat) (hk : k < p.m) :
    l.inv p s (p.pos s l.token k) = k := by
  let u := p.pos s l.token k
  obtain ⟨ha,hb⟩ := Directory.champion_spec p.mp
    (fun j => bit (decide (p.pos s l.token j = u)))
  apply Shape.unique ha hk
  have hh := hb k hk
  change bit (decide (u=u)) ≤ bit (decide (p.pos s l.token (l.inv p s u) = u)) at hh
  apply Classical.byContradiction; intro he
  change p.pos s l.token (l.inv p s u) ≠ u at he
  simp [bit,he] at hh

theorem live_eq {l : Items} {p : Shape} {k : Nat} (s : Nat) (h : l.fits p) (hk : k < l.n) :
    l.live p s (p.pos s l.token k) := by
  simp [live,inv_eq (l := l) s (Nat.lt_of_lt_of_le hk h.1),hk]

def input (l r : Items) (p : Shape) (s : Nat) : Sift.Inputs where
  S := l.live p s
  X := fun _ _ => 1
  Y := fun i u => bit (r.find p s i (p.image s l.token i u))

theorem input_hit {l r : Items} {p : Shape} {k : Nat}
    (s : Nat) (h : l.fits p) (hk : k < l.n) (he : r.has (l.token k))
    (i : Nat) (hi : i < p.depth) :
    (l.input r p s).X i (p.pos s l.token k) =
      (l.input r p s).Y i (p.pos s l.token k) := by
  obtain ⟨j,hj,hg⟩ := (r.exists_iff _).mp he
  have hv := of_decide_eq_true hg
  have hh : r.find p s i (p.val s l.token i k) := (r.exists_iff _).mpr
    ⟨j,hj,decide_eq_true (by simp only [Shape.val,hv])⟩
  change 1 = bit (r.find p s i (p.image s l.token i (p.pos s l.token k)))
  rw [Shape.image_ok s _ (Nat.le_of_lt_succ hi) (Nat.lt_of_lt_of_le hk h.1),hh]
  rfl

end Items

end RangeMode.Meet
