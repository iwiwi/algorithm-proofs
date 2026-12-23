module
public import Two.Frontier.Collisions

@[expose] public section
namespace Two.Duo
open Keys

/-- One label suffices for either coordinate. Coincident coordinates
strictly below the response require a second unit at that label. -/
structure Paid (P : Int) (a : Duo) (u : Int → Int) (s t : Keys) : Prop where
  low : ∀ x, a.f x < u x → Supports P s (a.f x)
  high : ∀ x, a.d x < u x → Supports P s (a.d x)
  twice : ∀ x, a.f x = a.d x → a.f x < u x → Supports P t (a.f x)

def Bounded (P : Int) (a : Duo) (u : Int → Int) (f : Keys) (m : Nat) :=
  ∃ s t : Keys, Paid P a u s t ∧ (∀ z ∈ f, z ∈ s) ∧ s.size+t.size ≤ m

variable {P : Int} {a b : Duo} {u v : Int → Int} {l r d e s t f g : Keys} {m n : Nat}

theorem Tags.count (x : Tags P a u ⟨f,g,t⟩) :
    Bounded P a u f (f.size+g.size+f.size) := by
  refine ⟨f.union g,f,⟨?_,?_,?_⟩,fun _ z => (mem_union ..).mpr (.inl z),
    Nat.add_le_add_right (card_union ..) _⟩
  · exact fun i h => (mem_union ..).mpr (.inl (x.low i h))
  · exact fun i h => (mem_union ..).mpr (.inr (x.high i h))
  exact fun i _ => x.low i

theorem Bounded.more (x : Bounded P a u f m) (e : m≤n) : Bounded P a u f n := by
  obtain ⟨s,t,h,i,j⟩ := x
  exact ⟨s,t,h,i,Nat.le_trans j e⟩

namespace Paid

def firstSet (P : Int) (b : Duo) (l r : Keys) := (transmit P b.f l).union r

theorem first (q : b.Ok P) (c : ∀ z, a.f z ≤ u z)
    (x : Paid P a u l d) (y : Paid P b v r e) (i : Int) (w : b.f (a.f i)<v (u i)) :
    Supports P (firstSet P b l r) (b.f (a.f i)) := by
  apply (mem_union ..).mpr
  rcases Int.lt_or_eq_of_le (c i) with h|h
  · exact .inl (push_mem q.base (x.low _ h))
  rw [←h] at w
  exact .inr (y.low _ w)

/-- When the second term of the maximum wins, a new label may be
needed. If the left response has deviated, its first label has either a
spare projection or a second unit. -/
theorem second (p : a.Ok P) (q : b.Ok P)
    (x : Paid P a u l d) (y : Paid P b v r e)
    (c : ∀ z, a.f z ≤ u z) (i : Int)
    (k : b.f (a.d i) ≤ b.f (a.f i)) (w : b.d (a.f i) < v (u i)) :
    (Supports P r (b.d (a.f i)) ∧
      (b.f (a.f i) = b.d (a.f i) → Supports P e (b.f (a.f i)))) ∨
    (Supports P l (a.f i) ∧ Spare P b.f l r (a.f i)) ∨ Supports P d (a.f i) := by
  rcases Int.lt_or_eq_of_le (c i) with h|h
  · by_cases g : b.f (a.f i)<b.f (a.d i)
    · omega
    have z := q.base.mono (p.le i)
    have := q.le (a.f i)
    right
    by_cases j : a.d i < u i
    · rcases Int.lt_or_eq_of_le (p.le i) with m|m
      · exact .inl ⟨x.low i h,.inr ⟨a.d i,x.high _ j,m,by omega⟩⟩
      exact .inr (x.twice i m h)
    have t := q.base.mono (Int.not_lt.mp j)
    have := q.base.mono (Int.le_of_lt h)
    have m := y.low (u i) (by omega)
    rw [show b.f (u i)=b.f (a.f i) by omega] at m
    exact .inl ⟨x.low _ h,.inl m⟩
  rw [←h] at w
  exact .inl ⟨y.high _ w,fun eq => y.twice _ eq (by omega)⟩

theorem reserve (p : a.Ok P) (q : b.Ok P)
    (x : Paid P a u l d) (y : Paid P b v r e)
    (c : ∀ z, a.f z ≤ u z)
    (extra : ∀ z, Supports P l z → Spare P b.f l r z → Supports P s z)
    (i : Int) (k : b.f (a.d i) ≤ b.f (a.f i)) (w : b.d (a.f i) < v (u i)) :
    (Supports P r (b.d (a.f i)) ∧
      (b.f (a.f i) = b.d (a.f i) → Supports P e (b.f (a.f i)))) ∨
    Supports P (transmit P b.d (s.union d)) (b.d (a.f i)) := by
  rcases second p q x y c i k w with h|⟨a,z⟩|h
  · exact .inl h
  · exact .inr (push_mem q.high ((mem_union ..).mpr (.inl (extra _ a z))))
  exact .inr (push_mem q.high ((mem_union ..).mpr (.inr h)))

theorem product (p : a.Ok P) (q : b.Ok P)
    (x : Paid P a u l d) (y : Paid P b v r e)
    (c : ∀ z, a.f z ≤ u z) (m : Circle P v)
    (extra : ∀ z, Supports P l z → Spare P b.f l r z → Supports P s z) :
    let start := firstSet P b l r
    let next := transmit P b.d (s.union d)
    Paid P (a.cat b) (fun x => v (u x)) (start.union next)
      (e.union (next.diff (next.diff start))) := by
  have keep := first q c x y
  have use := reserve p q x y c extra
  constructor
  · exact fun i w => (mem_union ..).mpr (.inl (keep i w))
  · intro i w
    simp only [cat] at w ⊢
    apply (mem_union ..).mpr
    rcases Int.le_total (b.d (a.f i)) (b.f (a.d i)) with k|k
    · rw [Int.max_eq_left k] at w ⊢
      left
      apply (mem_union ..).mpr
      by_cases g : a.d i < u i
      · exact .inl (push_mem q.base (x.high i g))
      exact .inr (y.low _ (Int.lt_of_lt_of_le w (m.mono (Int.not_lt.mp g))))
    rw [Int.max_eq_right k] at w ⊢
    by_cases h : b.f (a.f i) < b.f (a.d i)
    · have eq := Int.le_antisymm (q.gap h) k
      rw [eq] at w ⊢
      left
      apply (mem_union ..).mpr
      by_cases g : a.d i < u i
      · exact .inl (push_mem q.base (x.high i g))
      exact .inr (y.low _ (Int.lt_of_lt_of_le w (m.mono (Int.not_lt.mp g))))
    exact (use i (Int.not_lt.mp h) w).imp (fun h => (mem_union ..).mpr (.inr h.1)) id
  · intro i h w
    simp only [cat] at h w ⊢
    have := q.le (a.f i)
    have r : b.f (a.f i)=b.d (a.f i) := by omega
    apply (mem_union ..).mpr
    rcases use i (by omega) (by omega) with e|e
    · exact .inl (e.2 r)
    rw [←r] at e
    exact .inr ((mem_diff ..).mpr ⟨e,fun h => ((mem_diff ..).mp h).2 (keep _ w)⟩)

end Paid

theorem Bounded.product (hp : 0<P) (p : a.Ok P) (q : b.Ok P)
    (x : Bounded P a u f m) (y : Bounded P b v g n)
    (c : ∀ z, a.f z ≤ u z) (h : Circle P v) :
    Bounded P (a.cat b) (fun x => v (u x)) (Paid.firstSet P b f g) (m+n) := by
  obtain ⟨l,d,L,j,k⟩ := x
  obtain ⟨r,e,R,j',k'⟩ := y
  obtain ⟨s,w,o⟩ := spare_bound hp q.base l r
  let base := Paid.firstSet P b l r
  let t := transmit P b.d (s.union d)
  refine ⟨_,_,L.product p q R c h w,?_,?_⟩
  · intro z hz
    apply (mem_union ..).mpr
    left
    apply (mem_union ..).mpr
    rcases (mem_union ..).mp hz with a|a
    · obtain ⟨x,u,rfl⟩ := (mem_image ..).mp a
      exact .inl ((mem_image ..).mpr ⟨x,j _ u,rfl⟩)
    exact .inr (j' _ a)
  change (base.union t).size + (e.union (t.diff (t.diff base))).size ≤ m+n
  change base.size + s.size ≤ _ at o
  have := card_union_sub base t
  have := card_union e (t.diff (t.diff base))
  have := card_remainder (l:=t) (r:=t.diff base) (fun _ z => ((mem_diff ..).mp z).1)
  have z : t.size ≤ s.size + d.size := Nat.le_trans (transmit_size ..) (card_union ..)
  omega

end Two.Duo
