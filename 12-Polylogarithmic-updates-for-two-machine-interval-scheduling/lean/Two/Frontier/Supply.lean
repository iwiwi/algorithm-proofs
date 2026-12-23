module
public import Two.Frontier.LineItem

@[expose] public section

namespace Two
open Keys

/-- Current support offered to a growing catalog, with its potential. -/
structure Parcel where
  keys : Keys
  mass : Nat

namespace Parcel

def bank (s : Keys) : Parcel := ⟨s,s.size⟩
def loose (s : Keys) : Parcel := ⟨s,0⟩
def mix (a b : Parcel) : Parcel := ⟨a.keys.union b.keys,a.mass+b.mass⟩
def void := loose empty
def image (P : Int) (f : Int → Int) (s : Keys) := bank (transmit P f s)
def paired (P : Int) (f g : Int → Int) (s : Keys) : Parcel :=
  ⟨transmit P g s,(transmit P g s).size + 10*(transmit P f s).size⟩

def cash (a b : Parcel) (toll : Nat) := b.mass + toll - a.mass

structure Covers (P : Int) (a b : Parcel) (toll : Nat) : Prop where
  start : Inside P a.keys
  stop : Inside P b.keys
  gains : (b.keys.diff a.keys).size + a.mass ≤ b.mass+toll

def Ready (P : Int) (a : Parcel) (s : Keys) :=
  Inside P s ∧ ∀ x ∈ a.keys, x ∈ s

variable {P : Int} {a b c d : Parcel} {toll fee : Nat} {s : Change Keys} {r : Keys}
  {f : Change (Int → Int)}

theorem Covers.increase (q : Covers P a b toll) : a.mass + a.cash b toll = b.mass + toll :=
  Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_left ..) q.gains)

theorem Covers.up (q : Covers P a b toll) (h : toll ≤ fee) : Covers P a b fee :=
  ⟨q.start,q.stop,Nat.le_trans q.gains (Nat.add_le_add_left h _)⟩

theorem Covers.mix (q : Covers P a b toll) (z : Covers P c d fee) :
    Covers P (a.mix c) (b.mix d) (toll+fee) := by
  refine ⟨q.start.union z.start,q.stop.union z.stop,?_⟩
  have w : ((b.keys.union d.keys).diff (a.keys.union c.keys)).size ≤
      (b.keys.diff a.keys).size + (d.keys.diff c.keys).size :=
    Nat.le_trans (card_mono (by simp; grind)) (card_union ..)
  have := q.gains
  have := z.gains
  simp only [Parcel.mix]
  omega

theorem Covers.join (q : Covers P a b toll) (z : Covers P c d fee) :
    (a.mix c).cash (b.mix d) (toll+fee) = a.cash b toll+c.cash d fee := by
  have := q.increase; have := z.increase
  simp only [Parcel.mix,cash] at *
  omega

theorem initial (h : Inside P r) : Covers P void (bank r) 0 :=
  ⟨fun _ m => False.elim (not_mem _ m),h,Nat.le_trans
    (Nat.add_le_add (card_mono (t:=r) fun _ m => ((mem_diff ..).mp m).1) (Nat.le_refl 0))
      (Nat.le_refl _)⟩

theorem donate {t : Keys} (h : Inside P r) (k : Inside P t) :
    Covers P (loose r) (loose t) t.size :=
  ⟨h,k,by simpa only [loose,Nat.add_zero,Nat.zero_add] using
    (card_mono (s:=t.diff r) (t:=t) (fun _ m => ((mem_diff ..).mp m).1))⟩

theorem kept (q : s.Grows P) : Covers P (bank s.src) (bank s.dst) 0 :=
  ⟨q.1,q.2.1,by simp only [bank,q.diff]; have := q.rise; omega⟩

theorem sent (hp : 0 < P) (q : s.Partial P f r) :
    Covers P (image P f.src s.src) (image P f.dst s.dst) (5*r.size) :=
  ⟨transmit_inside hp _ _,transmit_inside hp _ _,Nat.le_trans q.before
    (Nat.add_le_add_left (by omega) _)⟩

theorem Ready.increase (h : Ready P a r) (q : Covers P a b toll) :
    Change.Grows P ⟨r,r.union b.keys⟩ :=
  ⟨h.1,h.1.union q.stop,fun _ m => (mem_union ..).mpr (.inl m)⟩

theorem ready_union (h : Inside P r) (q : Covers P a b toll) :
    Ready P b (r.union b.keys) :=
  ⟨h.union q.stop,fun _ m => (mem_union ..).mpr (.inr m)⟩

theorem Ready.grow (h : Ready P a r) (q : Covers P a b toll) :
    (r.union b.keys).size+a.mass ≤ r.size+b.mass+toll := by
  have u : (r.union b.keys).size ≤ r.size+(b.keys.diff a.keys).size := by
    apply Nat.le_trans _ (card_union ..)
    apply card_mono
    simp only [mem_union,mem_diff]
    have := h.2
    grind
  have := q.gains
  omega

theorem paired_bound (P : Int) (f g : Int → Int) (s : Keys) :
    (paired P f g s).mass ≤ 11*s.size := by
  have := transmit_size P f s
  have := transmit_size P g s
  simp only [paired]; omega

theorem image_bound (P : Int) (f : Int → Int) (s : Keys) :
    (image P f s).mass ≤ s.size := transmit_size P f s

end Parcel
end Two
