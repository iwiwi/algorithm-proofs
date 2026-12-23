module
public import Two.Frontier.TandemRead

@[expose] public section
namespace Two
open Keys

namespace Duo

def Book.Valid (P : Int) (l : Book) :=
  Inside P l.base ∧ Inside P l.mid ∧ Inside P l.endpts

def Book.weight (l : Book) := l.base.size+l.mid.size+l.endpts.size

theorem Book.Valid.all {P : Int} {l : Book} (h : l.Valid P) : Inside P l.all :=
  (h.1.union h.2.1).union h.2.2

theorem Book.all_le (l : Book) : l.all.size ≤ l.weight := by
  have := card_union l.base l.mid
  have := card_union (l.base.union l.mid) l.endpts
  unfold Book.all weight
  omega

theorem Book.moving_le (P : Int) (a : Duo) (l : Book) :
    (l.moving P a).size ≤ 2*l.weight := by
  unfold moving
  have := l.all_le
  have := card_union l.all (transmit P (nextOut P a.f) l.base)
  have := transmit_size P (nextOut P a.f) l.base
  unfold weight at *
  omega

theorem Book.pivots_le (P : Int) (a A : Duo) (l : Book) :
    (l.pivots P a A).size ≤ 2*l.weight := by
  unfold pivots
  have := card_union (transmit P (adj P a.d) l.all) (transmit P (adj P a.f) l.base)
  have := card_union ((transmit P (adj P a.d) l.all).union (transmit P (adj P a.f) l.base))
    (transmit P (fun x => adj P A.f (x-1)) l.mid)
  have := transmit_size P (adj P a.d) l.all
  have := transmit_size P (adj P a.f) l.base
  have := transmit_size P (fun x => adj P A.f (x-1)) l.mid
  have := l.all_le
  unfold weight at *
  omega

end Duo

namespace Change
open Duo

abbrev Line := Change (Int → Int)

def before (x y : Line) : Line := x.zip y (fun f g t => g (f t))
def inv (P : Int) (f : Line) := f.map (Two.adj P)
def lo (a : Change Duo) := a.map Duo.f
def hi (a : Change Duo) := a.map Duo.d

def joined (P : Int) (f : Line) (k l : Keys) := l.union (transmit P f.src k)

structure Decrease (P : Int) (a : Change Duo) (l : Book) : Prop where
  start : a.src.Ok P
  stop : a.dst.Ok P
  cmp : Duo.Covers P a.src a.dst l
  safe : l.Valid P

variable {P : Int} {a : Change Duo} {l : Book} {s : Change Keys}
  {k r : Keys} {f g : Line}

theorem joined_size (P : Int) (f : Line) (k l : Keys) :
    (f.joined P k l).size ≤ l.size+k.size :=
  Nat.le_trans (card_union ..) (Nat.add_le_add_left (transmit_size ..) _)

theorem Motion.before (hp : 0 < P) (u : f.Motion P k) (v : g.Motion P r) :
    (f.before g).Motion P (g.joined P k r) := by
  refine ⟨u.start.cat v.start,u.stop.cat v.stop,v.safe.union (transmit_inside hp _ _),?_⟩
  intro x neq
  change g.src (f.src x) ≠ g.dst (f.dst x) at neq
  apply (mem_union ..).mpr
  by_cases e : f.src x = f.dst x
  · exact .inl (v.shift _ (by rwa [←e] at neq))
  · exact .inr (trans_hit v.start (u.shift _ e))

theorem Decrease.front (h : a.Decrease P l) : a.lo.Motion P l.base :=
  ⟨h.start.base,h.stop.base,h.safe.1,h.cmp.fast.whereAt⟩

theorem Decrease.reverse (hp : 0 < P) (h : a.Decrease P l) :
    (a.lo.inv P).Motion P (transmit P (adj P a.src.f) l.base) :=
  ⟨h.start.base.adjoint hp,h.stop.base.adjoint hp,transmit_inside hp _ _,
    ShiftOn.adj hp h.start.base h.stop.base h.cmp.fast⟩

theorem Decrease.pairBack (hp : 0 < P) (h : a.Decrease P l) (u : s.Grows P) :
    s.Joint P (a.lo.inv P) (a.hi.inv P) (transmit P (adj P a.src.f) l.base)
      (l.back P a.src a.dst s.src s.dst) (60*l.weight) := by
  refine ⟨(h.reverse hp).onKeys u,⟨u,h.start.high.adjoint hp,h.stop.high.adjoint hp,
    (Inside.union ((transmit_inside hp _ _).union (transmit_inside hp _ _) |>.union
      (transmit_inside hp _ _)) (fun _ e => transmit_inside hp _ _ _
        ((mem_diff ..).mp e).1)),h.cmp.back hp h.start h.stop u.1 u.2.2⟩,?_⟩
  have := transmit_size P (adj P a.src.f) l.base
  have := l.pivots_le P a.src a.dst
  have := card_union (l.pivots P a.src a.dst)
    (gain P s.src s.dst (adj P a.src.f) (adj P a.dst.f))
  simp only [fresh,inv,lo,map,Book.back,Book.weight] at *
  omega

def pairedKeys (P : Int) (l : Book) (a : Change Duo) (f : Line) (s : Change Keys)
    (k : Keys) :=
  (a.hi.joined P k (l.moving P a.src)).union (s.fresh P (f.before a.lo))

theorem Decrease.pairFwd (hp : 0 < P) (h : a.Decrease P l) (u : s.Grows P)
    (w : f.Motion P k) :
    s.Joint P (f.before a.lo) (f.before a.hi) (a.lo.joined P k l.base)
      (pairedKeys P l a f s k) (60*(l.weight+k.size)) := by
  have b := (w.before hp h.front).onKeys u
  refine ⟨b,⟨u,w.start.cat h.start.high,w.stop.cat h.stop.high,
    Inside.union ((h.safe.all.union (transmit_inside hp _ _)).union (transmit_inside hp _ _))
      (fun _ e => transmit_inside hp _ _ _ ((mem_diff ..).mp e).1),?_⟩,?_⟩
  · intro x m neq
    apply (mem_union ..).mpr
    change a.src.d (f.src x) ≠ a.dst.d (f.dst x) at neq
    by_cases e : f.src x = f.dst x
    case neg => exact .inl ((mem_union ..).mpr (.inr (trans_hit h.start.high (w.shift _ e))))
    have z := h.cmp.hi (f.src x)
    rw [←e] at neq
    rcases h.cmp.exception h.start _ (by omega : a.src.d (f.src x) < a.dst.d (f.src x))
      with i|i|⟨t,q⟩
    · left; simp only [joined,Book.moving,Book.all,mem_union]
      exact .inl (.inl (.inr i))
    · left; simp only [joined,Book.moving,Book.all,mem_union]
      exact .inl (.inl (.inl (.inl i)))
    change a.src.d (f.src x)%P ∈ _ ∨ a.src.d (f.src x)%P ∈ _
    rw [q]
    by_cases j : repeats P (transmit P (f.before a.lo).src s.src) (a.dst.f (f.src x))
    · rw [transmit_eq u.1 b.start] at j
      obtain ⟨y,_,v⟩ := j
      have r := h.cmp.adjacent hp h.start t (Int.le_of_eq q.symm)
        (y:=f.src y) v
      rw [r.1]
      exact .inl ((mem_union ..).mpr (.inl ((mem_union ..).mpr
        (.inr (trans_hit (next_circle hp h.start) r.2)))))
    · right; apply (mem_diff ..).mpr
      exact ⟨by rw [e]; exact trans_hit b.stop (u.2.2 _ m),j⟩
  · have := joined_size P a.lo k l.base
    have := joined_size P a.hi k (l.moving P a.src)
    have := l.moving_le P a.src
    have := card_union (a.hi.joined P k (l.moving P a.src)) (s.fresh P (f.before a.lo))
    simp only [pairedKeys,Book.weight] at *
    omega

end Change
end Two
