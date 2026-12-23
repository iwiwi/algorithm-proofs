module
public import Two.Frontier.Retarget

@[expose] public section
namespace Two
open Duo Keys Change
namespace Lamp

def candidates (P : Int) (x y : Lamp) (l : Book) :=
  (arrived P x y l).union (selected P x.duo.f (sides P x y l))

def lastBill (P : Int) (x y : Lamp) (l : Book) (e : Keys) (g : Int → Int) :=
  ((candidates P x y l).union (transmit P g (candidates P x y l))).union e

variable {P z i : Int} {x y : Lamp} {l : Book} {k e : Keys} {g : Int → Int}

theorem Ok.select (hp : 0 < P) (h : x.Ok P) (m : Supports P k (x.q P i)) :
    Supports P (selected P x.duo.f k) (x.duo.f i) := by
  rcases Int.lt_or_eq_of_le (h.between i).1 with t|t
  · have r : x.q P i = x.duo.d i := by
      rw [Lamp.q,Duo.mode] at t ⊢
      split at t <;> rename_i a
      · exact ite_eq_left a
      · omega
    rw [r] at m t
    have u := trans_hit (h.jobs.prev hp) m
    rw [h.jobs.before hp t] at u
    exact (mem_union ..).mpr (.inr u)
  · rw [←t] at m
    exact selected_self hp h.jobs.base m

theorem Raises.candidate (hp : 0 < P) (h : Raises P x y l k)
    (a : x.q P i < x.raw i) (w : x.raw i < y.q P i)
    (r : y.raw i = x.raw i) :
    Supports P (candidates P x y l) (y.duo.f i) := by
  have u : x.duo.f i ≤ y.duo.f i := h.duo.cmp.lo _
  apply (mem_union ..).mpr
  rcases Int.lt_or_eq_of_le u with q|q
  · have b := h.stop.flags.above i
    exact .inl (h.enter hp q (Ok.activated i (by omega)))
  rw [←q]
  exact .inr (h.start.select hp ((h.q hp).moves.whereAt i (Int.ne_of_lt (Int.lt_trans a w))))

def Envelope (P : Int) (y : Lamp) (e : Keys) (g : Int → Int) :=
  ∀ i, y.duo.f i < y.raw i → y.raw i < y.duo.d i →
    Supports P e (y.raw i) ∨ y.raw i = g (y.duo.f i)

theorem Raises.right (hp : 0 < P) (h : Raises P x y l k) (v : Circle P g)
    (env : Envelope P y e g)
    (a : x.q P i < x.raw i) (w : x.raw i < y.q P i)
    (r : y.raw i = x.raw i) :
    Supports P (lastBill P x y l e g) (x.raw i) := by
  have u := h.candidate hp a w r
  rw [←r]
  simp only [Supports,lastBill,mem_union]
  rcases Int.lt_or_eq_of_le (h.stop.flags.above i) with j|j
  · have := h.stop.between i
    rcases env i j (by omega) with n|n
    · exact .inr n
    rw [n]
    exact .inl (.inr (trans_hit v u))
  rw [←j]
  exact .inl (.inl u)

theorem Raises.account (hp : 0 < P) (h : Raises P x y l k) (u : y.Full)
    (shape : Shape P x e) {f : Keys} (v : Circle P g) (env : Envelope P y f g) :
    ShiftOn P ((firstBill P x y l k e).union (lastBill P x y l f g))
      (x.mixed P) (y.mixed P) := by
  intro i ne
  have a : x.raw i ≤ y.raw i := h.raw.moves.le _
  have b : x.q P i ≤ y.q P i := (h.q hp).moves.le _
  unfold mixed at ne ⊢
  apply (mem_union ..).mpr
  rcases Int.le_total (x.q P i) (x.raw i) with d|d
  · rw [Int.max_eq_left d]
    rcases Int.lt_or_eq_of_le a with r|r
    · exact .inl (h.direct hp d r)
    rcases Int.lt_or_eq_of_le d with q|q
    · exact .inr (h.right hp v env q (by omega) r.symm)
    rw [←q]
    left
    simp only [firstBill,mem_union]
    exact .inl (.inl (.inl (.inr (by_wing (by_side ((h.q hp).moves.whereAt i
      (show x.q P i ≠ y.q P i by omega)))))))
  rw [Int.max_eq_right d]
  left
  rcases Int.lt_or_eq_of_le b with r|r
  · simp only [firstBill,mem_union]
    exact .inl (.inl (.inl (.inr (by_wing (by_side ((h.q hp).moves.whereAt i
      (Int.ne_of_lt r)))))))
  rcases Int.lt_or_eq_of_le d with q|q
  · exact h.left hp u shape q (by omega)
  rw [←q]
  exact h.direct hp (by omega) (by omega)

theorem firstBill_le (P : Int) (x y : Lamp) (l : Book) (k e : Keys) :
    (firstBill P x y l k e).size ≤ k.size+(arrived P x y l).size+
      ((y.ledge P).diff (x.ledge P)).size+((y.hollow P).diff (x.hollow P)).size+e.size := by
  let a := assigned P x k
  let b := arrived P x y l
  let c := (y.ledge P).diff (x.ledge P)
  let d := (y.hollow P).diff (x.hollow P)
  let f := transmit P (x.dest P) e
  have u : a.size ≤ k.size := card_image ..
  have v : f.size ≤ e.size := transmit_size ..
  have := card_union a b
  have := card_union (a.union b) c
  have := card_union ((a.union b).union c) d
  have := card_union (((a.union b).union c).union d) f
  simp only [firstBill,a,b,c,d,f] at *
  omega

theorem lastBill_le (P : Int) (x y : Lamp) (l : Book) (e : Keys) (g : Int → Int) :
    (lastBill P x y l e g).size ≤
      2*(arrived P x y l).size+4*(sides P x y l).size+e.size := by
  let a := candidates P x y l
  have u : a.size ≤ (arrived P x y l).size+2*(sides P x y l).size := by
    unfold a candidates
    have := card_union (arrived P x y l) (selected P x.duo.f (sides P x y l))
    have := selected_size P x.duo.f (sides P x y l)
    omega
  have := card_union a (transmit P g a)
  have := transmit_size P g a
  have := card_union (a.union (transmit P g a)) e
  simp only [lastBill,a] at *
  omega

/-- The unique unit coefficient is crucial. All remaining terms
are local changes of finite sets or changes of the two ordinary maps. -/
theorem Raises.additive (hp : 0 < P) (h : Raises P x y l k) (u : y.Full)
    (a : Narrow P x.duo x.raw) (b : Narrow P y.duo y.raw) :
    ∃ d : Keys, ShiftOn P d (x.mixed P) (y.mixed P) ∧
      d.size+x.fund P ≤ k.size+y.fund P+30*((sides P x y l).size+l.base.size+1) := by
  obtain ⟨e,_,he,_,p⟩ := a
  obtain ⟨f,g,hf,v,q⟩ := b
  have s : Shape P x e := fun _ lo hi => (p _ lo hi).imp_right And.right
  have w : Envelope P y f g := fun _ lo hi => (q _ lo hi).imp_right And.left
  refine ⟨_,h.account hp u s v w,?_⟩
  have := card_union (firstBill P x y l k e) (lastBill P x y l f g)
  have := firstBill_le P x y l k e
  have := lastBill_le P x y l f g
  have := arrived_le P x y l
  have := wings_le P x y l
  have := h.loss_live hp
  have := h.loss_ledge hp
  have := h.loss_hollow hp u
  have := card_split (x.live P) (y.live P)
  have := card_split (x.ledge P) (y.ledge P)
  have := card_split (x.hollow P) (y.hollow P)
  unfold fund
  omega

end Lamp
end Two
