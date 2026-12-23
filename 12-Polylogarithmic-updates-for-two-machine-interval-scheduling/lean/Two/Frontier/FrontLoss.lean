module
public import Two.Frontier.FrontCredit

@[expose] public section
namespace Two
open Duo Keys Change
namespace Lamp

def near (P : Int) (x : Lamp) (l : Book) :=
  transmit P (nextOut P x.duo.f) l.base

def wings (P : Int) (x y : Lamp) (l : Book) :=
  ((sides P x y l).union l.base).union (near P x l)

def arrived (P : Int) (x y : Lamp) (l : Book) :=
  (wings P x y l).union ((y.live P).diff (x.live P))

def Full (x : Lamp) := ∀ z ∈ x.seen.fronts, z ∈ x.onSet

variable {P z : Int} {x y : Lamp} {l : Book} {k : Keys}

theorem by_side {l : Book} (s : Supports P (sides P x y l) z) :
    Supports P (wings P x y l) z :=
  (mem_union ..).mpr (.inl ((mem_union ..).mpr (.inl s)))

theorem by_base {l : Book} {y : Lamp} (s : Supports P l.base z) :
    Supports P (wings P x y l) z :=
  (mem_union ..).mpr (.inl ((mem_union ..).mpr (.inr s)))

theorem by_near (s : Supports P (near P x l) z) :
    Supports P (wings P x y l) z :=
  (mem_union ..).mpr (.inr s)

theorem by_wing (s : Supports P (wings P x y l) z) :
    Supports P (arrived P x y l) z :=
  (mem_union ..).mpr (.inl s)

theorem wings_le (P : Int) (x y : Lamp) (l : Book) :
    (wings P x y l).size ≤ (sides P x y l).size+2*l.base.size := by
  have := card_union (sides P x y l) l.base
  have := card_union ((sides P x y l).union l.base) (near P x l)
  have w : (near P x l).size ≤ l.base.size := transmit_size ..
  unfold wings
  omega

theorem arrived_le (P : Int) (x y : Lamp) (l : Book) :
    (arrived P x y l).size ≤ (wings P x y l).size+((y.live P).diff (x.live P)).size :=
  card_union ..

/-- Crossing an attained old value releases its immediate predecessor.
The crossing can skip several other values. -/
theorem Raises.near (hp : 0 < P) (h : Raises P x y l k) {i : Int}
    (w : x.duo.f i < z) (u : z ≤ y.duo.f i) (a : ∃ t, x.duo.f t = z) :
    Supports P (Lamp.near P x l) z := by
  let j := adj P x.duo.f (z-1)
  have p := h.start.jobs.base
  have q : x.duo.f j ≤ z-1 := adj_at hp p _
  have r := h.stop.jobs.base.mono ((adj_le hp p i (z-1)).mpr (by omega))
  have rr : z ≤ y.duo.f j := Int.le_trans u r
  have shift := h.duo.cmp.shift j (show x.duo.f j < y.duo.f j by omega)
  have e : nextOut P x.duo.f (x.duo.f j) = z := by
    obtain ⟨t,tz⟩ := a
    have g := nextOut_le hp p (show x.duo.f j < x.duo.f t by omega)
    have upper : nextOut P x.duo.f (x.duo.f j) ≤ z := by omega
    have v : z-1 < x.duo.f (j+1) := adj_next hp p _
    rw [nextOut,show adj P x.duo.f (x.duo.f j)=j from adj_fixed hp p (z-1)] at *
    omega
  rw [←e]
  exact trans_hit (next_circle hp h.start.jobs) shift

theorem Raises.enter (hp : 0 < P) (h : Raises P x y l k) {i : Int}
    (w : x.duo.f i < y.duo.f i) (s : Supports P y.onSet (y.duo.f i)) :
    Supports P (arrived P x y l) (y.duo.f i) := by
  by_cases a : Supports P (x.live P) (y.duo.f i)
  · exact by_wing (by_near (h.near hp w (Int.le_refl _) ((h.start.live hp _).mp a).2))
  · exact (mem_union ..).mpr (.inr ((mem_diff ..).mpr
      ⟨(h.stop.live hp _).mpr ⟨s,i,rfl⟩,a⟩))

theorem Raises.falls (hp : 0 < P) (h : Raises P x y l k) (z : Int)
    (a : Supports P (x.live P) z) (b : ¬Supports P (y.live P) z) :
    Supports P l.base z := by
  obtain ⟨m,t,u⟩ := (h.start.live hp z).mp a
  have n : x.duo.f t ≠ y.duo.f t := fun e =>
    b ((h.stop.live hp z).mpr ⟨h.carried _ m,t,e.symm.trans u⟩)
  rw [←u]
  exact h.duo.cmp.fast.whereAt t n

theorem Raises.skipped (hp : 0 < P) (h : Raises P x y l k) {i : Int}
    (a : Supports P (x.live P) z) (p : x.q P i ≤ z) (r : z < y.q P i) :
    Supports P (wings P x y l) z := by
  rcases Int.lt_or_eq_of_le p with q|q
  · by_cases b : Supports P (y.live P) z
    · obtain ⟨t,j⟩ := ((h.stop.live hp z).mp b).2
      have u := h.stop.between i
      have k : z ≤ y.duo.f i := Int.le_of_not_gt (fun e =>
        Int.not_le_of_gt r (Int.le_trans u.2 (j ▸ h.stop.jobs.gap
          (show y.duo.f i < y.duo.f t from j.symm ▸ e))))
      exact by_near (h.near hp (Int.lt_of_le_of_lt (h.start.between i).1 q)
        k ((h.start.live hp z).mp a).2)
    exact by_base (h.falls hp z a b)
  rw [←q]
  exact by_side ((h.q hp).moves.whereAt i (by change x.q P i ≠ y.q P i; omega))

theorem Raises.loss_live (hp : 0 < P) (h : Raises P x y l k) :
    ((x.live P).diff (y.live P)).size ≤ l.base.size :=
  lost_card h.start.safe_live (h.falls hp)

theorem Raises.loss_ledge (hp : 0 < P) (h : Raises P x y l k) :
    ((x.ledge P).diff (y.ledge P)).size ≤ (wings P x y l).size := by
  apply lost_card h.start.safe_ledge
  intro z a b
  obtain ⟨m,s⟩ := (h.start.ledge hp z).mp a
  by_cases u : Supports P (y.live P) z
  · let i := adj P (x.q P) z
    have n : z < y.q P i := by
      apply Int.lt_of_not_ge
      intro e
      have le : x.raw i ≤ y.raw i := h.raw.moves.le _
      exact b ((h.stop.ledge hp z).mpr ⟨u,Int.lt_of_lt_of_le s
        (Int.le_trans le (h.stop.raw.mono ((adj_le hp h.stop.mode i z).mpr e)))⟩)
    exact h.skipped hp m (adj_at hp h.start.mode _) n
  exact by_base (h.falls hp _ m u)

theorem Raises.loss_hollow (hp : 0 < P) (h : Raises P x y l k) (u : y.Full) :
    ((x.hollow P).diff (y.hollow P)).size ≤ (arrived P x y l).size := by
  apply lost_card h.start.safe_hollow
  intro z a b
  obtain ⟨i,m,s,w⟩ := (h.start.hollow hp _).mp a
  have e : z < y.raw i := Int.lt_of_lt_of_le w (h.raw.moves.le i)
  by_cases q : y.q P i = z
  · have p : y.duo.f i = z := Int.le_antisymm
      (Int.le_trans (h.stop.between i).1 (Int.le_of_eq q))
      (Int.le_of_not_gt fun d => b ((h.stop.hollow hp _).mpr ⟨i,q,d,e⟩))
    rw [←p]
    exact h.enter hp (by omega) (u _ (h.stop.flags.low _ (by omega)))
  rw [←m]
  exact by_wing (by_side ((h.q hp).moves.whereAt i (fun r => q (Eq.trans r.symm m))))

end Lamp
end Two
