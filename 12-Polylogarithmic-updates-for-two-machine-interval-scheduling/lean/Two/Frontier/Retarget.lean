module
public import Two.Frontier.FrontLoss

@[expose] public section
namespace Two
open Duo Keys Change
namespace Lamp

/-- A released raw output can pay for the end of its own plateau instead.
There is exactly one account per upstream key. -/
def dest (P : Int) (x : Lamp) (z : Int) := x.q P (adj P x.raw z)

def assigned (P : Int) (x : Lamp) (k : Keys) :=
  k.image (fun z => if z ∈ x.live P ∧ z < x.dest P z then x.dest P z%P else z)

def firstBill (P : Int) (x y : Lamp) (l : Book) (k e : Keys) :=
  ((((assigned P x k).union (arrived P x y l)).union
    ((y.ledge P).diff (x.ledge P))).union
    ((y.hollow P).diff (x.hollow P))).union (transmit P (x.dest P) e)

variable {P z i : Int} {x y : Lamp} {l : Book} {k e : Keys}

theorem Ok.dest (hp : 0 < P) (h : x.Ok P) : Circle P (x.dest P) :=
  (h.raw.adjoint hp).cat h.mode

theorem Ok.assigned (hp : 0 < P) (h : x.Ok P) (r : Supports P k z) :
    (if Supports P (x.live P) z ∧ z < x.dest P z then x.dest P z%P else z%P)
      ∈ Lamp.assigned P x k := by
  refine (mem_image ..).mpr ⟨_,r,?_⟩
  have t := (h.dest hp).same (Int.emod_emod z P)
  have q : (z%P < x.dest P (z%P)) = (z < x.dest P z) := propext (by omega)
  simp only [q,Supports,(h.dest hp).congr (Int.emod_emod z P)]

theorem Raises.divert (hp : 0 < P) (h : Raises P x y l k)
    (a : Supports P (x.live P) z) (b : z < x.dest P z)
    (c : x.q P i ≤ z) (d : z < y.raw i) :
    Supports P (wings P x y l) z ∨ Supports P ((y.ledge P).diff (x.ledge P)) z := by
  by_cases s : Supports P (y.live P) z
  case neg => exact .inl (by_base (h.falls hp _ a s))
  by_cases q : z < y.q P i
  · exact .inl (h.skipped hp a c q)
  right
  apply (mem_diff ..).mpr
  refine ⟨(h.stop.ledge hp z).mpr ⟨s,Int.lt_of_lt_of_le d
    (h.stop.raw.mono ((adj_le hp h.stop.mode _ _).mpr (Int.not_lt.mp q)))⟩,?_⟩
  intro m
  have t := ((h.start.ledge hp z).mp m).2
  have v := adj_le hp h.start.raw (adj P (x.q P) z) z
  have j := h.start.mode.mono
    (show adj P x.raw z ≤ adj P (x.q P) z by omega)
  have := adj_at hp h.start.mode z
  unfold Lamp.dest at b
  omega

theorem Raises.direct (hp : 0 < P) (h : Raises P x y l k)
    (c : x.q P i ≤ x.raw i) (d : x.raw i < y.raw i) :
    Supports P (firstBill P x y l k e) (x.raw i) := by
  have m := h.start.assigned hp (k:=k) (z:=x.raw i)
    (h.raw.moves.whereAt i (Int.ne_of_lt d))
  simp only [Supports,firstBill,mem_union]
  split at m
  next r =>
    rcases h.divert hp r.1 r.2 c d with q|q
    · exact .inl (.inl (.inl (.inr (by_wing q))))
    · exact .inl (.inl (.inr q))
  exact .inl (.inl (.inl (.inl m)))

theorem Ok.fiber (v : x.Ok P) {t : Int}
    (s : x.duo.f i < x.q P i) (u : x.q P t = x.q P i)
    (w : x.duo.f t < x.q P i) : x.duo.f t = x.duo.f i := by
  have a := v.between i
  have b := v.between t
  rcases Int.lt_trichotomy (x.duo.f t) (x.duo.f i) with e|e|e
  · have := v.jobs.gap e; omega
  · exact e
  · have := v.jobs.gap e; omega

theorem Ok.at_end (hp : 0 < P) (v : x.Ok P) {t : Int}
    (s : x.raw i < x.q P i) (u : x.q P t = x.q P i) (w : x.q P i < x.raw t) :
    x.dest P (x.raw i) = x.q P i := by
  have a := v.mode.mono (tip_above hp v.raw i)
  have b := adj_le hp v.raw t (x.raw i)
  have c := v.mode.mono (show tip P x.raw i ≤ t by unfold tip; omega)
  exact Int.le_antisymm (Int.le_trans c (Int.le_of_eq u)) a

def Shape (P : Int) (x : Lamp) (e : Keys) :=
  ∀ i, x.duo.f i < x.raw i → x.raw i < x.duo.d i → Supports P e (x.raw i) ∨
    ∀ t, x.duo.f t = x.duo.f i → x.raw t ≤ x.raw i

/-- Repetition forces a unique target for the incoming key or a bounded exception. -/
theorem Raises.repeated (hp : 0 < P) (h : Raises P x y l k) (shape : Shape P x e)
    (a : x.raw i < x.q P i) (w : x.q P i < y.raw i)
    (b : Supports P (x.hollow P) (x.q P i)) :
    Supports P (assigned P x k) (x.q P i) ∨
      Supports P (transmit P (x.dest P) e) (x.q P i) := by
  obtain ⟨t,u,f,v⟩ := (h.start.hollow hp _).mp b
  have lo := h.start.flags.above i
  have m := h.start.fiber (Int.lt_of_le_of_lt lo a) u f
  have r := h.start.at_end hp a u v
  rcases Int.lt_or_eq_of_le lo with p|p
  · rcases shape _ p (Int.lt_of_lt_of_le a (h.start.between i).2) with n|n
    · right; rw [←r]; exact trans_hit (h.start.dest hp) n
    · have := n _ m; omega
  have use := h.start.assigned hp (k:=k) (z:=x.raw i)
    (h.raw.moves.whereAt i (Int.ne_of_lt (Int.lt_trans a w)))
  have on : Supports P (x.live P) (x.raw i) :=
    (h.start.live hp _).mpr ⟨by rw [←p]; exact Ok.activated i (by omega),i,p⟩
  rw [ite_eq_left ⟨on,by omega⟩,r] at use
  exact .inl use

theorem Raises.left (hp : 0 < P) (h : Raises P x y l k) (u : y.Full)
    (shape : Shape P x e) (a : x.raw i < x.q P i) (w : x.q P i < y.raw i) :
    Supports P (firstBill P x y l k e) (x.q P i) := by
  simp only [Supports,firstBill,mem_union]
  by_cases q : x.q P i = y.q P i
  case neg =>
    exact .inl (.inl (.inl (.inr (by_wing (by_side ((h.q hp).moves.whereAt i q))))))
  rcases Int.lt_or_eq_of_le (h.stop.between i).1 with b|b
  · by_cases t : Supports P (x.hollow P) (x.q P i)
    · rcases h.repeated hp shape a w t with r|r
      · exact .inl (.inl (.inl (.inl r)))
      · exact .inr r
    · exact .inl (.inr ((mem_diff ..).mpr
        ⟨(h.stop.hollow hp _).mpr ⟨i,q.symm,by omega,w⟩,t⟩))
  have r := h.enter hp (i:=i) (by have := h.start.flags.above i; omega)
    (u _ (h.stop.flags.low _ (by omega)))
  exact .inl (.inl (.inl (.inr (by rw [q,←b]; exact r))))

end Lamp
end Two
