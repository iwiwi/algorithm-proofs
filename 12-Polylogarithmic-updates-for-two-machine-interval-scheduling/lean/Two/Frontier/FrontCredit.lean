module
public import Two.Frontier.Underpass

@[expose] public section
namespace Two
open Duo Keys Change
namespace Lamp

/-- Three sets for the counting argument. None is part of the stored state. -/
def live (P : Int) (x : Lamp) :=
  x.onSet.keep fun z => decide (floorOut P x.duo.f z = z)

def ledge (P : Int) (x : Lamp) :=
  (x.live P).keep fun z => decide (z < x.raw (adj P (x.q P) z))

def reach (P : Int) (x : Lamp) (z : Int) :=
  min (adj P (x.q P) z) (adj P x.duo.f (z-1))

def hollow (P : Int) (x : Lamp) :=
  x.seen.high.keep fun z => decide (x.q P (x.reach P z) = z ∧ z < x.raw (x.reach P z))

def fund (P : Int) (x : Lamp) :=
  (x.hollow P).size + (x.ledge P).size + 10*(x.live P).size

variable {P z : Int} {x y : Lamp}

theorem Ok.live (hp : 0 < P) (v : x.Ok P) (z : Int) :
    Supports P (x.live P) z ↔ Supports P x.onSet z ∧ ∃ t, x.duo.f t = z := by
  simp only [Supports,Lamp.live,mem_keep,decide_eq_true_eq]
  have w := (floor_circle hp v.jobs.base).same (Int.emod_emod z P)
  constructor
  · rintro ⟨s,k⟩
    exact ⟨s,adj P x.duo.f z,show floorOut P x.duo.f z = z by omega⟩
  · rintro ⟨s,t,rfl⟩
    have g : floorOut P x.duo.f (x.duo.f t) = x.duo.f t := tip_eq hp v.jobs.base _
    exact ⟨s,by omega⟩

theorem Ok.ledge (hp : 0 < P) (v : x.Ok P) (z : Int) :
    Supports P (x.ledge P) z ↔
      Supports P (x.live P) z ∧ z < x.raw (adj P (x.q P) z) := by
  simp only [Supports,Lamp.ledge,mem_keep,decide_eq_true_eq]
  have w := ((v.mode.adjoint hp).cat v.raw).same (Int.emod_emod z P)
  exact and_congr_right fun _ => by omega

theorem Ok.reach (hp : 0 < P) (v : x.Ok P) : Circle P (x.reach P) := by
  have p : Circle P (fun z => z-1) :=
    ⟨fun h => by omega,fun _ _ _ => by omega⟩
  exact (v.mode.adjoint hp).min (p.cat (v.jobs.base.adjoint hp))

theorem Ok.hollow (hp : 0 < P) (v : x.Ok P) (z : Int) :
    Supports P (x.hollow P) z ↔ ∃ t, x.q P t = z ∧ x.duo.f t < z ∧ z < x.raw t := by
  simp only [Supports,Lamp.hollow,mem_keep,decide_eq_true_eq]
  have p := ((v.reach hp).cat v.mode).same (Int.emod_emod z P)
  have q := ((v.reach hp).cat v.raw).same (Int.emod_emod z P)
  have c := (adj_le hp v.mode (x.reach P z) z).mp (Int.min_le_left ..)
  have d := (adj_le hp v.jobs.base (x.reach P z) (z-1)).mp (Int.min_le_right ..)
  constructor
  · rintro ⟨_,e,h⟩
    exact ⟨_,show x.q P (x.reach P z) = z by omega,by omega,by omega⟩
  · rintro ⟨t,e,d',w⟩
    have l : t ≤ x.reach P z := Int.le_min.mpr
      ⟨(adj_le hp v.mode _ _).mpr (by omega),(adj_le hp v.jobs.base _ _).mpr (by omega)⟩
    have := v.raw.mono l
    have := v.mode.mono l
    have top : x.duo.d t = z := by
      rw [Lamp.q,Duo.mode] at e
      split at e <;> omega
    exact ⟨top ▸ v.flags.high t (by omega),by omega,by omega⟩

theorem fund_bound (P : Int) (x : Lamp) :
    x.fund P ≤ x.seen.high.size+11*x.onSet.size := by
  have a : (x.hollow P).size ≤ x.seen.high.size :=
    card_mono fun _ h => ((mem_keep ..).mp h).1
  have b : (x.ledge P).size ≤ (x.live P).size :=
    card_mono fun _ h => ((mem_keep ..).mp h).1
  have c : (x.live P).size ≤ x.onSet.size :=
    card_mono fun _ h => ((mem_keep ..).mp h).1
  unfold fund
  omega

theorem Ok.safe_live (v : x.Ok P) : Inside P (x.live P) :=
  fun z a => v.active z ((mem_keep ..).mp a).1

theorem Ok.safe_ledge (v : x.Ok P) : Inside P (x.ledge P) :=
  fun z a => v.safe_live z ((mem_keep ..).mp a).1

theorem Ok.safe_hollow (v : x.Ok P) : Inside P (x.hollow P) :=
  fun z a => v.inside.2.1 z ((mem_keep ..).mp a).1

theorem carried_card {s r : Keys} (h : Inside P s)
    (e : ∀ z, Supports P s z → Supports P r z) : s.size ≤ r.size :=
  card_mono fun z m => by
    have eq := Int.emod_eq_of_lt (h z m).1 (h z m).2
    simpa only [Supports,eq] using e z (by rwa [Supports,eq])

theorem lost_card {s t r : Keys} (h : Inside P s)
    (e : ∀ z, Supports P s z → ¬Supports P t z → Supports P r z) :
    (s.diff t).size ≤ r.size := by
  apply carried_card (h.diff t)
  intro z m
  exact e z ((mem_diff ..).mp m).1 ((mem_diff ..).mp m).2

theorem Ok.between (v : x.Ok P) (z : Int) :
    x.duo.f z ≤ x.q P z ∧ x.q P z ≤ x.duo.d z :=
  v.jobs.mode_le z

theorem Ok.activated (i : Int) (h : x.duo.f i < x.q P i) : Supports P x.onSet (x.duo.f i) := by
  rw [Lamp.q,Duo.mode] at h
  split at h <;> first | assumption | omega

end Lamp
end Two
