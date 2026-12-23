module
public import Two.Frontier.CreditSum

@[expose] public section

variable {δ : Nat}
namespace Two
open Duo Keys Change

/-- Retain just the attained levels with a strictly rising endpoint. -/
def restrictRise (P : Int) (f g : Int → Int) (u : Keys) :=
  u.keep (fun z => decide (f (adj P f z) = z ∧ z < g (adj P f z)))

variable {P : Int} {f g : Int → Int} {k : Keys}

theorem restrict_size (P : Int) (f g : Int → Int) (k : Keys) :
    (restrictRise P f g k).size ≤ k.size := card_mono (fun _ e => ((mem_keep ..).mp e).1)

theorem Change.Lifted.strict (hp : 0 < P) (m : Lifted P ⟨f,g⟩ k) :
    Lifted P ⟨f,g⟩ (restrictRise P f g k) := by
  have c : Circle P f := m.start
  have d : Circle P g := m.stop
  refine ⟨c,d,fun z h => m.safe z ((mem_keep ..).mp h).1,m.moves.le,?_⟩
  intro i n
  have lt : f i < g i := (Int.lt_or_eq_of_le (m.moves.le i)).resolve_right n
  have t : f (adj P f (f i)) = f i := tip_eq hp c _
  have a : g i ≤ g (adj P f (f i)) := d.mono (tip_above hp c _)
  have e := ((c.adjoint hp).cat c).same (Int.emod_emod (f i) P)
  have b := ((c.adjoint hp).cat d).same (Int.emod_emod (f i) P)
  change f i%P ∈ restrictRise P f g k
  simp only [restrictRise,mem_keep,decide_eq_true_eq]
  exact ⟨m.moves.whereAt _ n,by omega,by omega⟩

theorem restrict_minimal (m : Inside P k) {u : Keys} (h : ShiftOn P u f g) :
    (restrictRise P f g k).size ≤ u.size := by
  apply card_mono
  intro z e
  simp only [restrictRise,mem_keep,decide_eq_true_eq] at e
  have p := h (adj P f z) (by omega)
  rwa [repeats,e.2.1,Int.emod_eq_of_lt (m z e.1).1 (m z e.1).2] at p

namespace Lamp

def alarms (P : Int) (b : Bool) (x y : Lamp) (l : Book) (k : Keys) :=
  if b then restrictRise P (x.light P true) (y.light P true) (unhook P true x y l k) else k

variable {x y : Lamp} {l : Book}

theorem Raises.alarms (hp : 0 < P) (h : Raises P x y l k) (b : Bool) :
    Lifted P ⟨x.light P b,y.light P b⟩ (Lamp.alarms P b x y l k) := by
  cases b with
  | true => exact (h.light hp true).strict hp
  | false => exact h.raw

theorem alarms_le (P : Int) (b : Bool) (x y : Lamp) (l : Book) (k : Keys) :
    (alarms P b x y l k).size ≤ (unhook P b x y l k).size := by
  cases b with
  | true => exact restrict_size ..
  | false => exact Nat.le_refl _

theorem Raises.strictRate (hp : 0 < P) (h : Raises P x y l k) (u : y.Full)
    (a : Narrow P x.duo x.raw) (b : Narrow P y.duo y.raw) :
    (Lamp.alarms P true x y l k).size+x.fund P ≤
      k.size+y.fund P+31*((sides P x y l).size+l.base.size+1) := by
  obtain ⟨d,m,r⟩ := h.additive hp u a b
  have v : ShiftOn P ((x.cut P).union d) (x.light P true) (y.light P true) := by
    have eq : y.light P true = y.mixed P := by
      funext z
      simp [Lamp.light,effect,h.blank,clamp,mixed,Lamp.q]
    rw [eq]
    intro z t
    apply (mem_union ..).mpr
    by_cases e : x.light P true z = x.mixed P z
    · rw [e] at t ⊢
      exact .inr (m _ t)
    · exact .inl ((h.start.uncap hp).moves.whereAt _ e)
  have w : (Lamp.alarms P true x y l k).size ≤ ((x.cut P).union d).size :=
    restrict_minimal (h.light hp true).safe v
  have := card_union (x.cut P) d
  have j : (x.cut P).size ≤ 1 := pulse_le ..
  omega

end Lamp

namespace Machine

def Batch.strict {I : Type} {D : Context I} {m : I → Nat} {p : I → Int}
    {a b : I → Int → Int} {s : I → Keys} (u : Batch δ D m s) (l : Fibre δ D p a) (r : Query δ D b) :
    Batch δ D m (fun i => restrictRise (p i) (a i) (b i) (s i)) := by
  apply u.select (fun _ _ e => ((mem_keep ..).mp e).1)
  intro J E e h y t z
  have q := l.upper h z
  have k := Access.plus E (fun i => Cell.num (adj (p (e i)) (a (e i)) (y i)))
  have d := h.comp k
  have u : Word δ (E.plus (fun i => Cell.num (adj (p (e i)) (a (e i)) (y i))))
      (fun i => adj (p (e i)) (a (e i)) (y i)) := ⟨Fast.last _ _,q.small⟩
  have cond := ((l.forward d u).test (z.atCtx k)).and ((z.atCtx k).lt (r d u))
  have h : Test δ E (fun i => a (e i) (adj (p (e i)) (a (e i)) (y i)) = y i ∧
      y i < b (e i) (adj (p (e i)) (a (e i)) (y i))) := ⟨_,q.read.bind cond.2.1,cond.2.2⟩
  exact h.iff fun j => by simp only [mem_keep,t j,true_and,decide_eq_true_eq]

end Machine
end Two
