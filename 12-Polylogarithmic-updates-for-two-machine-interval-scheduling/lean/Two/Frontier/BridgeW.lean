module
public import Two.Frontier.SideRead

@[expose] public section
namespace Two
open Keys Duo Change

theorem Release.enlarge {f g : Int → Int} {P : Int} {s t : Keys} (h : Release P s f g)
    (v : ∀ x ∈ s, x ∈ t) : Release P t f g :=
  ⟨h.le,fun x e => v _ (h.whereAt x e)⟩

theorem Change.Lifted.seq {P : Int} {s t : Keys} {f g : Change.Line} (hp : 0 < P)
    (h : f.Lifted P s) (k : g.Lifted P t) :
    Lifted P (f.before g) (g.joined P s t) := by
  have d := h.motion.before hp k.motion
  exact ⟨d.start,d.stop,d.safe,fun x =>
    Int.le_trans (k.start.mono (h.moves.le x)) (k.moves.le _),d.shift⟩

namespace Lamp

def route (P : Int) (v : Int → Int) (i j : Keys) :=
  (Parcel.image P v i).mix (Parcel.bank j)

def backstop (x : Lamp) := x.held.union x.margin
def wire (P : Int) (v : Int → Int) (i j : Keys) (l : Book) (e : Keys)
    (x : Lamp) :=
  ((((route P v i j).mix (Parcel.bank l.base)).mix (Parcel.bank l.endpts)).mix
    (Parcel.bank e)).mix (Parcel.loose (x.cut P))

variable {P : Int} {x y : Lamp} {k l : Keys} {d : Book} {v : Int → Int} {i j : Keys}

theorem wire_le (P : Int) (v : Int → Int) (i j : Keys) (d : Book) (e : Keys) (x : Lamp) :
    (wire P v i j d e x).mass ≤ i.size+j.size+d.weight+e.size := by
  have := transmit_size P v i
  simp only [wire,route,Parcel.image,Parcel.bank,Parcel.mix,Parcel.loose,Book.weight]
  omega

theorem wire_size (P : Int) (v : Int → Int) (i j : Keys) (d : Book) (e : Keys) (x : Lamp) :
    (wire P v i j d e x).keys.size ≤ (wire P v i j d e x).mass + 1 := by
  have h : (x.cut P).size ≤ 1 := pulse_le ..
  have := card_union (transmit P v i) j
  have := card_union ((transmit P v i).union j) d.base
  have := card_union (((transmit P v i).union j).union d.base) d.endpts
  have := card_union ((((transmit P v i).union j).union d.base).union d.endpts) e
  have := card_union (((((transmit P v i).union j).union d.base).union d.endpts).union e)
    (x.cut P)
  simp only [wire,route,Parcel.image,Parcel.bank,Parcel.mix,Parcel.loose]
  omega

theorem Ok.supports (h : x.Ok P) : Inside P x.backstop :=
  (h.inside.1.union h.inside.2.1).union (h.inside.2.2.union h.active)

theorem backstop_bound (x : Lamp) : x.backstop.size ≤ x.seen.total+x.onSet.size := by
  have := card_union x.held x.margin
  have := card_union x.seen.fronts x.seen.high
  have := card_union x.seen.middle x.onSet
  simp only [backstop,held,margin,Marks.total] at *
  omega

theorem wire_valid (hp : 0 < P) (v : Int → Int) (i : Keys) (h : Inside P j)
    (z : d.Valid P) {e : Keys} (p : Inside P e) (x : Lamp) :
    Inside P (wire P v i j d e x).keys :=
  ((((transmit_inside hp _ _).union h).union z.1).union z.2.2 |>.union p).union
    (pulse_ok hp _ _)

structure CrossTime (P : Int) (x y : Lamp) (d : Book) (l : Keys) : Prop where
  young : x.Ok P
  old : y.Ok P
  cmp : Covers P x.duo y.duo d
  higher : ∀ z, x.q P z ≤ y.q P z
  raw : Release P l x.raw y.raw
  noCap : y.cap = none

theorem CrossTime.light (hp : 0 < P) (h : CrossTime P x y d l)
    (raw : ∀ z ∈ l, z ∈ k)
    (main : ∀ z ∈ d.base, z ∈ k)
    (side : ∀ z ∈ d.endpts, z ∈ k)
    (old : ∀ z ∈ y.backstop, z ∈ k)
    (clp : ∀ z ∈ x.cut P, z ∈ k) (b : Bool) :
    Release P k (x.light P b) (y.light P b) := by
  cases b with
  | false => exact h.raw.enlarge raw
  | true =>
    have eq : y.light P true = y.mixed P := by
      funext z; simp [Lamp.light,effect,h.noCap,clamp,mixed,q]
    rw [eq]
    have c := (h.young.uncap hp).moves
    have r := h.raw
    have a := h.higher
    have front (z : Int) (lt : x.raw z < y.raw z) :
        x.raw z%P ∈ k := raw _ (r.whereAt _ (Int.ne_of_lt lt))
    have back (z : Int) (lt : x.q P z < y.q P z) : x.q P z%P ∈ k := by
      rcases h.cmp.diff h.old.jobs z lt with p|p|p
      · exact main _ p
      · exact side _ p
      · exact old _ ((mem_union ..).mpr (.inr ((mem_union ..).mpr (.inr p))))
    refine ⟨fun z => Int.le_trans (c.le z) (Int.max_le.mpr
      ⟨Int.le_trans (r.le _) (Int.le_max_left ..),Int.le_trans (a z) (Int.le_max_right ..)⟩),
      ?_⟩
    intro z neq
    by_cases e : x.light P true z = x.mixed P z
    case neg => exact clp _ (c.whereAt _ e)
    rw [e] at neq
    unfold repeats
    rw [e]
    have := r.le z
    have := a z
    unfold mixed at *
    rcases Int.le_total (x.q P z) (x.raw z) with q|q
    · rw [Int.max_eq_left q]
      rcases Int.lt_or_eq_of_le (r.le z) with p|p
      · exact front _ p
      rw [p]
      exact old _ ((mem_union ..).mpr (.inr (h.old.upper _ (by omega))))
    · rw [Int.max_eq_right q]
      rcases Int.lt_or_eq_of_le (a z) with p|p
      · exact back _ p
      rw [p]
      exact old _ ((mem_union ..).mpr (.inl (h.old.lower _ (by omega))))

end Lamp
end Two
