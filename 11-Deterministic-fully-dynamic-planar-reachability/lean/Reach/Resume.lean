module
public import Reach.Inventory

@[expose] public section

/-! Reuse an old record in a new merge. The matching information is
strictly structural, allowing entire circular lists to be reflected. -/
namespace Reach.Ribbons
open Flux Words Signs Contours

variable {I H X F B E : Type} {g : Trace I H X F B} {r : Route g} {u : Splice r E}
    {L : List E} {a : Partition u L} {p : Ends Nat E}
    {s : Signal (Sum B H)} {d : Record E} {i : I} {out : List Arc}
    {A U : PredV Nat}

structure Insertable (a : Partition u L) (i : I) (d : Record E) (U A : PredV Nat) : Prop where
  part : a.part i = d.L
  real : supports d.D A
  owned : ∀ x, U x → A x → d.T x
  free : ∀ x, U x → x < d.base
  hidden : ∀ w, w ∈ a.hidden i → ∃ v, v ∈ d.hidden ∧ w.Perm v
  count : ∀ h k, g.owner h = i → g.owner k = i → h ≠ k → d.two = true ∧
      ∀ m, g.owner m = i → m = h ∨ m = k
  circle : d.two = true → ∀ h, g.owner h = i →
    ∃ j l, aligned ((l++[g.last h]).map u.gap) (d.gaps j) ∧
      ∀ x, g.hole x = h → x ∈ l++[g.last h]

variable [DecidableEq X]

def offer (d : Record E) (out : List Arc) (takeBoth : Bool) :=
  if takeBoth && d.two then graph out else separate (plain (graph out))

theorem resume (ready : Holds p d out) (fits : Insertable a i d U A)
    (req : pairOnly (Picks g s i)) :
    ∃ P Q z, Saved p a s U A (cells d) d.D i P Q z ∧
       (Q = graph out ∨ Q = separate (plain (graph out))) := by
  obtain ⟨P,t,rep,real,cert,marked⟩ := ready.real
  have usedP : uses P A := use_plain (rep.symm ▸ fits.real)
  have usedQ := inventory ready
  have all := enlarge cert usedP usedQ fits.owned (U := U) (by
    intro x m h
    exact Or.resolve_right h (fun k => Nat.not_lt_of_le k.1 (fits.free _ m)))
  rw [← fits.part] at real
  rcases req with quiet|⟨h,k,ne,select⟩
  · refine ⟨_,_,_,⟨?_,erase_usage usedP,erase_usage usedQ,(plain_disks _).trans rep,
        erase_voltage real,remove_signs all⟩,.inr rfl⟩
    constructor
    · exact fun _ _ => empty _
    · intro x own
      have q : s (.inr (g.hole x)) ≠ true := fun y => quiet _ ⟨own,y⟩
      rw [empty]
      simp [q]
  have both := fits.count h k ((select h).mpr (.inl rfl)).1 ((select k).mpr (.inr rfl)).1 ne
  obtain ⟨off,on⟩ := marked both.1
  refine ⟨P,graph out,t,⟨?_,usedP,usedQ,rep,real,all⟩,.inl rfl⟩
  constructor
  · intro w m
    obtain ⟨v,h,eq⟩ := fits.hidden w m
    exact (perm eq t).trans (off _ h)
  · intro x own
    obtain ⟨j,l,same,member⟩ := fits.circle both.1 _ own
    have yes := ((select _).mpr (both.2 _ own)).2
    rw [yes]
    exact read_closing (on j) same x (member _ rfl)

theorem to_store {A : I → PredV Nat} {child : I → Record E} {table : I → List Arc}
    (ready : ∀ i, Holds p (child i) (table i))
    (fits : ∀ i, Insertable a i (child i) U (A i)) :
    Store p a U A (fun i => cells (child i)) (fun i => (child i).D) := by
  intro i s req
  obtain ⟨P,Q,z,h,_⟩ := resume (ready i) (fits i) req
  exact ⟨P,Q,z,h⟩

end Reach.Ribbons
