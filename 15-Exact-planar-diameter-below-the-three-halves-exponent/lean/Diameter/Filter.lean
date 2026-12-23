module

public import Diameter.FreezePass
public import Diameter.Gather

@[expose] public section

namespace Diameter.Multiple

open Planar.QCircuit PathOrder Climb Meter

variable {V D F : Type} {A : Layout V D} {face : D → F}
  {w : D → Int} {order ord : D → Nat} {P : Paths A w order} {I : Instance V D}
  {n h f m l r i k : Nat} {L : A.Listing face m} {K : V → Nat}
  {x y : V} {T : Table V D} {e g : Arc V D} {p : Slot V D}

def short (e : Arc V D) (q : Option (Slot V D)) :=
  match q.bind Slot.stem with
  | some t => e.extend t
  | none => e

theorem short_head (e : Arc V D) (q : Option (Slot V D)) :
    (short e q).head = e.head := by unfold short; split <;> rfl

theorem short_last (e : Arc V D) (q : Option (Slot V D)) :
    (short e q).last = e.last := by unfold short; split <;> rfl

def still (K : V → Nat) (T : Table V D) (x : V) : Meter (Option V) :=
  let u := see K T x
  ⟨match u.out with
    | some p => if p.stem.isSome then none else some x
    | none => none,u.work+2⟩

theorem still_iff : (still K T x).out = some y ↔ x = y ∧ Open K T x := by
  cases eq : (see K T x).out with
  | none => simp [still,eq,Open]
  | some p =>
    cases t : p.stem <;> simp [still,eq,t,Open]

theorem Recorded.get (ok : Recorded P L l r K T I.nodes)
    (hit : (see K T x).out = some p) : Correct P L l r x p ∧ Ends K T p := by
  obtain ⟨u,h,c,d⟩ := ok.stored x (ok.mem hit)
  rw [h] at hit
  cases hit
  exact ⟨c,d⟩

theorem Recorded.short (ok : Recorded P L l r K T I.nodes)
    (lo : l ≤ i) (hi : i ≤ r) (u : e ∈ I.arcs) (q : Slice P I L l r) :
    ValidArc P (L.point i) (short e (see K T e.tail).out) := by
  have good := (q.live i lo hi).good _ u
  unfold Multiple.short
  split
  next a h =>
    obtain ⟨p,hp,t⟩ := Option.bind_eq_some_iff.mp h
    exact good.extend ((ok.get hp).1.chosen _ t i lo hi)
  exact good

variable [DecidableEq D]

instance (ord : D → Nat) (u v e : D) : Decidable (Keep ord u v e) := by
  unfold Keep; infer_instance

def send (K : V → Nat) (ord : D → Nat) (T : Table V D) (e : Arc V D) :
    Meter (Option (Arc V D)) :=
  let head := see K T e.head
  let tail := see K T e.tail
  ⟨match head.out with
    | some p => if p.stem.isSome then none
      else if Keep ord p.left p.right e.last then some (short e tail.out) else none
    | none => none,head.work+tail.work+6⟩

def reduce (K : V → Nat) (ord : D → Nat) (I : Instance V D) (T : Table V D) :
    Meter (Instance V D) :=
  let nodes := gather (still K T) I.nodes
  let arcs := gather (send K ord T) I.arcs
  ⟨⟨nodes.out,arcs.out⟩,nodes.work+arcs.work+1⟩

theorem send_iff : (send K ord T e).out = some g ↔
    ∃ p, (see K T e.head).out = some p ∧ p.stem = none ∧ Keep ord p.left p.right e.last ∧
      g = short e (see K T e.tail).out := by
  cases eq : (see K T e.head).out with
  | none => simp [send,eq]
  | some p =>
    cases h : p.stem
    · by_cases b : Keep ord p.left p.right e.last <;> simp [send,eq,h,b,eq_comm]
    · simp [send,eq,h]

theorem retain : x ∈ (reduce K ord I T).out.nodes ↔ x ∈ I.nodes ∧ Open K T x := by
  simp only [reduce,gather_mem,still_iff]
  exact ⟨by rintro ⟨u,m,rfl,p⟩; exact ⟨m,p⟩,fun h => ⟨x,h.1,rfl,h.2⟩⟩

theorem reduce_cost (key : Keys K k) (ord : D → Nat) (I : Instance V D) (T : Table V D) :
    (reduce K ord I T).work ≤ 3+I.nodes.length*(k+5)+I.arcs.length*(2*k+10) := by
  have a := gather_cost (xs:=I.nodes) (f:=still K T) (k:=k+3) (by
    intro x _
    exact Nat.add_le_add_right (T.key_cost (key.size x)) 2)
  have b := gather_cost (xs:=I.arcs) (f:=send K ord T) (k:=2*k+8) (by
    intro e _
    have := T.key_cost (key.size e.head)
    have := T.key_cost (key.size e.tail)
    simp only [send,see]
    omega)
  rw [show k+3+2 = k+5 by omega] at a
  rw [show 2*k+8+2 = 2*k+10 by omega] at b
  dsimp only [reduce]
  omega

theorem sent : g ∈ (reduce K ord I T).out.arcs ↔
    ∃ e ∈ I.arcs, (send K ord T e).out = some g := gather_mem

theorem send_props (s : (send K ord T e).out = some g) :
    g.head = e.head ∧ g.last = e.last := by
  obtain ⟨u,_,_,_,rfl⟩ := send_iff.mp s
  exact ⟨short_head ..,short_last ..⟩

theorem Simple.reduce (ok : Simple (A:=A) I) (K : V → Nat) (ord : D → Nat) (T : Table V D) :
    Simple (A:=A) (reduce K ord I T).out := by
  constructor
  · have sub := gather_sub (xs:=I.nodes) (f:=still K T) (u:=id) (v:=id)
      (fun _ _ _ h => (still_iff.mp h).1.symm)
    simp only [List.map_id] at sub
    exact ok.distinct.sublist sub
  · exact ok.unique.sublist (gather_sub (fun _ _ _ h => (send_props h).2))
  · intro a m
    obtain ⟨e,mem,s⟩ := sent.mp m
    obtain ⟨p,hit,hp,_,_⟩ := send_iff.mp s
    rw [(send_props s).1]
    exact retain.mpr ⟨ok.here _ mem,p,hit,hp⟩
  intro a m
  obtain ⟨e,mem,s⟩ := sent.mp m
  rw [(send_props s).1,(send_props s).2,ok.original _ mem]

end Diameter.Multiple
