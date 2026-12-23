module

public import Diameter.Live

@[expose] public section

namespace Diameter.Opening

open Planar.QCircuit Growth

variable {X Y F : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {n h f k : Nat} {p : u.p.F} {o : Origin G} {r : Gallery u face n}

abbrev holes (u : Patch G) := u.p.G.faces.list.filter u.s.tag

theorem hole_iff (p : u.p.F) : p ∈ holes u ↔ u.p.region.hole p := by
  simp [holes,u.s.tagged,u.p.G.faces.all]

theorem hole_count (u : Patch G) : (holes u).length = u.p.holes := by
  classical
  have e : u.s.tag = fun x => decide (u.p.region.hole x) := by
    funext x
    exact Bool.eq_iff_iff.mpr (by simp [u.s.tagged])
  rw [holes,e]
  exact u.p.G.faces.len _

structure Packet (r : Gallery u face n) (o : Origin G) (k : Nat) where
  p : u.p.F
  live : u.p.region.hole p
  l : Panel r o p k

namespace Packet

variable (S : G.Sphere face n h f) (t : Packet r o k)

def make (S : G.Sphere face n h f) (r : Gallery u face n) (o : Origin G)
    (op : space n h f k) (p : {x // x ∈ holes u}) : Meter (Packet r o k) :=
  let l := Panel.build S r o p.val op
  ⟨⟨p.val,(hole_iff _).mp p.property,l.out⟩,l.work+2⟩

def all (S : G.Sphere face n h f) (r : Gallery u face n) (o : Origin G)
    (op : space n h f k) :=
  (Meter.batch (holes u).attach (make S r o op)).add (4*u.p.f+4)

theorem full (op : space n h f k) (b : u.p.region.hole p) :
    ∃ t ∈ (all S r o op).out, t.p = p := by
  let d : {x // x ∈ holes u} := ⟨p,(hole_iff _).mpr b⟩
  exact ⟨(make S r o op d).out,(Meter.batch_mem _).mpr ⟨d,List.mem_attach ..,rfl⟩,rfl⟩

theorem count (op : space n h f k) :
    (all S r o op).out.length = u.p.holes := by
  rw [all,Meter.add_out,Meter.batch_length,List.length_attach,hole_count]

theorem cost (op : space n h f k) {H : Nat} (big : n+h+f+1 ≤ H) :
    (all S r o op).work ≤ 4*u.p.f+4+(1+(2+(base k^48*H+2))*u.p.holes) := by
  have c : ∀ p ∈ (holes u).attach, (make S r o op p).work ≤ base k^48*H+2 :=
    fun p _ => Nat.add_le_add_right (Nat.le_trans (Panel.cost S op)
      (Panel.linear S _ big)) _
  have e := Meter.batch_cost c
  rw [List.length_attach,hole_count] at e
  exact Nat.add_le_add_left e _

def edges (t : Packet r o k) := Live.clique t.l

theorem bound : t.l.sites.b ≤ u.p.marks :=
  Nat.le_trans t.l.sites.bound (t.l.rim.marks t.live)

theorem size : t.edges.out.length ≤ u.p.marks*u.p.marks := by
  rw [edges,Live.size]
  exact Nat.mul_le_mul t.bound t.bound

def charge (b k : Nat) := 2+b*b+(1+(2+(Cofacial.price k+4))*(b*b))

theorem bill : t.edges.work ≤ charge u.p.marks k := by
  have le := Nat.mul_le_mul t.bound t.bound
  exact Nat.le_trans (Live.bill t.l) (Nat.add_le_add (Nat.add_le_add_left le _)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _))

end Packet

namespace Live

variable {ps : List (Packet r o k)} {x y : Live o u} {c : Int}

def covers (ps : List (Packet r o k)) :=
  ∀ p, u.p.region.hole p → ∃ t ∈ ps, t.p = p

def augment (ps : List (Packet r o k)) : Meter (List (Seeded.Edge (Live o u))) :=
  let a := Meter.gatherAll ps Packet.edges
  ⟨original o u ++ a.out,a.work+4*u.p.h+3⟩

theorem augment_iff (z : covers ps) :
    Seeded.net (augment ps).out x y c ↔ close o r.parts.ok (place x) (place y) c := by
  change _ ∈ original o u ++ (Meter.gatherAll ps Packet.edges).out ↔ _
  rw [List.mem_append,Meter.gatherAll_mem]
  refine or_congr mem ?_
  constructor
  · rintro ⟨t,_,q⟩
    obtain ⟨i,j,e,f,g⟩ := (mem_clique t.l).mp q
    exact ⟨t.p,i,j,t.live,e,f,g⟩
  rintro ⟨p,i,j,h,e,f,g⟩
  obtain ⟨t,m,rfl⟩ := z _ h
  exact ⟨t,m,(mem_clique t.l).mpr ⟨i,j,e,f,g⟩⟩

noncomputable def cap (u : Patch G) := u.p.h+(u.p.marks*u.p.marks)*u.p.holes

noncomputable def charge (u : Patch G) (k : Nat) :=
  1+(3+Packet.charge u.p.marks k+u.p.marks*u.p.marks)*u.p.holes+4*u.p.h+3

theorem bill_augment (q : ps.length = u.p.holes) :
    (augment ps).out.length ≤ cap u ∧ (augment ps).work ≤ charge u k := by
  have h := Meter.gatherAll_cost (xs:=ps) (f:=Packet.edges)
    (fun t _ => t.bill) (fun t _ => t.size)
  rw [q] at h
  constructor
  · change (original o u ++ _).length ≤ _
    rw [List.length_append]
    exact Nat.add_le_add (count o u) h.2
  exact Nat.add_le_add_right (Nat.add_le_add_right h.1 _) _

end Live
end Diameter.Opening
