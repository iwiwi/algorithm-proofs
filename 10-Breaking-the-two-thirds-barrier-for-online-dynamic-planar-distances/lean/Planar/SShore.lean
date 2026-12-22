module
public import Planar.SInventory
public import Planar.RAlert

@[expose] public section

noncomputable section
namespace Planar.SCPU
open Cell QCircuit QCircuit.Layout QPiece Credit QQuota RAlert
open scoped Classical

structure Shore where
  d : Deck
  z : Nat
  pos : 0 < z
  j : d.b.p.F
  hole : j ∈ d.b.a.holes

namespace Shore
variable (a : Shore)
abbrev V := a.d.V
abbrev R := a.d.Row
abbrev D := a.d.b.p.D
abbrev ix := a.d.rows.index
abbrev addr := a.d.atV
abbrev price := a.d.b.cost
abbrev m := a.d.b.p.rim a.j
abbrev line := a.d.b.a.line a.j
def h := a.z^6
def H := a.z^7
theorem positive : 0 < a.h := Nat.pow_pos a.pos
def g := Blocks.number a.m a.h
abbrev U := Fin a.g
def B := Blocks.build a.m a.h a.positive
abbrev left (u : a.U) := a.line.point (a.B.lo u)
abbrev right (u : a.U) := a.line.point (a.B.hi u)
def len (u : a.U) := a.B.hi u + 1 - a.B.lo u
def points (u : a.U) := (List.range (a.len u)).map (fun i => a.line.point (a.B.lo u+i))

variable (u : a.U) (v : a.V) (x : a.R)

theorem side (i : Nat) (ok : i < a.len u) : a.B.has u (a.B.lo u+i) := by
  unfold len at ok
  exact ⟨Nat.le_add_right ..,by omega⟩

theorem point_mem (i : Nat) (h : a.B.has u i) : a.line.point i ∈ a.points u :=
  List.mem_map.mpr ⟨i-a.B.lo u,List.mem_range.mpr (by unfold len;unfold Blocks.has at h;omega),
    congrArg _ (Nat.add_sub_of_le h.1)⟩

theorem points_iff : v ∈ a.points u ↔ ∃ i, a.B.has u i ∧ a.line.point i = v := by
  constructor
  · intro h;obtain ⟨i,t,rfl⟩ := List.mem_map.mp h
    exact ⟨_,a.side u i (List.mem_range.mp t),rfl⟩
  · rintro ⟨i,h,rfl⟩;exact a.point_mem u i h

theorem live : a.points u ≠ [] :=
  List.ne_nil_of_mem (a.point_mem u _ (a.B.at_lo u))

theorem active (k : v ∈ a.points u) : a.d.b.p.active v := by
  obtain ⟨i,h,rfl⟩ := (a.points_iff u v).mp k
  exact a.d.b.a.marked _ a.hole (a.B.valid h)

theorem plain (k : v ∈ a.points u) : a.d.plain v := a.d.port (a.active u v k)
theorem width : a.len u ≤ a.h := by
  have h : a.B.hi u+1 ≤ a.B.lo u+a.h := Blocks.size a.positive u
  unfold len;omega
theorem length : (a.points u).length = a.len u := by simp [points]

def label := a.d.ceiling + a.price (a.left u) v - a.price (a.right u) v
def keyAt (x : a.R) := a.label u (a.addr x)

theorem ceiling (s : a.V) : a.price s v ≤ a.d.ceiling := a.d.b.maxPrice _ a.d.bd _ _

theorem same_label (w : a.V) : a.label u v = a.label u w ↔
    name a.line a.B a.price u v = name a.line a.B a.price u w := by
  have := a.ceiling v (a.right u)
  have := a.ceiling w (a.right u)
  unfold label name Layout.key
  change _ ↔ (a.price (a.left u) v:Int) - a.price (a.right u) v =
    (a.price (a.left u) w:Int) - a.price (a.right u) w
  omega

noncomputable def join := a.d.b.meet (a.left u) (a.right u) v
theorem meeting : meet a.line a.B a.price u v (a.join u v) := a.d.b.meeting ..

noncomputable def sample := a.d.rows.delegate (a.keyAt u) x
noncomputable def site := a.join u (a.addr (a.sample u x))
theorem site_eq : a.site u x = a.join u (a.addr x) :=
  a.d.b.model.E.equal_meeting a.d.b.model.G a.d.b.model.c
    ((a.same_label u (a.addr (a.sample u x)) (a.addr x)).mp (a.d.rows.rep_eq (a.keyAt u) x))
    (a.meeting u _) (a.meeting u _)

def heavy := a.H < a.d.rows.load (a.keyAt u) x
noncomputable def sites := a.d.rows.large (a.keyAt u) a.H

theorem site_count : a.H * (a.sites u).length ≤ a.d.C.dimension :=
  Nat.le_trans (a.d.rows.large_bound ..) (Nat.le_of_eq a.d.dimension)

theorem in_sites (b : a.heavy u x) : a.sample u x ∈ a.sites u := a.d.rows.present_large _ _ x b

def via := a.d.good (a.points u) (a.site u x) (a.addr x)
def failed := ¬a.via u x
def covered := a.heavy u x ∧ a.via u x

theorem not_defect (y : a.V) :
    ¬defect a.line a.B a.price u v y ↔ a.d.good (a.points u) y v := by
  constructor
  · intro e s k
    obtain ⟨i,h,rfl⟩ := (a.points_iff u _).mp k
    exact Classical.byContradiction (fun bad => e ⟨i,h,bad⟩)
  · rintro good ⟨i,h,no⟩
    exact no (good _ (a.point_mem u _ h))

theorem nowhere : (Index.fin a.g).count (fun u => a.failed u x) ≤ 1 := by
  apply Nat.le_trans _ (RAlert.few a.d.b.model a.line a.B (a.addr x))
  apply Index.count_le
  intro t h
  refine ⟨_,a.meeting t _,?_⟩
  apply Classical.byContradiction
  intro ok
  apply h
  rw [via,site_eq]
  exact (a.not_defect t _ _).mp ok

abbrev Selection := a.U → a.R → Prop
abbrev Capped (P : a.Selection) := ∀ u, Cap a.ix (a.keyAt u) (P u) a.H
noncomputable def direct (P : a.Selection) (u : a.U) := fill a.ix (a.keyAt u) (P u) a.H
def blank : a.Selection := fun _ _ => False
noncomputable def massOf (P : a.Selection) := total (fun u => a.ix.count (P u)) (Index.fin a.g).list
theorem capped (P : a.Selection) : a.Capped (a.direct P) := fun _ => fill_cap _ _ _ _
theorem empty : a.Capped a.blank := fun u k => by
  have t : a.ix.count (fun x => a.blank u x ∧ a.keyAt u x = k) = 0 := by
    apply a.ix.zero;exact fun _ h => h.1
  rw [t];exact Nat.zero_le _
theorem first_limit (P : a.Selection) : a.massOf P ≤ a.d.rows.size*a.g := by
  unfold massOf
  conv => rhs;rw [←(Index.fin a.g).length]
  exact total_bound _ (fun u _ => Nat.le_trans (a.ix.count_le (Q:=fun _ => True)
    (fun _ _ => trivial)) (Nat.le_of_eq a.ix.everything))

theorem failures : a.massOf a.failed ≤ a.d.rows.size := by
  unfold massOf Index.count Index.mass
  rw [total_swap]
  have h : total (fun x => (Index.fin a.g).count (fun u => a.failed u x)) a.ix.list ≤
      1*a.ix.list.length := total_bound _ (fun x _ => a.nowhere x)
  rwa [a.ix.length,Nat.one_mul] at h

def need (p : a.R → Prop) (x : a.R) := ¬p x ∧ ¬a.covered u x

theorem required (P : a.Selection) (b : a.need u (P u) x) :
    (a.direct P u x ∧ ¬P u x) ∨ a.failed u x := by
  by_cases r : a.heavy u x
  · exact .inr fun h => b.2 ⟨r,h⟩
  · exact .inl ⟨all_small _ _ _ (Nat.le_of_not_lt r),b.1⟩

end Shore
end Planar.SCPU
