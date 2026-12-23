module

public import Diameter.Price.Subgraph
public import Diameter.CycleOrder

@[expose] public section

/-!
# Enumerating every marked face in successor order
-/

namespace Diameter.Price

open Planar.QCircuit Planar.Credit Meter

open Multiple Seeded

variable {X Y : Type} {G : Layout X Y} {n k : Nat} {I : Index X n}
  {u v : Patch G} {w : Y → Int} {x y : X} {c : Int}

open Planar.QFace

variable {p : u.p.F} {d : u.p.D}

def faceDarts (u : Patch G) (p : u.p.F) :=
  u.p.G.darts.list.filter fun d => decide (u.p.G.faces.key (u.p.face d) = u.p.G.faces.key p)

theorem face_mem : d ∈ faceDarts u p ↔ u.p.face d = p := by
  simp [faceDarts,u.p.G.darts.all,show ∀ a b, u.p.G.faces.key a = u.p.G.faces.key b ↔ a = b
    from fun _ _ => ⟨u.p.G.faces.inj,congrArg _⟩]

theorem face_size (u : Patch G) (p : u.p.F) :
    (faceDarts u p).length = u.p.G.darts.count (fun d => u.p.face d = p) := by
  classical
  have e : (fun d => decide (u.p.G.faces.key (u.p.face d) = u.p.G.faces.key p)) =
      fun d => decide (u.p.face d = p) := by
    funext d
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨u.p.G.faces.inj,congrArg _⟩
  rw [faceDarts,e]
  exact u.p.G.darts.len _

def anchor (u : Patch G) (p : u.p.F) := (faceDarts u p).headD u.s.start

theorem begins (u : Patch G) (p : u.p.F) : u.p.face (anchor u p) = p := by
  obtain ⟨d,h⟩ := u.p.G.regions.full p
  have m := face_mem.mpr h
  apply face_mem.mp
  unfold anchor
  cases e : faceDarts u p with
  | nil => exact False.elim (List.not_mem_nil (e ▸ m))
  | cons => simp

theorem initial (u : Patch G) (p : u.p.F) {i : Nat} (small : i < (faceDarts u p).length) :
    offset u.p.A.next (anchor u p) (visit u.p.A.next (anchor u p) i) = i := by
  rw [face_size] at small
  have h : ∃ d, u.p.face d = p ∧ i ≤ offset u.p.A.next (anchor u p) d := by
    apply Classical.byContradiction
    intro q
    let ys := (List.range i).map (visit u.p.A.next (anchor u p))
    have t : u.p.G.darts.count (fun d => u.p.face d = p) ≤ ys.length := by
      apply Index.cover
      intro d m
      have b := (u.p.G.regions.iff ..).mp ((begins u p).trans m.symm)
      have lt : offset u.p.A.next (anchor u p) d < i :=
        Nat.lt_of_not_ge fun e => q ⟨d,m,e⟩
      exact List.mem_map.mpr ⟨_,List.mem_range.mpr lt,(offset_ok b).1⟩
    simp only [ys,List.length_map,List.length_range] at t
    omega
  obtain ⟨d,h,t⟩ := h
  exact offset_fixed ((u.p.G.regions.iff ..).mp ((begins u p).trans h.symm)) t

/-- A proof witness for the facial nonalternation theorem. -/
def listing (u : Patch G) (p : u.p.F) :
    u.p.A.Listing u.p.face (faceDarts u p).length :=
  ⟨anchor u p,visit u.p.A.next (anchor u p),
   fun _ _ => (u.p.G.regions.iff ..).mpr (follows ..),
   fun i j h e => by rw [initial u p (Nat.lt_trans h e),initial u p e];exact h⟩

def rim (u : Patch G) (p : u.p.F) : Meter (List X) :=
  let ds := faceDarts u p
  let js := CycleOrder.path u.p.A.next ds.length (ds.headD u.s.start)
  ⟨js.map (fun d => u.point (u.p.A.vertex d)),8*u.p.h+5⟩

theorem rim_order (u : Patch G) (p : u.p.F) :
    (rim u p).out = List.ofFn (fun i : Fin (faceDarts u p).length =>
      u.point ((listing u p).point i.val)) := by
  simp only [rim,CycleOrder.path_eq,List.map_ofFn]
  rfl

theorem rim_mem : x ∈ (rim u p).out ↔
    ∃ d, u.p.face d = p ∧ u.point (u.p.A.vertex d) = x := by
  rw [rim_order,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,((listing u p).same i i.isLt).symm.trans (begins u p),rfl⟩
  rintro ⟨d,h,rfl⟩
  have eq := (begins u p).trans h.symm
  have lt := CycleRanks.short u.p.G.darts u.p.G.regions eq
  rw [h,←face_size] at lt
  refine ⟨⟨_,lt⟩,?_⟩
  change u.point (u.p.A.vertex (visit u.p.A.next _ _)) = _
  rw [(offset_ok ((u.p.G.regions.iff ..).mp eq)).1]

theorem rim_bound (h : u.p.region.hole p) : (rim u p).out.length ≤ u.p.marks := by
  rw [rim_order,List.length_ofFn,face_size]
  apply Index.mono
  intro d e
  rwa [Layout.Region.port,e]

def holes (u : Patch G) := u.p.G.faces.list.filter u.s.tag

def rims (u : Patch G) : Meter (List (List X)) :=
  let r := batch (holes u) (rim u)
  ⟨[u.point (u.p.A.vertex u.s.start)]::r.out,4*u.p.h+4+r.work⟩

def ports (u : Patch G) :=
  u.p.A.vertex u.s.start::(u.p.G.darts.list.filter u.s.port).map u.p.A.vertex

theorem holes_mem : p ∈ holes u ↔ u.p.region.hole p := by
  simp [holes,u.s.tagged,u.p.G.faces.all]

theorem holes_length (u : Patch G) : (holes u).length = u.p.holes := by
  classical
  have e : u.s.tag = fun p => decide (u.p.region.hole p) := by
    funext p
    exact Bool.eq_iff_iff.mpr (by simp [u.s.tagged])
  rw [holes,e]
  exact u.p.G.faces.len _

theorem ports_length (u : Patch G) : (ports u).length = u.p.marks+1 := by
  rw [ports,List.length_cons,List.length_map]
  exact congrArg Nat.succ u.measure

theorem ports_mem : x ∈ (ports u).map u.point ↔
    x = u.point (u.p.A.vertex u.s.start) ∨ u.marked x := by
  simp only [ports,List.map_cons,List.mem_cons,List.map_map,List.mem_map,List.mem_filter,
    u.p.G.darts.all,true_and,u.s.marked,Function.comp_apply,Patch.marked,u.sits.head]

theorem rims_cover : x ∈ (ports u).map u.point ↔ ∃ xs ∈ (rims u).out, x ∈ xs := by
  rw [ports_mem]
  constructor
  · rintro (rfl|⟨d,h,rfl⟩)
    · exact ⟨_,List.mem_cons_self ..,List.mem_singleton_self _⟩
    exact ⟨_,List.mem_cons_of_mem _ ((batch_mem _).mpr ⟨_,holes_mem.mpr h,rfl⟩),
      rim_mem.mpr ⟨d,rfl,u.sits.head d⟩⟩
  rintro ⟨xs,m,h⟩
  rcases List.mem_cons.mp m with rfl|z
  · exact .inl (List.mem_singleton.mp h)
  obtain ⟨p,hp,rfl⟩ := (batch_mem _).mp z
  obtain ⟨d,rfl,rfl⟩ := rim_mem.mp h
  exact .inr ⟨d,holes_mem.mp hp,(u.sits.head d).symm⟩

theorem rims_length (u : Patch G) : (rims u).out.length = u.p.holes+1 := by
  simp only [rims,List.length_cons,batch_length,holes_length]

theorem rim_small {xs : List X} (h : xs ∈ (rims u).out) :
    xs.length ≤ u.p.marks+1 := by
  rcases List.mem_cons.mp h with rfl|m
  · simp
  obtain ⟨p,hp,rfl⟩ := (batch_mem _).mp m
  exact Nat.le_succ_of_le (rim_bound (holes_mem.mp hp))

def rimFee (h l : Nat) := 4*h+4+(1+(2+(8*h+5))*l)

theorem rims_cost (u : Patch G) : (rims u).work ≤ rimFee u.p.h u.p.holes := by
  rw [←holes_length,rims]
  exact Nat.add_le_add_left (batch_cost (xs:=holes u) (f:=rim u) (p:=8*u.p.h+5) (fun _ _ => Nat.le_refl _)) _

end Diameter.Price
