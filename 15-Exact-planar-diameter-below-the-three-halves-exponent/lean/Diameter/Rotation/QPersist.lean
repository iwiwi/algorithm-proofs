module

public import Diameter.Rotation.QChild

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

namespace Planar.QCircuit.Layout.Region
open Planar.Target Ray

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f : Nat}
  (R : A.Region face) {P : R.Tile → Prop}
  (G : A.Sphere face n h f) (w : (R.fan.mirror R.tile).Bond P)

theorem untouched (x : (R.side w).Vertex) (no : ¬(R.child G w).mark x)
    (d) (atx : A.vertex d = x.val) : R.Interior P (face d) := by
  let S e := A.vertex e = x.val ∧ R.keep P e
  have inside : ∀ e, S e → R.Interior P (face e) := by
    rintro e ⟨eq,hit⟩
    have free : ¬(R.child G w).port ⟨e,hit⟩ :=
      fun p => no ⟨⟨e,hit⟩,Subtype.ext eq,p⟩
    rw [R.child_port] at free
    exact (R.inside _ _).mpr ⟨fun p => free (.inl p),
      Classical.byContradiction fun h => free (.inr h)⟩
  let rev e := A.rev (R.pre e)
  have inv : Inverse A.rot rev := by
    constructor
    · intro e
      have f := R.inv.left (A.rev e)
      rw [next,R.ok.dual] at f
      unfold rev
      rw [f,R.ok.dual]
    · exact R.inv.right
  have back : ∀ e, S e → S (rev e) := by
    intro e h
    have t : A.vertex (rev e) = A.vertex e := by
      have := R.ok.stars.fixed (rev e)
      rw [inv.right] at this
      exact this.symm
    exact ⟨t.trans h.1,(R.symmetric _ _).mp (.inl ((inside _ h).2 _ (R.pre_same _)))⟩
  obtain ⟨u,p,eq⟩ := x.property
  have v := ((inv.reverse R.ok.stars).iff _ _).mp (eq.trans atx.symm)
  exact inside d (Along.transport S back v ⟨eq,p⟩)

theorem persists (x : (R.side w).Vertex) :
    (R.child G w).mark x ↔ R.mark x.val ∨ A.Active (R.keep (Neg P)) x.val := by
  refine ⟨R.child_in G w x,fun hit => ?_⟩
  apply Classical.byContradiction
  intro no
  have good := R.untouched G w x no
  rcases hit with ⟨d,eq,p⟩|⟨d,q,eq⟩
  · exact (good d eq).1 p
  · rcases q with left|right
    · exact left ((good _ eq).2 _ rfl)
    · exact right ((good _ ((R.ok.stars.fixed d).trans eq)).2 _ (across R.ok d).symm)

def Shared (P : R.Tile → Prop) (x : V) :=
  A.Active (R.keep P) x ∧ A.Active (R.keep (Neg P)) x

theorem active_ray {x} (h : A.Active (R.keep P) x) :
    ∃ r, R.node r = .inl x ∧ P (R.tile r) := by
  obtain ⟨d,g,rfl⟩ := h
  rcases g with yes|yes
  · exact ⟨edge d,rfl,yes⟩
  · have eq : R.node (R.fan.next (edge (A.rev d))) = .inl (A.vertex d) := by
      have := next_vertex R.valid (edge (A.rev d))
      simpa only [fan,End,reverse,node,R.ok.dual] using this
    exact ⟨_,eq,Eq.mpr (congrArg P (R.fixed _)) yes⟩

theorem crossing {x} (h : R.Shared P x) :
    ∃ d, R.node d = .inl x ∧ R.fan.Cross R.tile P d := by
  obtain ⟨d,a,hp⟩ := R.active_ray h.1
  obtain ⟨e,b,hn⟩ := R.active_ray h.2
  apply Classical.byContradiction
  intro no
  let L v := R.node v = .inl x ∧ P (R.tile v)
  have step : ∀ u, L u → L (R.turn u) := by
    rintro u ⟨m,v⟩
    refine ⟨(R.stars.fixed _).trans m,?_⟩
    have t : P (R.tile u) = P (R.tile (R.fan.rev u)) :=
      Classical.byContradiction fun ne => no ⟨u,m,ne⟩
    have eq : R.tile (R.turn u) = R.tile (R.fan.rev u) := across R.valid u
    rw [eq]
    exact Eq.mp t v
  exact hn (Along.transport L step ((R.stars.iff _ _).mp (a.trans b.symm)) ⟨a,hp⟩).2

theorem shared_count (G : A.Sphere face n h f) (P : R.Tile → Prop) :
    G.vertices.count (R.Shared P) ≤ (R.rays G).count (R.fan.Cross R.tile P) := by
  let J := R.rays G
  have choice (x : {x // R.Shared P x}) :
      ∃ d, R.node d = .inl x.val ∧ R.fan.Cross R.tile P d := R.crossing x.property
  let p x := (choice x).choose
  have one : ∀ x y, p x = p y → x = y := by
    intro x y eq
    have e := (choice x).choose_spec.1.symm.trans
      ((congrArg R.node eq).trans (choice y).choose_spec.1)
    exact Subtype.ext (Sum.inl.inj e)
  let I := G.vertices.subtype (R.Shared P)
  have le := le_subset (ys:=J.select (R.fan.Cross R.tile P))
    (map_nodup I.unique one) (by
      intro d hit
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hit
      exact (J.mem _ _).mpr (choice x).choose_spec.2)
  rw [List.length_map,I.length,J.len] at le
  exact le

end Planar.QCircuit.Layout.Region
