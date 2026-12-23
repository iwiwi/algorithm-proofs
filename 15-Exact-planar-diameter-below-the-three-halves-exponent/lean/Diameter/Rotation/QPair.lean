module

public import Diameter.Rotation.QCoTree

@[expose] public section

/- Adapted from the rotation-system library in
   Breaking the Two-Thirds Barrier for Online Dynamic Planar Distances
   (Apache License 2.0). Modified for Lean 4.37 and the module system.
   See NOTICE and LICENSE. -/

/-! Exact tree and cotree partition, from Euler and orbits only. -/
namespace Planar.QCircuit.Layout
open Planar.Target

variable {V D F : Type} {A : Layout V D} {face : D → F} {n h f : Nat}

theorem Tree.size (a : A.Tree) (I : Index V n) : ∃ xs : List D,
    xs.Nodup ∧ xs.length+2 = 2*n ∧ ∀ d, d ∈ xs ↔ a.on d := by
  classical
  let vs := I.list.erase a.root
  let ps := vs.map a.pick
  have ps1 : ps.Nodup := map_nodup (I.unique.erase _) (fun _ _ h => a.pick_inj h)
  have ps2 : (ps.map A.rev).Nodup := map_nodup ps1 (fun x y eq => by
    rw [←a.dual x,←a.dual y,eq])
  have up (d) : d ∈ ps ↔ a.Up d := by
    constructor
    · intro e
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp e
      exact a.up_pick (I.unique.mem_erase_iff.mp hx).1
    · rintro ⟨ne,eq⟩
      exact List.mem_map.mpr ⟨_,I.unique.mem_erase_iff.mpr ⟨ne,I.all _⟩,eq⟩
  refine ⟨ps ++ ps.map A.rev,?_,?_,?_⟩
  · apply List.nodup_append.mpr
    refine ⟨ps1,ps2,?_⟩
    intro d hd e he eq
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    subst d
    exact a.opposite ((up _).mp hx) ((up _).mp hd)
  · have len : vs.length+1 = n := by
      have pos := List.length_pos_of_mem (I.all a.root)
      unfold vs
      rw [List.length_erase_of_mem (I.all _),I.length]
      rw [I.length] at pos
      omega
    simp only [List.length_append,List.length_map,ps]
    omega
  · intro d
    rw [List.mem_append,up,Tree.on]
    have eq : d ∈ ps.map A.rev ↔ a.Up (A.rev d) := by
      constructor
      · intro h
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
        rw [a.dual]
        exact (up x).mp hx
      · intro h
        exact List.mem_map.mpr ⟨A.rev d,(up _).mpr h,a.dual d⟩
    rw [eq]

structure Pair (a : A.Tree) (b : (A.mirror face).Tree) : Prop where
  disjoint : ∀ d, a.on d → ¬ b.on d
  cover : ∀ d, a.on d ∨ b.on d

variable {a : A.Tree} {b : (A.mirror face).Tree}

theorem Pair.rest (pair : Pair a b) (d) : a.outside d ↔ b.on d :=
  ⟨fun ne => (pair.cover d).resolve_left ne,fun hb on => pair.disjoint _ on hb⟩

theorem Pair.other (pair : Pair a b) (d) : b.outside d ↔ a.on d :=
  ⟨fun ne => (pair.cover d).resolve_right ne,pair.disjoint _⟩

theorem pair (G : A.Sphere face n h f) (sub : b.Within a.outside) : Pair a b := by
  have dis : ∀ d, a.on d → ¬ b.on d := fun d x y => sub d y x
  obtain ⟨xs,u,ls,ma⟩ := a.size G.vertices
  obtain ⟨ys,v,lt,mb⟩ := b.size G.faces
  have nodup : (xs++ys).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨u,v,?_⟩
    rintro x hx y hy rfl
    exact dis x ((ma x).mp hx) ((mb x).mp hy)
  refine ⟨dis,fun d => ?_⟩
  by_cases hit : d ∈ xs ++ ys
  · rw [List.mem_append,ma,mb] at hit
    exact hit
  have too := le_subset (ys:=G.darts.list) (List.nodup_cons.mpr ⟨hit,nodup⟩)
    (fun {_} _ => G.darts.all _)
  rw [List.length_cons,List.length_append,G.darts.length] at too
  have := G.euler
  omega

theorem coTree (G : A.Sphere face n h f) (a : A.Tree) (root : F) :
    ∃ b : (A.mirror face).Tree, b.root = root ∧ Pair a b := by
  obtain ⟨b,r,sub,_⟩ := bfs G.toValid.mirror (a.co_span G.toValid G.darts) a.sym_out root
  exact ⟨b,r,pair G sub⟩

theorem seeds (G : A.Sphere face n h f) (root : V) (sink : F) :
    ∃ a : A.Tree, a.root = root ∧ a.Shallow (fun _ => True) ∧
      ∃ b : (A.mirror face).Tree, b.root = sink ∧ Pair a b := by
  obtain ⟨a,r,_,l⟩ := bfs G.toValid (full G.toValid) (fun _ => Iff.rfl) root
  exact ⟨a,r,l,coTree G a sink⟩

end Planar.QCircuit.Layout
