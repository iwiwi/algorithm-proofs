module
public import Reach.SimpleCount

@[expose] public section

/-! Reduction from general-degree connected simple maps. The
isolated component uses its original vertex directly. -/
namespace Reach.Ports
open Flux Tape Thirds
variable {V E F : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
    {L : List E} {U : List V} {W : List F} {n : Nat} {G : Rel V}

structure Subcubic (G : Rel V) (n : Nat) : Type 1 where
  X : Type
  Y : Type
  J : Type
  [vert : DecidableEq X]
  [face : DecidableEq Y]
  [edge : DecidableEq J]
  q : Ends X J
  c : Ends Y J
  s : Dart J → Dart J
  vs : List X
  fs : List Y
  es : List J
  dir : Signal (Dart J)
  rep : V → X
  home : X → V
  map : Sphere q c es vs fs
  order : Orders q c s
  proper : simpleEnds q
  all : ∀ e, e ∈ es
  sub : Cubic q es
  small : vs.length ≤ 6*n
  cert : Expansion G (graphOf q dir) rep home

attribute [instance] Subcubic.vert Subcubic.face Subcubic.edge

variable [DecidableEq V] [DecidableEq F] [DecidableEq E]

theorem Frame.reduce (f : Frame V F E) (s : Simple f.p) (m : Sphere f.p f.d L U W)
    (all : ∀ e, e ∈ L) (root : Nonempty E) (b : Signal (Dart E)) :
    Nonempty (Subcubic (graphOf f.p b) U.length) := by
  classical
  obtain ⟨i,u⟩ := f.representative m.connected root
  have small : (allDarts L).length ≤ 6*U.length := by
    rw [all_length]; have := planar_size s f.order m all; omega
  exact ⟨⟨Dart E,f.Face,f.Edge,f.ends,f.side,f.rot,allDarts L,f.faces U W,f.labels L,
    f.dir b,i,site f.p,f.sphere m all root,f.orders,f.loopless,f.labels_all all,
    f.cubic m.labels,small,f.expand b u⟩⟩

theorem reduce (s : Simple p) (o : Orders p d r) (m : Sphere p d L U W)
    (all : ∀ e, e ∈ L) (b : Signal (Dart E)) :
    Nonempty (Subcubic (graphOf p b) U.length) := by
  by_cases h : Nonempty E
  · obtain ⟨f,rfl,rfl,rfl⟩ := frame o all
    exact f.reduce s m all h b
  have empty : L = [] := List.eq_nil_iff_forall_not_mem.mpr (fun x _ => False.elim (h ⟨x⟩))
  subst L
  have e : Expansion (graphOf p b) (graphOf p b) id id :=
    ⟨fun _ => rfl, fun _ _ z _ => .edge z, fun _ _ z => .edge z⟩
  exact ⟨⟨V,F,E,p,d,r,U,W,[],b,id,id,m,o,fun x => False.elim (h ⟨x⟩),all,
    fun _ => Nat.zero_le _,by omega,e⟩⟩

end Reach.Ports
