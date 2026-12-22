module
public import Reach.Components

@[expose] public section

/-! Forest cut budgets restrict to any live piece in an independent
rotation system. Heights, payloads, and query costs are all measured
against the same global vertex count. -/
namespace Reach.Patch
open Flux Thirds Tape Archive Model Cost
variable {V E F Y J B : Type} {p : Ends V E} {q : Ends Y J}
    {i : Y → V} {j : J → E} {s : State F E} {w n : Nat}

namespace Piece
variable (z : Piece p s q i j)
include z

theorem crossed (a : Signal Y) (b : Signal V) (f : J) (tag : ∀ y, b (i y) = a y) :
    Boundary.cut p b (j f) ↔ Boundary.cut q a f := by simp [Boundary.cut,z.ends,relabel,tag]

theorem width (m : Managed p w s) : Width q (localTree s j) (max 3 (2*w+s.additions)) := by
  intro a h
  obtain ⟨b,g,k⟩ := extend_bits z.vertices a
  have few : Budget (fun e => s.tree e ∧ Boundary.cut p b e) 2 := by
    obtain ⟨l,le,list⟩ := h
    refine ⟨l.map j,by simpa using le,?_⟩
    rintro e ⟨t,c⟩
    have touch : ∃ y, meets p e (i y) := by
      by_cases f : b (p e).1 = true
      · obtain ⟨y,v⟩ := k _ f
        exact ⟨y,.inl v⟩
      · have g' : b (p e).2 = true := by
          unfold Boundary.cut at c; cases a : b (p e).1 <;> cases v : b (p e).2 <;> simp_all
        obtain ⟨y,v⟩ := k _ g'
        exact ⟨y,.inr v⟩
    obtain ⟨y,v⟩ := touch
    obtain ⟨f,rfl⟩ := z.closed _ t _ v
    exact List.mem_map.mpr ⟨f,list _ ⟨t,(z.crossed _ _ _ g).mp c⟩,rfl⟩
  apply pull z.labels ((m.width b 2 few).sub (Nat.le_max_right 3 _)
    (fun _ u => u))
  exact fun e c => ⟨z.live e,(z.crossed _ _ _ g).mpr c⟩

variable [DecidableEq Y] [DecidableEq J] [DecidableEq B]
    {d : Ends B J} {r : Dart J → Dart J} {U : List Y} {L : List J} {D : List B}

theorem index (m : Managed p w s) (map : Sphere q d L U D) (o : Orders q d r)
    (ne : simpleEnds q) (all : ∀ e, e ∈ L) (sub : Cubic q L) :
    ∃ H, H ≤ 6*U.length.log2 ∧ ∀ dir,
      Certified q d r U L dir (max 3 (2*w+s.additions)) H := by
  have data : Centre.Data q (localTree s j) U L :=
    ⟨map.vertices,map.labels,fun _ _ => all _,sub,z.acyclic m⟩
  have cover := z.spans m
  have span := span_extend map.connected (fun e _ => cover e)
  obtain ⟨H,h,u⟩ := Centre.hierarchy data span
  exact ⟨H,u,fun dir => certify map o ne all sub cover h (Nat.le_max_left _ _) (z.width m) dir⟩

omit z in
def ReadyAt (q : Ends Y J) (d : Ends B J) (r : Dart J → Dart J) (U : List Y)
    (L : List J) (dir : Signal (Dart J)) (n : Nat) :=
  ∃ (W : Nat) (R : Panel (Pins q U L) (Thirds.side d) (rot r) (rails L))
    (h : Archive (atEdge (Pins q U L) (enable dir)) (range U L) W R),
    W ≤ 13*radius n ∧ h.height ≤ 6*n.log2 ∧
    h.nodes + 1 = 2*U.length ∧ bound n 1 1 5042100 3 h.payload ∧
    ∀ x y,
      let a := source (Pins q U L) (enable dir)
      bound n 1 2 2400000000 4 (h.service a (Ref U L x) (Ref U L y)) ∧
      (h.evaluate a (Ref U L x) (Ref U L y) = true ↔ Path (graphOf q dir) x y)

theorem report (m : Managed p w s) (map : Sphere q d L U D) (o : Orders q d r)
    (ne : simpleEnds q) (all : ∀ e, e ∈ L) (sub : Cubic q L)
    (size : U.length ≤ n) (small : w ≤ 1 + 4*radius n) (fresh : s.additions ≤ radius n)
    (dir : Signal (Dart J)) : ReadyAt q d r U L dir n := by
  obtain ⟨H,k,f⟩ := z.index m map o ne all sub
  obtain ⟨R,h,eq,nodes,storage,solve⟩ := f dir
  have high := Nat.le_trans k (Nat.mul_le_mul_left _ (Contours.lg_mono size))
  have edges := Nat.le_trans (counts map sub).1 (Nat.mul_le_mul_left _ size)
  have cap : max 3 (2*w+s.additions) ≤ 13*radius n := by have := radius_pos n; omega
  exact ⟨_,R,h,cap,Nat.le_trans (Nat.le_of_eq eq) high,nodes,
    bound_down (space_linear high cap edges) storage,fun x y =>
      ⟨bound_down (service_root high cap) (solve x y).1,(solve x y).2⟩⟩

end Piece
end Reach.Patch
