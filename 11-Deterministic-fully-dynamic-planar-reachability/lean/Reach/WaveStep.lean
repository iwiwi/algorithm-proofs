module
public import Reach.WaveSources

@[expose] public section

/-! The implementation precomputes the adjacency table once. Each visit reads a dictionary mark before branching on whether to enqueue neighbors. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
open Wave
variable [Store X] {E : I → Arcs} {u : I → Queue X} {L : I → Seeds X}

theorem Quick.send {r : I → List Nat} {w : I → X} (h : Quick Γ r) (z : Quick Γ w) :
    Makes Γ (fun i => Wave.send (r i) (w i)) (fun i => (r i).length) :=
  h.map (m:=fun i a => (a,w i)) (fun _ _ _ q _ t => t.pair (q.get z))

theorem Quick.wave_step (d : Quick Γ (fun i => Alg.group (E i))) (q : Quick Γ u) :
    Makes Γ (fun i => pop (E i) (u i)) (fun i => fee (E i) (u i)) := by
  apply q.second.listCases
  · intro J Δ π w k
    exact ((w.get q).congr (by intro j; rw [pop,k])).cost _
  intro J Δ π x r w eq v k
  have e (j) : pop (E (π j)) (u (π j)) = offer (Alg.group (E (π j))) (u (π j)).1 (x j) (r j) :=
    by rw [pop,eq]
  have t := w.get q.first
  have b := (t.get v.first).isSome
  apply b.test
  · exact ((t.pair k).on _ |>.congr (fun j => by rw [e,offer,ite_eq_left j.property])).cost _
  let P := fun j => ((u (π j)).1.get (x j).1).isSome = false
  have g := ((w.get d).bucket v.first).on P
  have z := (g.send (v.second.on P)).join (g:=fun j => Wave.send ((Alg.group (E (π j.val))).bucket
      (x j.val).1) (x j.val).2 ++ r j.val) (by
    intro K Ω ρ p a
    exact (a.append (p.get (k.on P))).relax (by intro j; simp [Wave.send]))
  have t' := ((t.save v).on P).cost (fun j => ((Alg.group (E (π j.val))).bucket (x j.val).1).length)
  apply ((t'.pair z).congr (g:=fun j => pop (E (π j.val)) (u (π j.val))) (by
    intro j; rw [e,offer,ite_eq_right (Bool.eq_false_iff.mp j.property)])).relax
  intro j
  rw [fee,eq]
  simp [show ((u (π j.val)).1.get (x j.val).1).isSome = false from j.property]

theorem Wave.valid_step {E : Arcs} {q : Queue X} {B : Nat} (l : 1 < B)
    (h : valid B (put E)) (k : valid B (put q)) : valid B (put (pop E q)) := by
  obtain ⟨T,_|⟨z,r⟩⟩ := q
  · exact k
  have ht : valid B (put T) := k.1
  have hz : valid B (put z) := k.2.2.1
  have hr : valid B (put r) := k.2.2.2
  change valid B (put (offer (group E) T z r))
  unfold offer
  split
  · exact ⟨ht,hr⟩
  refine ⟨Tree.copies_save l ht hz,(valid_list l).mpr ?_⟩
  intro a ha
  rcases List.mem_append.mp ha with ha|ha
  · obtain ⟨u,m,rfl⟩ := List.mem_map.mp ha
    exact ⟨((valid_list l).mp h _ (bucket_mem.mp m)).2,hz.2⟩
  exact (valid_list l).mp hr a ha


end Reach.Alg
