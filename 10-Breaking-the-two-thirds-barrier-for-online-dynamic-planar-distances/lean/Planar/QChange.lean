module
public import Planar.QClass

@[expose] public section

namespace Planar.QCircuit.Layout
open Planar.Target
open scoped Classical

variable {V D F : Type} {n f h m : Nat} {A : Layout V D} {face : D → F}
  {w w' : D → Nat} {δ δ' : V → V → Nat} {s x y v t : V} {d e : D}
  {i j k l : Nat}

theorem jump_ext (ok : A.Valid face) {p q : D → Int} (a : A.jump p = A.jump q)
    (b : A.acrossEdge p = A.acrossEdge q) (r : p d = q d) : p = q := by
  let U u := ∀ i, A.vertex i = u → p i = q i
  have edge (i) (h : p i = q i) : p (A.rev i) = q (A.rev i) := by
    have k := congrFun b i
    unfold acrossEdge at k
    omega
  have all (i) (h : p i = q i) : U (A.vertex i) := by
    intro j t
    apply Along.transport (fun e => p e = q e) _ ((ok.stars.iff _ _).mp t.symm) h
    intro e h
    have z := edge e h
    have w := congrFun a (A.rev e)
    rw [jump,jump,next,ok.dual] at w
    omega
  have step (e) (h : U (A.vertex e)) : U (A.vertex (A.rev e)) := all _ (edge _ (h _ rfl))
  exact funext (fun e => ok.link U step _ _ (all d r) e rfl)

namespace Distances
variable (E : A.Distances w δ) (B : A.Distances w' δ') (up : ∀ e, w e ≤ w' e)
include E B up

theorem increase (x z : V) : δ x z ≤ δ' x z := by
  obtain ⟨_,l,p⟩ := (B x z).1.mono up
  exact Nat.le_trans ((E x z).2 _ p) l

theorem old_use (unchanged : δ s v = δ' s v) (u : A.Uses w' δ' v d s) :
    A.Uses w δ v d s ∧ w d = w' d := by
  have t := E.triangle s (A.vertex d) v
  have h := E.forward d v
  have p := E.increase B up s (A.vertex d)
  have q := E.increase B up (A.End d) v
  have r := up d
  unfold Uses at u ⊢
  omega

theorem keep (stable : ∀ d, A.Uses w δ v d s → w d = w' d) : δ s v = δ' s v := by
  apply Nat.le_antisymm (E.increase B up s v)
  apply Nat.le_of_not_gt
  intro lost
  let P u := Via δ v s u ∧ δ u v < δ' u v
  have h : ∀ d, A.StepTo w δ v d → P (A.vertex d) → P (A.End d) := by
    rintro d step ⟨p,q⟩
    have uses := (E.uses s v d).mpr ⟨step,p⟩
    have eq := stable d uses
    have t := B.forward d v
    refine ⟨(E.prefix_step uses).2,?_⟩
    unfold StepTo at step
    omega
  have st : P s := ⟨by simp [Via,E.zero],lost⟩
  have e := (E.path (P:=P) (z:=v) h st).2.1.2
  rw [B.zero] at e
  omega

theorem same_path (G : A.Sphere face n h f) (c : A.Canonical w) (c' : A.Canonical w')
    (unchanged : δ s v = δ' s v) : A.sent w δ s v = A.sent w' δ' s v := by
  obtain ⟨T,t⟩ := E.directed G.toValid c v
  have closed : A.Circulation G.darts (fun d => A.sent w δ s v d - A.sent w' δ' s v d) := by
    refine ⟨(sent_anti G.toValid _ _ _ _).sub (sent_anti G.toValid _ _ _ _),fun u => ?_⟩
    rw [pair_sub,E.pairing G.toValid c,B.pairing G.toValid c',Int.sub_self]
  have on (d) (k : A.sent w δ s v d - A.sent w' δ' s v d ≠ 0) : T.on d := by
    have z : A.Uses w δ v d s ∨ A.Uses w δ v (A.rev d) s := by
      by_cases p : A.sent w δ s v d = 0
      · have q : A.sent w' δ' s v d ≠ 0 := by omega
        exact ((B.sent_ne G.toValid c' s v d).mp q).imp
          (fun y => (E.old_use B up unchanged y).1) (fun y => (E.old_use B up unchanged y).1)
      · exact (E.sent_ne G.toValid c s v d).mp p
    exact z.imp (fun u => ((E.uses_iff t ..).mp u).1) (fun u => ((E.uses_iff t ..).mp u).1)
  exact funext (fun d => Int.sub_eq_zero.mp (closed.tree G.toValid on d))

theorem stable_iff (G : A.Sphere face n h f) (c : A.Canonical w) (c' : A.Canonical w')
    (s v : V) : δ s v = δ' s v ↔ ∀ d, A.Uses w δ v d s → w d = w' d := by
  refine ⟨fun p d u => ?_,E.keep B up⟩
  have h := (E.sent_pos G.toValid c _ _ _).mpr u
  rw [E.same_path B up G c c' p] at h
  exact (E.old_use B up p ((B.sent_pos G.toValid c' ..).mp h)).2

end Distances

namespace Model
variable (M : A.Model face n h f w δ) (N : A.Model face n h f w' δ')
  (L : A.Listing face m) (up : ∀ e, w e ≤ w' e)
include up

theorem side_eq (p : i ≤ j) (q : j < m)
    (a : δ (L.point i) v = δ' (L.point i) v) (b : δ (L.point j) v = δ' (L.point j) v) :
    M.side L i j v = N.side L i j v := by
  rcases Nat.eq_or_lt_of_le p with rfl|t
  · rw [M.singleton,N.singleton]
  have u := M.side_spec L t q v
  have k := N.side_spec L t q v
  apply jump_ext M.G.toValid _ _ ((M.origin L v q).trans (N.origin L v q).symm)
  · exact funext (fun d => (u.changes d).trans (k.changes d).symm)
  · rw [u.trace,k.trace]
    change A.stem w δ (L.point i) (L.point j) v = A.stem w' δ' (L.point i) (L.point j) v
    unfold stem
    rw [M.E.same_path N.E up M.G M.c N.c a,M.E.same_path N.E up M.G M.c N.c b]

theorem name_eq (p : i ≤ j) (q : j < m)
    (a : δ (L.point i) v = δ' (L.point i) v) (b : δ (L.point j) v = δ' (L.point j) v) :
    M.name L i j v = N.name L i j v := by
  unfold name reject key
  rw [M.side_eq N L up p q a b,a,b]

end Model
end Planar.QCircuit.Layout
