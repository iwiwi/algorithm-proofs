module
public import Reach.Static
public import Reach.Snapshot

@[expose] public section

/-! Fundamental-cut coordinates for an arbitrary subcubic forest.
Tree distances are used only through one-edge differences. -/
namespace Reach.Centre
open Flux Tape Thirds Decrement
variable {V E : Type} {p : Ends V E} {t : PredV E} {U : List V} {L : List E}
    {x y v w : V} {e f : E}

structure Data [DecidableEq V] (p : Ends V E) (t : PredV E) (U : List V) (L : List E) :
    Prop where
  vertices : Universe U
  labels : L.Nodup
  contains : ∀ e, t e → e ∈ L
  sub : Cubic p L
  forest : Acyclic p t

noncomputable def axis (p : Ends V E) (t : PredV E) (e : E) : Signal V :=
  open Classical in if t e then Decrement.side p t e else zero

noncomputable def far (p : Ends V E) (t : PredV E) (e : E) (v : V) (x : V) :=
  axis p t e v != axis p t e x
noncomputable def near (p : Ends V E) (t : PredV E) (e : E) (v : V) (x : V) :=
  !(far p t e v x)
noncomputable def distance (p : Ends V E) (t : PredV E) (L : List E) (v x : V) :=
  (L.filter (fun e => far p t e v x)).length
noncomputable def cost (p : Ends V E) (t : PredV E) (L : List E) (B : List V) (v : V) :=
  (B.map (distance p t L v)).sum

theorem at_self (p : Ends V E) (t : PredV E) (e : E) (v : V) :
    far p t e v v = false := by simp [far]

theorem differs (a : Acyclic p t) (te : t e) (j : joins p e v w) :
    axis p t e v ≠ axis p t e w := by
  have ne : axis p t e (p e).1 ≠ axis p t e (p e).2 := by
    rw [axis,ite_eq_left te,Decrement.first,last a te]; decide
  rcases j with k|k <;> rw [k] at ne
  · exact ne
  · exact Ne.symm ne

theorem stays (te : t e) (j : joins p e v w) (ne : e ≠ f) :
    axis p t f v = axis p t f w := by
  unfold axis; split
  · have a := Decrement.except p t f e te ne
    rw [delta_pair j] at a
    cases x : Decrement.side p t f v <;> cases y : Decrement.side p t f w <;> simp [x,y] at a ⊢
  · rfl

theorem complement (a : Acyclic p t) (te : t e) (j : joins p e v w) :
    far p t e w = near p t e v := by
  funext x
  have h := differs a te j
  unfold near far
  cases l : axis p t e w <;> cases r : axis p t e v <;> cases axis p t e x <;>
    simp [l,r] at *

theorem alternate (a : Acyclic p t) (te : t e) (j : joins p e v w) :
    near p t e w = far p t e v := by
  funext x
  rw [near,complement a te j,near,Bool.not_not]

theorem distance_eq (te : t e) (j : joins p e v w) (miss : e ∉ L) (x : V) :
    distance p t L v x = distance p t L w x := by
  unfold distance
  congr 1
  apply List.filter_congr
  intro f m
  rw [far,far,stays te j (fun h => miss (h.symm ▸ m))]

theorem delta_distance (a : Acyclic p t) (te : t e) (j : joins p e v w)
    (nd : L.Nodup) (mem : e ∈ L) (x : V) :
    distance p t L w x + 2*(far p t e v x).toNat = distance p t L v x + 1 := by
  induction L with
  | nil => contradiction
  | cons f l ih =>
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with rfl|m
    · have q := distance_eq te j miss x
      unfold distance at *
      rw [List.filter_cons,List.filter_cons,complement a te j,near]
      cases far p t e v x <;> simp [q] <;> omega
    · have z := ih nd m
      have same : far p t f v x = far p t f w x := by
        rw [far,far,stays te j (fun h : e = f => miss (h ▸ m))]
      unfold distance at *
      rw [List.filter_cons,List.filter_cons,same]
      split <;> first | omega | (simp only [List.length_cons];omega)

theorem delta_cost (a : Acyclic p t) (te : t e) (j : joins p e v w)
    (nd : L.Nodup) (mem : e ∈ L) (B : List V) :
    cost p t L B w + 2*(B.filter (far p t e v)).length = cost p t L B v + B.length := by
  induction B with
  | nil => simp [cost]
  | cons x l ih =>
    have z := delta_distance a te j nd mem x
    unfold cost at *
    rw [List.filter_cons,List.length_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    cases h : far p t e v x <;> simp [h] at z ⊢ <;> omega

end Reach.Centre
