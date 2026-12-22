module
public import Reach.CellProjection

@[expose] public section

/-! The probes of each subsequent round factor through the returned words of preceding rounds. -/
namespace Reach.Snapshot
open Probe Packed Wagner _root_.Reach.Sep Paths Rotation Model Cost
variable {n : Nat} {G D : Graph n} {x y : Fin n}
variable {H F : List (Op n)} {o : Op n} {L U K W : List (Key n)}
variable {b : Nat} {S T : State n} {C : Codec n b} {P Q : List Slot} {M N : Mem}

/-- A decision table is a pure function of its argument, with an arbitrary
default for transcripts that can never occur. -/
noncomputable def decideFrom {A B : Type} (p : State n → A) (f : State n → B) (d : B) (a : A) : B :=
  @dite B (∃ S : State n, S.ok ∧ p S=a) (Classical.propDecidable _)
    (fun w => f (Classical.choose w)) (fun _ => d)

theorem decide_at {A B : Type} {p : State n → A} {f : State n → B} {d : B}
    (s : S.ok) (m : ∀ T, T.ok → p S = p T → f S = f T) : decideFrom p f d (p S) = f S := by
  have w : ∃ T, T.ok ∧ p T=p S := ⟨S,s,rfl⟩
  rw [decideFrom,dite_eq_left w]
  have t := Classical.choose_spec w
  exact (m _ t.1 t.2.symm).symm

noncomputable def hdr (C : Codec n b) (S : State n) := readAt C S [.head]
noncomputable def pairRead (C : Codec n b) (o : Op n) (S : State n) :=
  (hdr C S,readAt C S (S.look o))
noncomputable def tripleRead (C : Codec n b) (o : Op n) (S : State n) :=
  (pairRead C o S,readAt C S (S.fetch o))

theorem heads (n : Nat) : [Slot.head] ⊆ places n := by
  intro j e
  rw [List.mem_singleton.mp e]; exact head_mem _

theorem pair_seen (s : S.ok) (t : T.ok) (h : pairRead C o S = pairRead C o T) :
    S.seen T [.head] ∧ S.seen T (S.look o) := by
  obtain ⟨a,k⟩ := Prod.mk.inj h
  have v := equivalent (C:=C) s t (heads n) a
  rw [←State.look_eq v o] at k
  exact ⟨v,equivalent s t (S.look_inside o) k⟩

theorem same_fetch (s : S.ok) (t : T.ok) (h : pairRead C o S = pairRead C o T) :
    S.fetch o = T.fetch o :=
  let ⟨a,k⟩ := pair_seen s t h
  State.fetch_eq s t a k

noncomputable def action (C : Codec n b) (o : Op n) (S : State n) : Effect :=
  ⟨S.reply o,writeAt C (S.next o) (S.patch o)⟩

theorem action_eq (s : S.ok) (t : T.ok) (h : tripleRead C o S = tripleRead C o T) :
    action C o S = action C o T := by
  obtain ⟨p,r⟩ := Prod.mk.inj h
  obtain ⟨a,k⟩ := pair_seen s t p
  rw [←same_fetch s t p] at r
  have v := equivalent s t (S.fetch_inside o) r
  rw [action,action,State.reply_known s t a k v,←State.patch_eq s t a k,
    write_eq C (S.patch_inside o) (State.writes_known s t a k v)]

noncomputable def program (C : Codec n b) : Program n where
  setup L := writeAt C (State.start (inputGraph L)) (places n)
  first _ := scan n [.head]
  second o := decideFrom (hdr C) (fun S => scan n (S.look o)) []
  third o a d := decideFrom (pairRead C o) (fun S => scan n (S.fetch o)) [] (a,d)
  finish o a d k := decideFrom (tripleRead C o) (action C o) ⟨0,[]⟩ ((a,d),k)

theorem second_at (C : Codec n b) (s : S.ok) (o : Op n) :
    (program C).second o (hdr C S) = scan n (S.look o) :=
  decide_at (f:=fun X => scan n (X.look o)) (p:=hdr C) (d:=[]) s (fun _ t h => congrArg (scan n)
    (State.look_eq (equivalent (C:=C) s t (heads n) h) o))

theorem third_at (C : Codec n b) (s : S.ok) (o : Op n) :
    (program C).third o (hdr C S) (readAt C S (S.look o)) = scan n (S.fetch o) :=
  decide_at (f:=fun X => scan n (X.fetch o)) (d:=[]) (p:=pairRead C o) s (fun _ t h => congrArg (scan n) (same_fetch s t h))

theorem finish_at (C : Codec n b) (s : S.ok) (o : Op n) :
    (program C).finish o (hdr C S) (readAt C S (S.look o)) (readAt C S (S.fetch o)) =
      action C o S :=
  decide_at (f:=action C o) (d:=⟨0,[]⟩) (p:=tripleRead C o) s (fun _ t h => action_eq s t h)

end Reach.Snapshot
