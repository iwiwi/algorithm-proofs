module
public import Reach.DecisionLists

@[expose] public section

/-! The concrete three-round decision functions perform the required word transfers and return the exact bit. -/
namespace Reach.Snapshot
open Probe Packed Wagner _root_.Reach.Sep Paths Rotation Model Cost
variable {n : Nat} {G D : Graph n} {x y : Fin n}
variable {H F : List (Op n)} {o : Op n} {L U K W : List (Key n)}
variable {b : Nat} {S T : State n} {C : Codec n b} {P Q : List Slot} {M N : Mem}

theorem init_run (C : Codec n b) (a : planar (inputGraph L)) :
    ∃ M, Init (program C) b (space n) L (5 + 2*L.length + space n) M ∧
      reflects C (State.start (inputGraph L)) M := by
  let S := State.start (inputGraph L)
  have s : S.ok := ⟨_,State.start_inv a⟩
  have k := write_result (P:=places n) C S blank (fun _ v q => (q v).elim)
  exact ⟨_,⟨write_legal C s (fun _ v => v),rfl,
    by change _ = 5 + 2*L.length + (writeAt C S (places n)).length
       rw [write_length,space]⟩,k⟩

theorem reply_bit (S : State n) (o : Op n) : S.reply o ≤ 1 := by
  unfold State.reply State.bit
  split <;> decide

theorem step_run (w : 2 ≤ b) (s : S.ok) (t : (S.next o).ok) (m : reflects C S M) :
    ∃ N, Probe.Run (program C) b (space n) M o (4+S.visits o*stride n) (S.reply o) N ∧
      reflects C (S.next o) N := by
  let W := writeAt C (S.next o) (S.patch o)
  refine ⟨scatter M W,?_,write_result C _ M ?_⟩
  · have h : (scan n [.head]).map M = hdr C S := read_reflect m (heads _)
    unfold Probe.Run
    simp only [show (program C).first o = scan n [.head] from rfl,h,second_at C s o,
      read_reflect m (S.look_inside o),third_at C s o,read_reflect m (S.fetch_inside o),
      finish_at C s o]
    refine ⟨scan_legal (heads _),scan_legal (S.look_inside o),scan_legal (S.fetch_inside o),
      write_legal C t (S.patch_inside o),rfl,rfl,Nat.lt_of_lt_of_le
      (Nat.lt_succ_of_le (reply_bit S o)) w,?_⟩
    simp only [action,scan_length,write_length,State.visits,State.look,List.length_map,
      List.length_cons,List.length_nil,Nat.add_mul]
    omega
  intro j a x i y
  rw [State.kept s a x]
  exact m _ a _ y

theorem step_correct (h : 2 ≤ b) (a : planar (after G o)) (s : S.inv G) (m : reflects C S M) :
    ∃ N, Probe.Run (program C) b (space n) M o (4+S.visits o*stride n) (S.reply o) N ∧
      Model.answer G o (S.reply o) ∧ (S.next o).inv (after G o) ∧ reflects C (S.next o) N := by
  have t := State.next_inv s a
  obtain ⟨_,k,v⟩ := step_run h ⟨_,s⟩ ⟨_,t⟩ m
  exact ⟨_,k,State.reply_spec s o,t,v⟩

end Reach.Snapshot
