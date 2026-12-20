module

public import Interval.CensusVisibility

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Census

open Format (Field)
open Storage (Banks)
variable {a d : Port} {b : Banks τ} {p : Path} {s : Stack τ .finished a}

def frames : {a : Port} → Stack τ .finished a → List (Field τ)
  | _,.empty => []
  | _,.more k s => frameFields k ++ frames s

def instruction : Instr τ a → List (Field τ)
  | .go q => reqFields q
  | .push q k => reqFields q ++ frameFields k
  | .ret v => resultFields (τ:=τ) (a:=a) v

def encoding : Config τ .finished → List (Field τ)
  | .live i s => instruction i ++ frames s
  | .halt v => resultFields (τ:=τ) (a:=.finished) v

theorem loan (v : Storage.stackOK b s) (ok : Format.Backed s p) :
    Loan ((frames s).filter track) p := by
  induction s with
  | empty =>
    exact .inl (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero ok.length_le))
  | more k s ih =>
    rw [frames,List.filter_append]
    rcases ok with yes|other
    · rcases (frame_visible k v.1).2.2 with nil|member
      · rw [nil] at yes
        exact .inl (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero yes.length_le))
      · exact .inr ⟨_,List.mem_append.mpr (.inl member),yes⟩
    · exact (ih v.2 other).more (fun _ m => List.mem_append.mpr (.inr m))

theorem suspended (v : Storage.stackOK b s) (ok : Format.Anchored s) :
    Contains b (stack s) ((frames s).filter track) ∧ Paid ((frames s).filter track) := by
  induction s with
  | empty => exact ⟨⟨rfl,rfl,by simp [frames]⟩,by simp [Paid,frames]⟩
  | more k s ih =>
    rw [frames,List.filter_append,stack]
    obtain ⟨seen,paid⟩ := ih v.2 ok.2
    obtain ⟨members,paths⟩ := frame_visible k v.1
    exact ⟨members.add seen,borrow paths paid (loan v.2 ok.1)⟩

theorem paid_append {fs gs : List (Field τ)} (f : Paid fs) (g : Paid gs) : Paid (fs++gs) := by
  intro p h
  rcases List.mem_append.mp h with u|u
  · exact (f p u).more (fun _ m => List.mem_append.mpr (.inl m))
  · exact (g p u).more (fun _ m => List.mem_append.mpr (.inr m))

theorem represented {z : Config τ .finished} (v : Storage.valid b z) (ok : Format.Secured z) :
    Contains b (atStep z) ((encoding z).filter track) ∧ Paid ((encoding z).filter track) := by
  cases z with
  | halt x => exact ret_visible .finished x v
  | live i s =>
    obtain ⟨seen,paid⟩ := suspended v.2 ok.2
    rw [encoding,List.filter_append,atStep]
    cases i with
    | go q =>
      obtain ⟨c,u⟩ := req_visible q v.1
      exact ⟨c.add seen,borrow u paid (loan v.2 ok.1)⟩
    | ret x =>
      obtain ⟨c,u⟩ := ret_visible _ x v.1
      exact ⟨c.add seen,paid_append u paid⟩
    | push q k =>
      obtain ⟨rq,fr⟩ := v.1
      obtain ⟨c,u⟩ := req_visible q rq
      obtain ⟨d,f⟩ := frame_visible k fr
      rw [instruction,List.filter_append]
      refine ⟨(c.add d).add seen,?_⟩
      have h := loan (b:=b) (s:=.more k s) ⟨fr,v.2⟩ ok.1.2
      rw [frames,List.filter_append] at h
      rw [List.append_assoc]
      exact borrow u (borrow f paid (loan v.2 ok.1.1)) h

end Census
end Engine
end Interval.Live
