module

public import Interval.CensusFlow

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Census

open Format (Field buffers)
open Storage (Banks)

variable {a : Port} {z : Config τ .finished} {b : Banks τ}

def depth : {a : Port} → Stack τ .finished a → Nat
  | _,.empty => 0
  | _,.more _ s => depth s+1

def slots : Instr τ a → Nat
  | .push .. => 2
  | _ => 1

/-- At halt the single output record is outside temporary storage. -/
def heads : Config τ .finished → Nat
  | .live i s => slots i + depth s
  | .halt _ => 0

theorem frames_exact (s : Stack τ .finished a) :
    depth s + buffers (frames s) = Format.reserved s := by
  induction s with
  | empty => rfl
  | more k s ih =>
    rw [frames,depth,Format.buffers_append,Format.reserved]
    simp only [Format.external,frameFields] at *
    omega

theorem instr_exact (i : Instr τ a) :
    slots i + buffers (instruction i) = Format.busy i := by
  cases i with
  | go | ret => rfl
  | push q k =>
    rw [slots,instruction,Format.buffers_append,Format.busy]
    simp only [Format.external,reqFields,frameFields]
    omega

theorem footprint (z : Config τ .finished) :
    heads z + buffers (encoding z) = scratch z := by
  rw [← Format.used_ok]
  cases z with
  | halt v => rw [heads,Nat.zero_add]; rfl
  | live i s =>
    rw [heads,encoding,Format.buffers_append,Format.used,
      ← instr_exact,← frames_exact]
    omega

/-- Referents may be shared. A concrete occurrence is needed for
every subtree and trie node. A whole borrowed path must have one
owned suffix backing it. Each separate list or plan has its own
full allowance given by buffers. -/
def Resident (b : Banks τ) (ts : List (Tree τ)) (ss : List (Row τ)) (fs : List (Field τ)) :
    Field τ → Prop
  | .spatial t => spatial t ⊆ ts
  | .slots s => cells s ⊆ ss
  | .path false p => Loan fs p
  | .bank h => Storage.Sees b h
  | f => Format.backing f ≤ buffers fs

structure Covered (z : Config τ .finished) (b : Banks τ) (m : Nat) : Prop where
  cost : heads z + buffers (encoding z) = scratch z
  referents : ∃ (ts : List (Tree τ)) (ss : List (Row τ)), ts.length + ss.length ≤ m ∧
    ∀ f ∈ encoding z, Resident b ts ss (encoding z) f

theorem budget {f : Field τ} {fs : List (Field τ)} (u : f ∈ fs) : Format.backing f ≤ buffers fs := by
  induction fs with
  | nil => contradiction
  | cons a xs ih =>
    rw [show buffers (a::xs) = Format.backing a + buffers xs from rfl]
    rcases List.mem_cons.mp u with rfl|v
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_left_of_le (ih v)

def Served (z : Config τ .finished) (b : Banks τ) (ts : List (Tree τ)) :=
  ∀ f ∈ encoding z, Resident b ts (pool (atStep z).roles) (encoding z) f

theorem serve {h : List (Tree τ)} (ok : Sound (atStep z).roles)
    (trees : rows (atStep z).forest ⊆ h) (v : Storage.valid b z)
    (r : Format.Secured z) : Served z b h := by
  obtain ⟨⟨ts,ss,arrays⟩,paths⟩ := represented v r
  intro f mem
  cases f with
  | spatial t =>
    intro q mq
    apply trees
    apply List.mem_flatMap.mpr
    refine ⟨t,?_,mq⟩
    rw [← ts]
    exact List.mem_filterMap.mpr ⟨_,List.mem_filter.mpr ⟨mem,rfl⟩,rfl⟩
  | slots s =>
    intro q mq
    apply ok.cover
    apply List.mem_flatMap.mpr
    refine ⟨s,?_,mq⟩
    rw [← ss]
    exact List.mem_filterMap.mpr ⟨_,List.mem_filter.mpr ⟨mem,rfl⟩,rfl⟩
  | bank h => exact arrays h (List.mem_filter.mpr ⟨mem,rfl⟩)
  | path k p =>
    cases k
    · exact (paths p (List.mem_filter.mpr ⟨mem,rfl⟩)).more (fun _ h => (List.mem_filter.mp h).1)
    · exact budget mem
  | _ => exact budget mem

theorem resident {m : Nat} (u : Held (atStep z) m) (v : Storage.valid b z)
    (r : Format.Secured z) : Covered z b m := by
  obtain ⟨ok,h,trees,size⟩ := u
  exact ⟨footprint z,h,_,size,serve ok trees v r⟩

end Census
end Engine
end Interval.Live
