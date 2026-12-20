module

public import Interval.OnlineInput

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Online

inductive Request (τ : Domain) where
  | insert (x : Span τ)
  | erase (key : Nat)

/-- External requirements use the currently live jobs. A handle may
be reused after deletion. -/
def Allowed (n : Nat) (xs : Jobs τ) : Request τ → Prop
  | .insert _ => xs.length < n
  | .erase i => i ∈ xs.map Job.key

structure Ticket (τ : Domain) where
  edit : Edit τ.T
  handle : Option Nat
  pool : PoolState

def ticket (p : PoolState) : Request τ → Ticket τ
  | .insert x =>
    let z := issue p
    ⟨.put (x.job z.1),some z.1,z.2⟩
  | .erase i => ⟨.del i,none,release p i⟩

def Response (n : Nat) (xs : Jobs τ) : Request τ → Option Nat → Prop
  | .insert _,some i => i < n ∧ i ∉ xs.map Job.key
  | .erase i,none => i ∈ xs.map Job.key
  | _,_ => False

/-- Independent update of the reference multiset from the public
request and returned handle. Response excludes malformed replies. -/
def update (xs : Jobs τ) : Request τ → Option Nat → Jobs τ
  | .insert x,some i => x.job i :: xs
  | .erase i,none => xs.filter (fun j => j.key != i)
  | _,_ => xs

theorem reference (p : PoolState) (xs : Jobs τ) (e : Request τ) :
    update xs e (ticket p e).handle = applyEdit xs (ticket p e).edit := by
  cases e <;> rfl

variable {xs : Jobs τ} {n : Nat} {p : PoolState} {e : Request τ}

theorem erase_one (ok : Registry (τ:=τ) n p xs) {i : Nat} (mem : i ∈ xs.map Job.key) :
    (i::(applyEdit xs (.del i)).map Job.key).Perm (xs.map Job.key) := by
  obtain ⟨j,m,rfl⟩ := List.mem_map.mp mem
  have uniq := ok.valid.1
  obtain ⟨l,r,whole,gap⟩ := unique_removal uniq m
  change (j.key::(without xs j.key).map Job.key).Perm _
  rw [gap,whole,List.map_append,List.map_append,List.map_cons]
  exact List.perm_middle.symm

theorem issued (ok : Registry (τ:=τ) n p xs) (per : Allowed n xs e) :
    let z := ticket p e
    Response n xs e z.handle ∧ Legal n xs z.edit ∧
    Registry (τ:=τ) n z.pool (applyEdit xs z.edit) := by
  cases e with
  | insert x =>
    have size : (xs.map Job.key).length < n := by rw [List.length_map]; exact per
    obtain ⟨le,fresh,r⟩ := PoolOk.available ok size
    exact ⟨⟨le,fresh⟩,⟨le,fresh,per⟩,r⟩
  | erase k => exact ⟨per,per,PoolOk.give ok (erase_one ok per)⟩

/-- Future deletes name handles returned by this deterministic
allocation policy. The only legality tests are capacity and liveness. -/
def Admissible (n : Nat) (xs : Jobs τ) (p : PoolState) : List (Request τ) → Prop
  | [] => True
  | e::es =>
    let z := ticket p e
    Allowed n xs e ∧ Admissible n (update xs e z.handle) z.pool es

def script (p : PoolState) : List (Request τ) → List (Edit τ.T)
  | [] => []
  | e::es => (ticket p e).edit :: script (ticket p e).pool es

theorem length_script (p : PoolState) (es : List (Request τ)) :
    (script p es).length = es.length := by
  induction es generalizing p with
  | nil => rfl
  | cons _ _ ih => simp only [script,List.length_cons,ih]

theorem legal {es : List (Request τ)} (ok : Registry (τ:=τ) n p xs)
    (input : Admissible n xs p es) : LegalStream n xs (script p es) := by
  induction es generalizing p xs with
  | nil => trivial
  | cons e es ih =>
    obtain ⟨per,tail⟩ := input
    obtain ⟨_,step,next⟩ := issued ok per
    rw [reference] at tail
    exact ⟨step,ih next tail⟩

end Online
end Engine
end Interval.Live
