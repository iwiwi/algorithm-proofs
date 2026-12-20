module

public import Interval.OnlinePool

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Online

/-- Public endpoint pair. The caller never supplies a key for a new job. -/
structure Span (τ : Domain) where
  l : τ.T
  r : τ.T
  positive : l < r

def Span.job (x : Span τ) (k : Nat) : J τ := ⟨k,x.l,x.r,x.positive⟩

def endpoints (i : J τ) : Span τ := ⟨i.l,i.r,i.pos⟩

/-- Opening uses one descent and one return per initializer and one
empty-list case. The high count includes the suspended activations. -/
structure Labeled (τ : Domain) where
  jobs : Jobs τ
  steps : Nat
  high : Nat

def loadJobs (first : Nat) : List (Span τ) → Labeled τ
  | [] => ⟨[],1,1⟩
  | x::xs =>
    let u := loadJobs (first+1) xs
    ⟨x.job first::u.jobs,u.steps+2,u.high+1⟩

def initial (data : List (Span τ)) := (loadJobs 0 data).jobs
def initPool (data : List (Span τ)) : PoolState := ⟨data.length,[]⟩

theorem loading (data : List (Span τ)) (k : Nat) :
    let z := loadJobs k data
    z.jobs.map Job.key = List.range' k data.length ∧
    z.jobs.map (endpoints (τ:=τ)) = data ∧
    z.jobs.length = data.length ∧ z.steps = 2*data.length+1 ∧ z.high = data.length+1 := by
  induction data generalizing k with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | cons i xs ih =>
    obtain ⟨keys,endp,l,t,h⟩ := ih (k+1)
    simp only [loadJobs,List.length_cons,List.map_cons,List.range'_succ,
      keys,endp,l,t,h]
    repeat' first | constructor | rfl | omega

theorem indexed (data : List (Span τ)) :
    (initial data).map Job.key = List.range data.length ∧
    (initial data).map (endpoints (τ:=τ)) = data ∧
    (initial data).length = data.length := by
  obtain ⟨k,e,l,_⟩ := loading data 0
  exact ⟨k.trans List.range_eq_range'.symm,e,l⟩

def Registry (n : Nat) (p : PoolState) (xs : Jobs τ) := PoolOk n p (xs.map Job.key)

theorem opening {data : List (Span τ)} {n : Nat} (size : data.length ≤ n) :
    Registry (τ:=τ) n (initPool data) (initial data) :=
  ⟨size,by rw [(indexed data).1]; exact List.Perm.refl _⟩

theorem Registry.valid {xs : Jobs τ} {n : Nat} {p : PoolState}
    (ok : Registry (τ:=τ) n p xs) : Valid n xs := by
  obtain ⟨nd,len,small⟩ := PoolOk.live ok
  exact ⟨nd,by simpa using len,fun i mem => small i.key (List.mem_map.mpr ⟨i,mem,rfl⟩)⟩

end Online
end Engine
end Interval.Live
