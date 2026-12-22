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

theorem opening {data : List (Span τ)} {n : Nat} (size : data.length ≤ n) :
    Registry (τ:=τ) n (initPool data) (initial data) :=
  ⟨size,by rw [(indexed data).1]; exact List.Perm.refl _⟩

theorem Registry.valid {xs : Jobs τ} {n : Nat} {p : PoolState}
    (ok : Registry (τ:=τ) n p xs) : Valid n xs := by
  obtain ⟨nd,len,small⟩ := PoolOk.live ok
  exact ⟨nd,by simpa using! len,fun i mem => small i.key (List.mem_map.mpr ⟨i,mem,rfl⟩)⟩

end Online
end Engine
end Interval.Live
