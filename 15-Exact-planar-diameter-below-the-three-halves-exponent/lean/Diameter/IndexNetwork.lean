module

public import Diameter.Incidence

@[expose] public section

/-!
# From flat arc lists to indexed jobs

Both endpoints are counted even for a loop. The number of handles
listed over all vertices is bounded by twice the number of arcs.
Array creation and input traversal are separate charges.
-/

namespace Diameter.Search.Incidence

open Engine Meter Planar.Credit

variable {n h : Nat} {a : Array Block}

def jobsOf (n : Nat) (s : Table) :=
  tabulate (n+1) (fun i => ((s.key i).next (fun e => unit e.ids)))

def make (n : Nat) (a : Array Block) : Meter Jobs :=
  let bs := a.toList
  let s := fill (flatten 0 bs)
  let r := jobsOf n s.out
  ⟨r.out,2+3*a.size+7*arcs bs+s.work+r.work⟩

def budget (n h k e : Nat) :=
  4+3*k+7*e+(4*h+7)*(2*e)+(h+6)*(n+1)

def valid (n : Nat) (a : Array Block) :=
  ∀ j, ∀ e ∈ load a j, e.src ≤ n ∧ e.dst ≤ n

theorem job (s : Table) {v : Nat} (hv : v ≤ n) :
    jobs (jobsOf n s).out v = handles s v := by
  unfold jobs jobsOf
  rw [tabulate_read (Nat.lt_succ_of_le hv)]
  rfl

theorem jobs_work (s : Table) (room : n < 2^h) :
    (jobsOf n s).work ≤ 1+(h+6)*(n+1) := by
  apply tabulate_work (d:=h+3)
  intro i hi
  have := s.key_cost (i:=i) (h:=h) (by omega)
  simp only [next_work,unit]
  omega

theorem flatten_iff (a : Array Block) (v j : Nat) :
    (v,j) ∈ flatten 0 a.toList ↔ Touch (load a j) v := by
  rw [flatten_mem,Nat.sub_zero]
  simp only [Nat.zero_le,true_and,Array.getElem?_toList]
  rfl

theorem bounds (_top : n < 2^h) (cap : a.size ≤ 2^h) (good : valid n a) :
    ∀ x ∈ flatten 0 a.toList, x.1 < n+1 ∧ x.2 < 2^h := by
  rintro ⟨v,j⟩ m
  have k := in_bounds m
  rw [Array.length_toList] at k
  obtain ⟨e,mem,hit⟩ := (flatten_iff a v j).mp m
  have := good j e mem
  dsimp only
  omega

theorem volume_eq (s : Table) (n : Nat) :
    total (fun v => (handles s v).length) (List.range n) = volume s n := by
  have snoc (l : List Nat) (f : Nat → Nat) (v : Nat) :
      total f (l++[v]) = total f l + f v := by
    induction l with
    | nil => simp [total]
    | cons _ _ ih => simp [total,ih,Nat.add_assoc]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,snoc,ih]
    rfl

theorem count (s : Table) (n : Nat) : Law.count (jobsOf n s).out n = volume s (n+1) := by
  rw [←volume_eq,Law.count]
  have eq (l : List Nat) (bound : ∀ v ∈ l, v ≤ n) :
      total (fun v => (jobs (jobsOf n s).out v).length) l =
      total (fun v => (handles s v).length) l := by
    induction l with
    | nil => rfl
    | cons v l ih =>
      rw [total,total,job _ (bound v (by simp)),ih (fun _ m => bound _ (List.mem_cons_of_mem _ m))]
  exact eq _ (fun _ h => Nat.le_of_lt_succ (List.mem_range.mp h))

theorem make_spec (top : n < 2^h) (cap : a.size ≤ 2^h) (good : valid n a) :
    let r := make n a
    Indexed (load a) r.out h n ∧ Law.count r.out n ≤ 2*arcs a.toList ∧
    r.work ≤ budget n h a.size (arcs a.toList) := by
  obtain ⟨ok,w,k⟩ := fill_spec (bounds top cap good) top
  have z := jobs_work (fill (flatten 0 a.toList)).out top
  rw [flatten_size] at w k
  dsimp only [make,budget]
  rw [count]
  refine ⟨⟨?_,?_,?_⟩,k,by omega⟩
  · intro j e m
    have p : Touch (load a j) e.src := ⟨e,m,.inl rfl⟩
    exact (bounds top cap good (e.src,j) ((flatten_iff a _ _).mpr p)).2
  · intro v hv j
    rw [job _ hv,ok.right,flatten_iff]
  · intro v hv
    rw [job _ hv]
    exact ok.unique _

end Diameter.Search.Incidence
