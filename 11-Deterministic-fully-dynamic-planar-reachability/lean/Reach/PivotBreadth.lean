module
public import Reach.PivotTotals

@[expose] public section

/-! Membership equations relating breadth-first output to a single recursive split. -/
namespace Reach.Sweeps
open Alg Contours Signs Gap Same Prune Publish Brush
variable {n i j k p x y z a b d : Nat} {A B : Wave.Arcs} {H : Rel Nat}
  {pos : Nat → Nat} {l : List Arc} {v w : List Nat} {c : Frame Nat} {T : PredV Nat}
  {E : Net Nat} {s t : Sheet Nat} {u : Bool}
variable {L M : List Task} {t r : Task} {U : List Bundle}

variable {b : Bundle}

theorem tasks_shift (n pos L k) :
    tasks n pos L (k+1) = tasks n pos (advance n pos L) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (advance n pos) ih

theorem task_mem (n pos L k r) :
    r ∈ tasks n pos L k ↔ ∃ t ∈ L, r ∈ tasks n pos [t] k := by
  induction k generalizing r with
  | zero => simp [tasks]
  | succ k ih =>
    simp only [tasks,advance,List.mem_flatMap]
    constructor
    · rintro ⟨u,m,g⟩
      obtain ⟨t,y,z⟩ := (ih u).mp m
      exact ⟨_,y,u,z,g⟩
    rintro ⟨t,y,u,z,g⟩
    exact ⟨u,(ih u).mpr ⟨_,y,z⟩,g⟩

theorem page_shift (n pos t k b) :
    b ∈ page n pos t (k+1) ↔ ∃ r ∈ (process n pos t).2, b ∈ page n pos r k := by
  simp only [page,prints,tasks_shift,show advance n pos [t] = (process n pos t).2 by
    simp [advance],List.mem_flatMap]
  constructor
  · rintro ⟨u,m,e⟩
    obtain ⟨r,y,z⟩ := (task_mem ..).mp m
    exact ⟨_,y,u,z,e⟩
  rintro ⟨r,y,u,z,e⟩
  exact ⟨u,(task_mem ..).mpr ⟨_,y,z⟩,e⟩

theorem paper_step (n pos t k b) :
    b ∈ paper n pos t (k+1) ↔ b ∈ (process n pos t).1 ∨
      ∃ r ∈ (process n pos t).2, b ∈ paper n pos r k := by
  simp only [paper,List.mem_flatMap,List.mem_range]
  have e : page n pos t 0 = (process n pos t).1 := by simp [page,prints,tasks]
  constructor
  · rintro ⟨i,y,z⟩
    cases i with
    | zero => exact .inl (e ▸ z)
    | succ i =>
      obtain ⟨r,u,m⟩ := (page_shift ..).mp z
      exact .inr ⟨r,u,i,Nat.lt_of_succ_lt_succ y,m⟩
  rintro (m|⟨r,u,i,p,w⟩)
  · exact ⟨0,Nat.zero_lt_succ _,e.symm ▸ m⟩
  exact ⟨i+1,Nat.succ_lt_succ p,(page_shift ..).mpr ⟨r,u,w⟩⟩

def reads (n : Nat) (U : List Bundle) (x y : Nat) :=
  ∃ b ∈ U, y ∈ b.1 ∧ ∃ t, (x,t) ∈ b.2.2 ∧ Publish.contains t (offset n b.2.1 y) = true

theorem reads_step (n pos t k x y) :
    reads n (paper n pos t (k+1)) x y ↔ reads n (process n pos t).1 x y ∨
      ∃ r ∈ (process n pos t).2, reads n (paper n pos r k) x y := by
  unfold reads
  constructor
  · rintro ⟨b,g,v⟩
    rcases (paper_step ..).mp g with m|⟨r,p,h⟩
    · exact .inl ⟨_,m,v⟩
    exact .inr ⟨r,p,b,h,v⟩
  rintro (⟨b,m,v⟩|⟨r,p,b,h,v⟩)
  · exact ⟨b,(paper_step ..).mpr (.inl m),v⟩
  exact ⟨b,(paper_step ..).mpr (.inr ⟨_,p,h⟩),v⟩

theorem reads_blocks {w : Table} (g : ∀ b ∈ w, Quality n v b) :
    reads n (w.map (bundle v)) x y ↔ covers n w x y := by
  constructor
  · rintro ⟨b,h,z,t,r,e⟩
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp h
    obtain ⟨j,_,k⟩ := List.mem_map.mp r
    cases k
    exact ⟨i,m,z,e⟩
  rintro ⟨b,m,z,e⟩
  have a : x ∈ v := (g b m).source _ (by
    cases h : b.row x
    · rw [h] at e; contradiction
    rfl)
  exact ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,z,_,List.mem_map.mpr ⟨_,a,rfl⟩,e⟩

end Reach.Sweeps
