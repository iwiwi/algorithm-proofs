module
public import Reach.SingleTheorem

@[expose] public section

/-! Compile the double cover of any input certificate to an
ordinary arc list. Preserve the bit even for loops. -/
namespace Reach.Code
open Contours Signs Same Gap Prune Publish Brush
variable {n i j k p x y z a : Nat} {u b : Bool}
  {c : Frame Nat} {T : PredV Nat} {E : Net Nat} {pos : Nat → Nat}
  {l : List Arc} {v w : List Nat} {s t : Sheet Nat}

def key (p : Sheet Nat) := 2*p.1 + p.2.toNat

theorem decode (h : key s = key t) : s = t := by
  rcases s with ⟨a,(_|_)⟩
  <;> rcases t with ⟨b,(_|_)⟩ <;> simp [key] at * <;> omega

def copy (e : Arc) (b : Bool) : Arc :=
  (key (e.1,b),key (e.2.1,b ^^ e.2.2),false)

def doubled (l : List Arc) := l.flatMap (fun e => [copy e false,copy e true])

theorem double_size (l : List Arc) : (doubled l).length = 2*l.length := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [doubled] at *; omega

theorem same_edge (d : graph l s t) : present (doubled l) (key s) (key t) := by
  apply Sparse.proj.mpr
  refine ⟨false,List.mem_flatMap.mpr ⟨_,d,?_⟩⟩
  rcases s with ⟨x,(_|_)⟩ <;> rcases t with ⟨y,(_|_)⟩ <;> simp [copy]

theorem from_key (d : present (doubled l) (key s) y) :
    ∃ t, graph l s t ∧ key t = y := by
  obtain ⟨b,h⟩ := Sparse.proj.mp d
  obtain ⟨⟨x,v,j⟩,m,z⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons,List.not_mem_nil,or_false,copy,Prod.mk.injEq] at z
  rcases z with ⟨a,rfl,_⟩|⟨a,rfl,_⟩
  · obtain rfl := decode a
    exact ⟨_,by simpa [graph],rfl⟩
  obtain rfl := decode a
  exact ⟨_,by cases j <;> simpa [graph],rfl⟩

theorem back_path (d : Path (present (doubled l)) (key s) x) :
    ∃ t, Path (graph l) s t ∧ key t = x := by
  induction d with
  | nil => exact ⟨_,.nil,rfl⟩
  | step _ e ih =>
    obtain ⟨t,r,rfl⟩ := ih
    obtain ⟨u,w,rfl⟩ := from_key e
    exact ⟨_,r.step w,rfl⟩

theorem tagged :
    Path (present (doubled l)) (key s) (key t) ↔ Path (graph l) s t := by
  constructor
  · intro f
    obtain ⟨_,r,h⟩ := back_path f
    exact decode h ▸ r
  intro d
  induction d with
  | nil => exact .nil
  | step _ e ih => exact ih.step (same_edge e)

end Reach.Code
