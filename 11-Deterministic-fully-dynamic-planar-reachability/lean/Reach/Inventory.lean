module
public import Reach.Isolates

@[expose] public section

/-! An interface record independent of its next parent. It contains
one list of triples. A zero request uses exactly its projection. -/
namespace Reach.Ribbons
open Flux Words Signs Contours
variable {E : Type}

structure Record (E : Type) where
  L : List E
  D : Rel Nat
  T : PredV Nat
  base : Nat
  size : Nat
  two : Bool
  hidden : List (List E)
  gaps : Bool → List (List E)

def cells (d : Record E) (v : Nat) :=
  d.T v ∨ d.base ≤ v ∧ v < d.base + 12*d.size

structure Holds (p : Ends Nat E) (d : Record E) (out : List Arc) : Prop where
  length : out.length ≤ budget d.size
  labels : limited d.T d.base d.size out
  real : ∃ P t, plain P = d.D ∧ Respects P d.L p t ∧ Cert P (graph out) d.T ∧
      (d.two = true → flat d.hidden t ∧ ∀ j, Seam (d.gaps j) t)

variable {p : Ends Nat E} {d : Record E} {out : List Arc}
    {F : Type} {q : F → List E} {k : Bool → List (List E)}
    {W : List F} {L : List E} {R : Rel Nat} {T : PredV Nat} {base n : Nat}

theorem to_record (h : Output p L q W k R T base n out) :
    Holds p ⟨L,R,T,base,n,true,W.map q,k⟩ out := by
  obtain ⟨P,t,u,z,c⟩ := h.next
  exact ⟨h.length,h.labels,P,t,u,z.respects,c,fun _ => ⟨z.faces,z.marked⟩⟩

theorem disk_record (h : out.length ≤ budget d.size) (lim : limited d.T d.base d.size out)
    (edges : InGraph d.D p d.L) (cert : Cert (separate d.D) (graph out) d.T)
    (one : d.two = false) : Holds p d out :=
  ⟨h,lim,_,_,plain_disks _,erase_real edges,cert,fun yes => False.elim (by simp [one] at yes)⟩

theorem inventory (h : Holds p d out) : uses (graph out) (cells d) :=
  fun _ _ e => h.labels _ _ _ e

theorem ordinary (h : Holds p d out) :
    ∀ x y, d.T x → d.T y → (Path d.D x y ↔ Path (plain (graph out)) x y) := by
  obtain ⟨P,_,eq,_,c,_⟩ := h.real
  rw [← eq]
  exact c.proj

theorem realization (h : Holds p d out) : InGraph d.D p d.L := by
  obtain ⟨_,_,eq,ok,_⟩ := h.real
  rw [← eq]
  exact fun _ _ e => physical ok e

def aligned (w k : List (List E)) := w = k ∨ w = backwards k

theorem read_closing {X : Type} [DecidableEq X] {gap : X → List E}
    {s : Signal E} {t : List (List E)} {l : List X} {z : X}
    (closed : Seam t s) (eq : aligned ((l++[z]).map gap) t) :
    ∀ x, x ∈ l++[z] → parity (gap x) s = if z = x then true else false := by
  have seam : Seam ((l++[z]).map gap) s :=
    eq.elim (fun h => h.symm ▸ closed) (fun h => h.symm ▸ backwards_seam closed)
  obtain ⟨a,b,ord,off,hit⟩ := seam
  rw [List.map_append,List.map_singleton] at ord
  have zeros : l.map gap = a := by
    simpa using congrArg List.dropLast ord
  rw [← zeros] at ord
  have final : gap z = b := List.singleton_inj.mp (List.append_cancel_left ord)
  intro x m
  by_cases e : z = x
  · rw [ite_eq_left e,← e,final,hit]
  · rw [ite_eq_right e]
    have inside := (List.mem_append.mp m).resolve_right
      (fun h => e (List.mem_singleton.mp h).symm)
    exact off _ (zeros ▸ List.mem_map.mpr ⟨_,inside,rfl⟩)

end Reach.Ribbons
