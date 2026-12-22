module
public import Reach.Search
public import Reach.Material

@[expose] public section

/-! Load a list of triples, ignoring signs. Count one push for each
arc and one for each new tail. The table is addressed by vertex number. -/
namespace Reach.Sparse
open Contours Search Signs

structure Graph where
  adj : Nat → List Nat
  used : List Nat
  pushes : Nat

def addArc (a : Arc) (s : Graph) : Graph :=
  let l := s.adj a.1
  ⟨fun x => if x = a.1 then a.2.1 :: l else s.adj x,
    if l = [] then a.1::s.used else s.used,
    s.pushes + 1 + if l = [] then 1 else 0⟩

def load : List Arc → Graph
  | [] => ⟨fun _ => [],[],0⟩
  | a::t => addArc a (load t)

variable {s : Graph} {l : List Arc} {x y : Nat}

theorem proj :
    plain (graph l) x y ↔ ∃ b, (x,y,b) ∈ l := by
  refine ⟨fun ⟨a,b,e⟩ => ⟨a ^^ b,e⟩,?_⟩
  rintro ⟨b,m⟩
  exact ⟨false,b,by simpa [graph]⟩

theorem edges (l : List Arc) : edge (load l).adj = plain (graph l) := by
  funext x y
  apply propext
  rw [proj]
  induction l with
  | nil => simp [load,edge]
  | cons a l ih =>
    obtain ⟨u,v,b⟩ := a
    by_cases eq : x = u
    · subst u; simp [load,addArc,edge] at *; grind
    · simp [load,addArc,edge,eq] at *; exact ih

def Inv (s : Graph) : Prop :=
  s.used.Nodup ∧ ∀ x, x ∈ s.used ↔ s.adj x ≠ []

theorem valid (l : List Arc) : Inv (load l) := by
  induction l with
  | nil => simp [Inv,load]
  | cons a l ih =>
    obtain ⟨nd,live⟩ := ih
    cases e : (load l).adj a.1 with
    | nil =>
      have miss : a.1 ∉ (load l).used := by simp [live,e]
      refine ⟨by simpa [load,addArc,e,miss],?_⟩
      intro x
      by_cases h : x = a.1 <;> simp [load,addArc,e,h,live]
    | cons u t =>
      refine ⟨by simpa [load,addArc,e],?_⟩
      intro x
      by_cases h : x = a.1
      · subst x; simp [load,addArc,e,live]
      · simp [load,addArc,e,h,live]

theorem extra (s : Graph) (a : Arc) (u : List Nat) (nd : u.Nodup) :
    left (addArc a s).adj (fun _ => false) u =
    left s.adj (fun _ => false) u + if a.1 ∈ u then 1 else 0 := by
  induction u with
  | nil => simp [left]
  | cons x u ih =>
    obtain ⟨miss,tail⟩ := List.nodup_cons.mp nd
    rw [left,left,ih tail]
    by_cases h : x = a.1
    · subst x; simp [addArc,miss]; omega
    · simp [addArc,h,Ne.symm h]; omega

theorem charge (l : List Arc) :
    (load l).pushes ≤ 2*l.length ∧
    left (load l).adj (fun _ => false) (load l).used = l.length := by
  induction l with
  | nil => exact ⟨Nat.le_refl _,rfl⟩
  | cons a l ih =>
    have v := valid l
    have e := extra (load l) a _ v.1
    simp only [ih.2,v.2] at e
    rw [load,List.length_cons]
    refine ⟨by simp only [addArc]; split <;> omega,?_⟩
    have k : (addArc a (load l)).used =
        if (load l).adj a.1 = [] then a.1::(load l).used else (load l).used := rfl
    rw [k]
    split
    · rename_i off
      rw [left,e]
      simp [off,addArc,Nat.add_comm]
    · rename_i on
      simpa [on] using e

def run (l : List Arc) (x : Nat) := dfs (load l).adj (load l).used x

theorem checked (l : List Arc) (x : Nat) :
    (load l).pushes + (run l x).spent ≤ 1 + 4 * l.length ∧
    ∀ y, (run l x).seen y = true ↔ Path (plain (graph l)) x y := by
  obtain ⟨le,ok⟩ := correct (load l).adj (load l).used (fun x => ((valid l).2 x).mpr) x
  rw [edges] at ok
  rw [(charge l).2] at le
  exact ⟨by unfold run; have := (charge l).1; omega,ok⟩

end Reach.Sparse
