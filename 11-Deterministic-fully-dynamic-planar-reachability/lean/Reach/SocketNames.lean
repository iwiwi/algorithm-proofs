module
public import Reach.MeshHeld

@[expose] public section

/-! A finite union of signed meshes and explicit arcs. An index, bit and shared label identify each private vertex. -/
namespace Reach.Sockets
open Alg Contours Signs Sweeps
variable {n i j k x y z : Nat} {a b d : Bool} {L M : List Mesh} {W U : Mesh}
  {l r : List Arc} {p q s t : Sheet Nat} {T : PredV Nat} {E H : Net Nat}
  {f g : Nat → Bool} {c : Frame Nat}

def real (x : Nat) := x % 2 = 0
def safe (x : Nat) := if x%2=0 then x else 0
def hidden (i : Nat) (b : Bool) (j : Nat) := 2*pair (pair i b.toNat) j + 1

theorem safe_id (u : real x) : safe x = x := ite_eq_left u
theorem real_safe (x) : real (safe x) := by unfold real safe; split <;> omega
theorem not_real (i b j) : ¬real (hidden i b j) := by unfold real hidden; omega
theorem hidden_inj {g : Nat} (p : hidden i a j = hidden k b g) :
    i = k ∧ a = b ∧ j = g := by
  unfold hidden at p
  have h : pair (pair i a.toNat) j = pair (pair k b.toNat) g := by omega
  obtain ⟨m,rfl⟩ := pair_inj h
  obtain ⟨rfl,e⟩ := pair_inj m
  cases a <;> cases b <;> simp_all

def first (i : Nat) (b : Bool) (p : Nat × Nat) : Arc := (safe p.1,hidden i b p.2,b)
def last (i : Nat) (b : Bool) (p : Nat × Nat) : Arc := (hidden i b p.2,safe p.1,false)
def links (i : Nat) (b : Bool) (W : Mesh) :=
  (channel W b).1.map (first i b) ++ (channel W b).2.map (last i b)
def arms (u : Mesh × Nat) := links u.2 false u.1 ++ links u.2 true u.1
def assemble (l : List Arc) (L : List Mesh) := l ++ L.zipIdx.flatMap arms
def union (l : List Arc) (L : List Mesh) : Net Nat :=
  fun p q => graph l p q ∨ ∃ W ∈ L, net W p q
def Pure (H : Net Nat) := ∀ p q, H p q → real p.1 ∧ real q.1

theorem links_iff (i b W) :
    (x,y,a) ∈ links i b W ↔
    (∃ u j, (u,j) ∈ (channel W b).1 ∧ safe u = x ∧ hidden i b j = y ∧ b=a) ∨
    (∃ v j, (v,j) ∈ (channel W b).2 ∧ hidden i b j = x ∧ safe v = y ∧ false=a) := by
  simp [links,first,last]

theorem arms_iff (i W) : (x,y,a) ∈ arms (W,i) ↔ ∃ b, (x,y,a) ∈ links i b W := by
  simp [arms,Bool.exists_bool]

theorem assembled :
    graph (assemble l L) p q ↔ graph l p q ∨
    ∃ W i, (W,i) ∈ L.zipIdx ∧ ∃ b, (p.1,q.1,p.2 ^^ q.2) ∈ links i b W := by
  rw [graph,assemble,List.mem_append,graph,List.mem_flatMap]
  exact or_congr_right (
    ⟨fun ⟨⟨W,i⟩,v,h⟩ => ⟨W,i,v,(arms_iff ..).mp h⟩,fun ⟨_,_,v,h⟩ =>
      ⟨_,v,(arms_iff ..).mpr h⟩⟩)

theorem link_real (u : Pure (union l L)) (m : W ∈ L) (r : Hub.link (channel W b) x y) :
    real x ∧ real y :=
  u (x,false) (y,b) (.inr ⟨W,m,by simpa only [net,Bool.false_xor] using r⟩)

theorem graph_sym (l) : Sym (graph l) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ h
  cases a <;> cases b <;> exact h

end Reach.Sockets
