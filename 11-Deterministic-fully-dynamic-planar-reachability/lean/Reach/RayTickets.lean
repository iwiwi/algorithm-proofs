module
public import Reach.Thresholds

@[expose] public section

/-! Three levels per visited separator path and a decoder using bounded comparisons. -/
namespace Reach.Paths
open Wagner _root_.Reach.Sep Flux Tape
variable {V X E : Type} {G T : Rel V} {r : V} {d : V → Nat} {x y z : X}

structure Ticket (V : Type) where
  ray : V
  lane : V
  first : Nat
  last : Nat
  deriving DecidableEq

variable [Listed V] {u v z w : V}

def small (t : Ticket V) := t.first ≤ pop V + 1 ∧ t.last ≤ pop V + 1

def matchesAt (t q : Ticket V) :=
  t.ray = q.ray ∧ t.lane = q.lane ∧ t.first + q.last ≤ pop V

def accepts (L R : List (Ticket V)) := ∃ t ∈ L, ∃ q ∈ R, matchesAt t q

noncomputable def handle (f : V → Nat) (w : V) (n : Nat) : V :=
  open Classical in if h : ∃ z, f z = n then Classical.choose h else w

omit [Listed V] in
theorem same_handle {f : V → Nat} (w : V) {n} (h : f z = n) :
    f (handle f w n) = n := by
  have k : ∃ z, f z = n := ⟨_,h⟩
  rw [handle,dite_eq_left k]
  exact Classical.choose_spec k

def chain (G T : Rel V) (r w i : V) (v : V) :=
  Path T v w ∧ level G r v = level G r i

noncomputable def issue (G T : Rel V) (r u w : V) (n : Nat) : Ticket V :=
  let i := handle (level G r) w n
  ⟨w,i,down G (chain G T r w i) u,rise G (chain G T r w i) u⟩

theorem issue_small (G T : Rel V) (r u w : V) (n : Nat) : small (issue G T r u w n) :=
  ⟨slot_bound _ _,slot_bound _ _⟩

theorem issue_sound (h : aligned G T r) (s : Span (plain G) T r d) {i j : Nat} {w' : V}
    (k : matchesAt (issue G T r u w i) (issue G T r v w' j)) : Path G u v := by
  simp only [matchesAt,issue] at k
  obtain ⟨rfl,a,b⟩ := k
  rw [a] at b
  exact through (path_linear h s _ _) b

theorem issue_complete (q : Path T z w) (a : Path G u z) (b : Path G z v) :
    matchesAt (issue G T r u w (level G r z)) (issue G T r v w (level G r z)) :=
  ⟨rfl,rfl,below ⟨z,⟨q,(same_handle w (f:=level G r) rfl).symm⟩,a,b⟩⟩

def window (n : Nat) := [n-1,n,n+1]

omit [Listed V] in
theorem window_mem {G : Rel V} (a : Path (plain G) r u) (b : Path (plain G) r z)
    (p : Path G u z ∨ Path G z u) : level G r z ∈ window (level G r u) := by
  have t := move_level (optimum a) p
  have k := move_level (optimum b) p.symm
  simp only [window,List.mem_cons,List.not_mem_nil,or_false]
  omega

noncomputable def tickets (G T : Rel V) (r u : V) (M : List V) :=
  M.flatMap fun w => (window (level G r u)).map (issue G T r u w)

theorem tickets_mem {L : List V} {t : Ticket V} :
    t ∈ tickets G T r u L ↔
      ∃ w ∈ L, ∃ i ∈ window (level G r u), issue G T r u w i = t := by
  simp only [tickets,List.mem_flatMap,List.mem_map]

theorem tickets_length (G T : Rel V) (r u : V) (M : List V) :
    (tickets G T r u M).length = 3*M.length := by
  unfold tickets
  induction M with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons]
    change 3 + _ = _
    omega

end Reach.Paths
