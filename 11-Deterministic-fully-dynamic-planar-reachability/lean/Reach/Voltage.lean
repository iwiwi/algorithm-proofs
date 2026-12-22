module
public import Reach.Rotation
public import Reach.Topology

@[expose] public section

/-! Combinatorial voltage switching using a tree-cotree decomposition.
This file takes a closed rotation around each vertex and two elimination
orders as input. In particular no separation curve theorem is used. -/
namespace Reach.Flux
open Signs
variable {V F E : Type}

/-- Directions may restrict the physical graph. Every actual lifted arc
must use an available edge with its prescribed parity. -/
def Respects (G : Net V) (L : List E) (p : Ends V E) (s : Signal E) :=
  ∀ a b, G a b → ∃ e, e ∈ L ∧ joins p e a.1 b.1 ∧ (a.2 ^^ b.2) = s e

variable [DecidableEq V] [DecidableEq F]

structure Plane (p : Ends V E) (d : Ends F E) (L : List E) : Prop where
  distinct : L.Nodup
  rotation : Rotation p d L
  split : ∃ t r, L.Perm (t++r) ∧ Forest p t ∧ Forest d r

variable {p : Ends V E} {d : Ends F E} {L : List E} {s t : Signal E}

theorem Plane.zero (h : Plane p d L) (off : balance d L s = Flux.zero) :
    ∃ c, ∀ e, e ∈ L → s e = delta p c e := by
  obtain ⟨a,b,perm,⟨A,pr,rfl⟩,⟨B,du,rfl⟩⟩ := h.split
  obtain ⟨c,v⟩ := potential pr s
  have eq : balance d L s = balance d L (delta p c) :=
    off.trans (h.rotation.switch c).symm
  rw [reordered perm,reordered perm,concat,concat,congruent d v] at eq
  have right : balance d (names B) s = balance d (names B) (delta p c) := by
    funext x
    exact Bool.xor_right_inj.mp (congrFun eq x)
  refine ⟨c,?_⟩
  intro e m
  rcases List.mem_append.mp (perm.mem_iff.mp m) with l|r
  · exact (v e l).symm
  · exact unique du right e r

theorem Plane.gauge (h : Plane p d L) (eq : balance d L s = balance d L t) :
    ∃ c, ∀ e, e ∈ L → (s e ^^ t e) = delta p c e := by
  apply h.zero (s := plus s t)
  rw [sum,eq,plus_self]

omit [DecidableEq V] [DecidableEq F] in
theorem meet_edge {x y : V} {e : E} (r : joins p e x y) :
    meets p e x ∧ meets p e y := by
  unfold meets
  rcases r with k|k <;> simp [k]

def near (p : Ends V E) (L : List E) (D : PredV V) (e : E) :=
  e ∈ L ∧ ∃ x, meets p e x ∧ ¬D x

omit [DecidableEq V] [DecidableEq F] in
theorem excluded {D : PredV V} {x y : V} {e : E} (r : joins p e x y)
    (a : D x) (b : D y) : ¬ near p L D e := by
  rintro ⟨_,z,m,forbid⟩
  have eq : z = x ∨ z = y := by
    unfold meets at m
    rcases r with k|k <;> rw [k] at m
    · exact m
    · exact m.symm
  exact forbid (eq.elim (fun t => t.symm ▸ a) (fun t => t.symm ▸ b))

variable {G : Net V} {D : PredV V}

omit [DecidableEq V] [DecidableEq F] in
theorem physical (src : Respects G L p s) {x y : V} (e : plain G x y) :
    ∃ e, e ∈ L ∧ joins p e x y := by
  obtain ⟨a,b,arc⟩ := e
  obtain ⟨f,m,r,_⟩ := src (x,a) (y,b) arc
  exact ⟨f,m,r⟩

omit [DecidableEq V] [DecidableEq F] in
theorem guarded {c : Signal V} (src : Respects G L p s)
    (label : ∀ e, e ∈ L → ¬near p L D e → s e = delta p c e)
    {x y : Sheet V} (r : Path (fun a b => G a b ∧ D a.1 ∧ D b.1) x y) :
    (x.2 ^^ c x.1) = (y.2 ^^ c y.1) := by
  induction r with
  | nil => rfl
  | @step a b _ e ih =>
    obtain ⟨f,m,pair,bit⟩ := src _ _ e.1
    rw [label _ m (excluded pair e.2.1 e.2.2),delta_pair pair] at bit
    rw [ih]
    generalize a.2 = u, b.2 = v, c a.1 = i, c b.1 = j at bit ⊢
    cases u <;> cases v <;> cases i <;> cases j <;> simp_all

omit [DecidableEq F] in
theorem dual_walk (rot : Rotation p d L) (src : Respects G L p s)
    {x y : V} {a b : F} (off : ¬D x)
    (start : incident p d L x a) (stop : incident p d L y b)
    (r : Path (fun u v => plain G u v ∧ ¬D u ∧ ¬D v) x y) :
    Path (links d (near p L D)) a b := by
  induction r generalizing b with
  | nil =>
    exact rot.around (fun _ m touch => ⟨m,x,touch,off⟩) start stop
  | @step u v r step ih =>
    obtain ⟨e,m,pair⟩ := physical src step.1
    obtain ⟨a1,a2⟩ := meet_edge pair
    have common : meets d e (d e).1 := .inl rfl
    apply (ih (b := (d e).1) ⟨e,m,a1,common⟩).trans
    exact rot.around (fun _ z touch => ⟨z,v,touch,step.2.2⟩) ⟨e,m,a2,common⟩ stop

omit [DecidableEq V] [DecidableEq F] in
theorem avoid_start {x y : V} (ne : x ≠ y)
    (r : Path (fun u v => plain G u v ∧ ¬D u ∧ ¬D v) x y) : ¬D x := by
  suffices ∀ z, Path (fun u v => plain G u v ∧ ¬D u ∧ ¬D v) x z → x = z ∨ ¬D x from
    (this y r).resolve_left ne
  intro z path
  induction path with
  | nil => exact .inl rfl
  | step _ e ih =>
    rcases ih with rfl|h
    · exact .inr e.2.1
    · exact .inr h

variable [DecidableEq E]

theorem Plane.move (h : Plane p d L) (src : Respects G L p s)
    {x y : V} {a b : F} (charge : balance d L s = plus (unit a) (unit b))
    (first : incident p d L x a) (last : incident p d L y b)
    (ne : x ≠ y) (r : Path (fun u v => plain G u v ∧ ¬D u ∧ ¬D v) x y) :
    ∃ c, ∀ e, e ∈ L → ¬near p L D e → s e = delta p c e := by
  have walk := dual_walk h.rotation src (avoid_start ne r) first last r
  obtain ⟨t,eq,support⟩ := along d h.distinct (fun _ m => m.1) walk
  obtain ⟨c,val⟩ := h.gauge (charge.trans eq.symm)
  refine ⟨c,?_⟩
  intro e m out
  have miss : t e = false := by
    have bad : ¬ t e = true := fun k => out (support _ k)
    simpa using bad
  simpa [miss] using val _ m

theorem barrier (h : Plane p d L) (src : Respects G L p s)
    {S : PredV V} {z : Nat → V} {n : Nat} {a b : F}
    (charge : balance d L s = plus (unit a) (unit b))
    (first : ∀ x, S x → incident p d L x a)
    (last : ∀ j, j < n → incident p d L (z j) b)
    (apart : ∀ x, S x → ∀ j, j < n → x ≠ z j) :
    Extract.OddBarrier G S z n := by
  intro D v w i j diff left right x mem k ok path
  obtain ⟨c,val⟩ := h.move src charge (first x mem) (last k ok) (apart x mem k ok) path
  have a1 := guarded src val left
  have a2 := guarded src val right
  exact diff (Bool.xor_left_inj.mp (a1.symm.trans a2))

end Reach.Flux
