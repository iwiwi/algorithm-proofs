module

public import Fast.CPoint

@[expose] public section
namespace Fast.Cascade
open Mat

variable {F D I J : Type} [Field F] [Fintype D] [DecidableEq D]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def aux (F I J : Type) [Field F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (C : D → Bool) : Mat F (Grid I J D) (Grid I J D) :=
  idm F (J → Axis I) ⊠ partH C (axisH F I)

def allAux (F I J D : Type) [Field F] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype D] :=
  idm F (J → Axis I) ⊠ power D (axisH F I)

omit [DecidableEq D] in
theorem part_all :
    partH (fun _ : D => true) (axisH F I) = power D (axisH F I) := by
  simp [partH,power]

omit [DecidableEq D] in
theorem along_part (j : J) (C : D → Bool) :
    along j (partH (without C) (axisH F I)) = aux F I J C := by
  funext x y
  rw [along_apply,aux,kron,idm]
  simp only [partH,tensor,Fintype.prod_option,show without C none = false by rfl,
    show ∀ i, without C (some i) = C i from fun i => rfl, Bool.false_eq_true,ite_false,focus_none,focus_some,idm,ite_mul,one_mul,zero_mul,← ite_and,
    eq_comm (a:=y.1 j),eq_comm (a:=y.1),coords_eq]

theorem along_one (j : J) (k : D) :
    along j (oneAxis (some k) (axisH F I)) =
      idm F (J → Axis I) ⊠ oneAxis k (axisH F I) := by
  have e : oneAxis (some k) (axisH F I) =
      partH (without (fun i => decide (k = i))) (axisH F I) := by
    unfold oneAxis partH
    congr 1
    funext i
    cases i <;> simp [without]
  rw [e,along_part]
  simp [aux,partH,oneAxis]

def core (F I : Type) [Field F] [Fintype I] [DecidableEq I]
    (u v : Direction D) (j : J) :=
  along j (re (first F I D) (u.swap.lift I) (v.swap.lift I))

theorem core_comm {u v : Direction D} (j : J) {k : D} (hu : u.x k = 0) (hv : v.x k = 0) :
    (idm F (J → Axis I) ⊠ oneAxis k (axisH F I)) ⊚ core F I u v j =
      core F I u v j ⊚ (idm F (J → Axis I) ⊠ oneAxis k (axisH F I)) := by
  rw [← along_one j k,core,← along_mul,← along_mul,
    slide_mid _ (Direction.miss hu) (Direction.miss hv) (first_comm k)]

theorem core_eq (h2 : (2:F) ≠ 0) (j : J) {u v : Direction D} {C : D → Bool}
    (hu : ∀ i, C i = false → u.x i = 0) (hv : ∀ i, C i = true → v.x i = 0) :
    aux F I J C ⊚ core F I u v j ⊚ aux F I J C =
      block F I u.swap v.swap j ⊚ allAux F I J D := by
  have e := move_middle (I:=I) h2 _ _ C (Direction.within h2 hu) (Direction.outside hv)
  rw [← along_part j,core,← along_mul,← along_mul,e,along_mul,along_part,aux,part_all]
  rfl

def inputPort (F I J : Type) [Field F] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (d : Direction D) :=
  fullEnd d.swap (fun i => decide (i = none)) F I J

theorem inputPort_eq (d : Direction D) (j : J) :
    inputPort F I J d =
      along j (re (first F I D) (d.swap.lift I) (d.swap.lift I)) := by
  rw [inputPort,← d.avoid.along j]
  simp [inside,first,oneAxis,partH,eq_comm (a:=(none : Option D))]

theorem inputPort_rate [Nonempty J] {c : ℕ} (h : Rate (axisH F I) c)
    (d : Direction D) : Rate (inputPort F I J d) c := by
  obtain ⟨j⟩ := (inferInstance : Nonempty J)
  rw [inputPort_eq d j]
  exact rate_along _ ((one_rate h none).re _)

theorem core_act (u v : Direction D) (j : J) (x : Grid I J D → F) (i : Grid I J D) :
    act (core F I u v j) x i =
      act (inputPort F I J u) x (shuttle u.swap v.swap j I i) := by
  rw [inputPort_eq u j,core,along_re,along_re,act_re,act_re]
  simp [shuttle]

end Fast.Cascade
