module
public import Reach.Grow
public import Reach.Voltage

@[expose] public section

/-! From the finite Euler count and local rotations to tree-cotree
duality. Both incidence graphs are connected. Distinct edge names allow
loops and parallel edges without modifying the equality. -/
namespace Reach.Flux

variable {V F E : Type} {p : Ends V E} {d : Ends F E} {L A B : List E}
  {U : List V} {W : List F}

theorem constant {c : Signal V} {x y : V}
    (same : ∀ e, e ∈ L → delta p c e = false) (r : Path (whole p L) x y) :
    c x = c y := by
  induction r with
  | nil => rfl
  | @step a b _ h ih =>
    obtain ⟨f,m,e⟩ := h
    have k := (delta_pair e c).symm.trans (same f m)
    rw [ih]
    simpa using k

theorem detected_cut (p : Ends V E) (L : List E) :
    Full p L ↔ ∀ c, (∀ e, e ∈ L → delta p c e = false) → ∀ x y, c x = c y := by
  classical
  refine ⟨fun f c h x y => constant h (f _ _),?_⟩
  intro test x y
  let c := fun v => decide (Path (whole p L) x v)
  have same (e) (h : e ∈ L) : delta p c e = false := by
    have a : whole p L (p e).1 (p e).2 := ⟨e,h,.inl rfl⟩
    have b : whole p L (p e).2 (p e).1 := ⟨e,h,.inr rfl⟩
    have eq : c (p e).1 = c (p e).2 :=
      decide_eq_decide.mpr ⟨fun r => r.step a,fun r => r.step b⟩
    rw [delta,eq,Bool.xor_self]
  have t : c x = true := decide_eq_true Path.nil
  rw [test c same x y] at t
  exact of_decide_eq_true t

variable [DecidableEq V] [DecidableEq F]

omit [DecidableEq F] in
theorem forest_no_cycle (h : Forest p A) {s : Signal E}
    (uncharged : balance p A s = zero) : ∀ e, e ∈ A → s e = false := by
  obtain ⟨C,t,rfl⟩ := h
  exact unique t (b := zero) (uncharged.trans (no_flow _ _ zero (fun _ _ => rfl)).symm)

theorem complement_connected (rot : Rotation d p L) (full : Full d L)
    (part : L.Perm (A++B)) (pr : Forest p A) : Full d B := by
  rw [detected_cut]
  intro c same
  have clean := rot.switch c
  rw [reordered part,concat,no_flow _ _ _ same,right_zero] at clean
  apply (detected_cut d L).mp full c
  intro e m
  rcases List.mem_append.mp (part.mem_iff.mp m) with l | r
  · exact forest_no_cycle pr clean _ l
  · exact same _ r

structure Sphere (p : Ends V E) (d : Ends F E) (L : List E) (U : List V) (W : List F) : Prop where
  vertices : Universe U
  faces : Universe W
  labels : L.Nodup
  connected : Full p L
  dualConnected : Full d L
  around : Rotation p d L
  boundaries : Rotation d p L
  euler : U.length + W.length = L.length + 2

theorem Sphere.dual (s : Sphere p d L U W) : Sphere d p L W U :=
  ⟨s.faces,s.vertices,s.labels,s.dualConnected,s.connected,s.boundaries,s.around,
   by rw [Nat.add_comm,s.euler]⟩

variable [DecidableEq E]

theorem Sphere.cotree (s : Sphere p d L U W) (part : L.Perm (A++B))
    (pr : Forest p A) (count : A.length+1 = U.length) :
    Full d B ∧ (∃ C, Order d C ∧ B.Perm (names C)) ∧ B.length+1 = W.length := by
  have h := complement_connected s.boundaries s.dualConnected part pr
  obtain ⟨C,t,sub,len⟩ := tree s.faces h
  have e := s.euler
  have size := part.length_eq
  rw [List.length_append] at size
  have eq : B.length+1 = W.length := by omega
  have per := exact_list (nodup t) sub (by omega)
  refine ⟨h,?_,eq⟩
  -- A forest witness can be given in any list order by moving the
  -- labels into the global partition. No new edge choice is made here.
  exact ⟨C,t,per⟩

theorem Sphere.plane (s : Sphere p d L U W) : Plane p d L := by
  obtain ⟨C,t,sub,len⟩ := tree s.vertices s.connected
  obtain ⟨B,part⟩ := take_labels (nodup t) sub
  obtain ⟨_,ord,_⟩ := s.cotree part ⟨C,t,rfl⟩ len
  obtain ⟨D,dord,pb⟩ := ord
  exact ⟨s.labels,s.around,names C,names D,
    part.trans (pb.append_left _),⟨C,t,rfl⟩,⟨D,dord,rfl⟩⟩

end Reach.Flux
