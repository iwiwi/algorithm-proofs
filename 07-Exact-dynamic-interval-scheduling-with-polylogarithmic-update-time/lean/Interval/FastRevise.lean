module

public import Interval.FastBuild

@[expose] public section

/-!
A delete in a prefix needs the old version and the updated base. The old
base is already encoded in the full index of the old version.
-/
namespace Interval.Fast

structure Changed where
  patch : Book
  terminal : Nat
  work : Nat
deriving Repr

def recombine (d a h : Nat) (old : Book) (u : Atlas)
    (l r : Book) (y w : Nat) : Changed :=
  let b := limit d a
  let test := updateTest d b old.top.full y (makeTest d a h l r)
  let v := fix test d b old.top u.top
  ⟨.pair v.sheets l r, y, 1 + v.visits + w⟩

def revise (d a : Nat) : Nat → Job → Book → Atlas → Changed
  | 0, j, _, _ => ⟨reuse .empty, j.r, 1⟩
  | h+1, j, z, u =>
    let m := a + 2^h
    if addr d j < m then
      let l := revise d a h j z.left u.left
      let y := (z.right.top.full.readAt d (limit d m) l.terminal).last
      recombine d a h z u l.patch z.right y l.work
    else
      let r := revise d m h j z.right u.right
      recombine d a h z u z.left r.patch r.terminal r.work

def Changed.Valid (d a h : Nat) (q : Pool) (f : Fresh) (i : Job)
    (G : List Nat) (c : Nat) (z : Changed) : Prop :=
  ∃ A c', Layer d a h q f z.patch A c' ∧
    G ⊆ A ∧ i.r ∈ A ∧ A.length ≤ G.length + 1 ∧
    z.terminal = (scan q i.r).last ∧ z.work + c' ≤ fee h + c

variable {d a h c : Nat} {p q : Pool} {f : Fresh} {G : List Nat} {i : Job}
  {u : Atlas} {z : Book}

theorem recombine_valid {l r : Book} {L R : List Nat} {cl cr y w : Nat}
    (zone : Zone d a (h+1) p) (exc : Excise p i q)
    (old : Layer d a (h+1) p f z G c)
    (afterIdx : Index d a (h+1) (baseOf f q) u)
    (le : Layer d a h (low d (a+2^h) q) f l L cl)
    (re : Layer d (a+2^h) h (high d (a+2^h) q) f r R cr)
    (keep : G ⊆ L ++ R) (ghost : i.r ∈ L ++ R) (room : (L ++ R).length ≤ G.length + 1)
    (term : y = (scan q i.r).last)
    (bill : w + cl + cr + bank (limit d a) p G ≤ fee h + c) :
    Changed.Valid d a (h+1) q f i G c (recombine d a h z u l r y w) := by
  have zn := exc.zone zone
  have joined := combine_facts zn le re
  have ch := exc.change zone keep ghost room
  rw [← term] at ch
  have facts := joined.update (base := u.top) (h := z.top) (p := p) (y := y) (G := G)
  rw [zn.order.parts] at facts
  have paid := facts afterIdx.root old.data ch
  refine ⟨L ++ R, cl + cr + bank (limit d a) q (L ++ R),
    ⟨anchored_append (Nat.le_add_right ..) le.above re.above,
      paid.good, L, R, cl, cr, le, re, rfl, rfl⟩, keep, ghost, room, term, ?_⟩
  have pay := paid.bill
  simp only [recombine, makeTest, fee_step]
  omega

theorem revise_leaf (zone : Zone d a 0 p) (exc : Excise p i q) (old : Layer d a 0 p f z G c) :
    Changed.Valid d a 0 q f i G c (revise d a 0 i z u) := by
  have b := zone.starts i exc.member
  have keep := old.above
  have nil := exc.leaf zone
  subst q
  refine ⟨i.r :: G, bank (limit d a) [] (i.r :: G),
    ⟨?_, ?_, rfl⟩, List.subset_cons_of_subset _ (List.Subset.refl _), by simp,
    by simp, rfl, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | m
    · exact b
    · exact keep x m
  · refine ⟨⟨Grid.flat_shape .., ?_⟩, Grid.empty_fits ..⟩
    intro x _
    change Label [] f _ x (Grid.look (.flat none) d 0 (limit d a) x)
    rw [Grid.look_flat]
    exact fun _ hi => False.elim (List.not_mem_nil hi)
  · have cEq := old.2.2
    have prior := zone.regular
    have ch := exc.change zone (G := G) (A := i.r :: G)
      (List.subset_cons_of_subset _ (List.Subset.refl _)) (by simp) (by simp)
    have now := (exc.zone zone).regular
    have cap := prior.release now ch.persist ch.room
      (y := (scan [] i.r).last) (fun x xb ne => (ch.steady x xb ne).1)
    rw [cEq]
    simp only [revise, fee, bank]
    omega

theorem revise_valid (zone : Zone d a h p) (exc : Excise p i q)
    (old : Layer d a h p f z G c)
    (afterIdx : Index d a h (baseOf f q) u) :
    Changed.Valid d a h q f i G c (revise d a h i z u) := by
  induction h generalizing a p q G z c u with
  | zero => exact revise_leaf zone exc old
  | succ h ih =>
    let m := a + 2^h
    have zn := exc.zone zone
    have al := afterIdx.left
    have ar := afterIdx.right
    rw [base_low] at al
    rw [base_high] at ar
    have oo := old
    obtain ⟨_, _, L, R, cl, cr, le, re, eA, ec⟩ := oo
    subst G
    rw [revise]
    try simp only
    split
    next test =>
      obtain ⟨cut, eq⟩ := exc.left test
      obtain ⟨A, ca, valid, keep, ghost, room, term, bill⟩ := ih zone.lo cut le al
      rw [eq] at re
      apply recombine_valid zone exc old afterIdx valid re
      · intro x hx
        exact List.mem_append.mpr ((List.mem_append.mp hx).imp_left fun mx => keep mx)
      · exact List.mem_append.mpr (.inl ghost)
      · simp only [List.length_append]; omega
      · have bound := zone.lo.ends i cut.member
        have cap := scan_last_le zn.lo.ends bound
        rw [term, re.data.full.2 _ cap]
        exact (congrArg Out.last
          (scan_append (low d m q) (high d m q) i.r) |>.symm).trans
          (congrArg (fun xs => (scan xs i.r).last) (zn.order.parts m))
      · omega
    next test =>
      obtain ⟨eq, cut⟩ := exc.right test
      obtain ⟨A, ca, valid, keep, ghost, room, term, bill⟩ := ih zone.hi cut re ar
      rw [eq] at le
      apply recombine_valid zone exc old afterIdx le valid
      · intro x hx
        exact List.mem_append.mpr ((List.mem_append.mp hx).imp_right fun mx => keep mx)
      · exact List.mem_append.mpr (.inr ghost)
      · simp only [List.length_append]; omega
      · have bound := zone.hi.starts i cut.member
        have cap : Ends i.r (low d m q) := fun j hj =>
          Nat.le_trans (zn.lo.ends j hj) bound
        rw [term]
        have same := scan_ghost (j := i) (high d m q) cap
        rw [zn.order.parts] at same
        exact same.symm
      · omega

end Interval.Fast
