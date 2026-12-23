module
public import Two.Frontier.Delta

@[expose] public section
namespace Two

open Keys Machine Cell
variable {P : Int} {s t d : Keys} {f g : Int → Int}

def released (P : Int) (d t : Keys) (f g : Int → Int) :=
  Keys.ofList (d.list.flatMap (fun w => (newly P w t f g).list))

def dirty (P : Int) (d s t : Keys) (f g : Int → Int) :=
  (d.union (transmit P g (t.diff s))).union
    ((released P d t f g).image (fun x => x%P))

def visits (P : Int) (d t : Keys) (f g : Int → Int) :=
  charge d.list (fun w => (newly P w t f g).size + 1)

theorem dirty_inside (hp : 0 < P) (nd : Inside P d) (s t : Keys) (f g : Int → Int) :
    Inside P (dirty P d s t f g) := by
  apply Inside.union (nd.union (transmit_inside hp _ _))
  intro x h
  obtain ⟨y,_,rfl⟩ := (mem_image ..).mp h
  exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hp⟩

theorem visit_total (hp : 0 < P) (ns : Inside P s) (nt : Inside P t) (nd : Inside P d)
    (cf : Circle P f) (cg : Circle P g) (e : Alters P s d f g) :
    visits P d t f g ≤ (gain P s t f g).size + 4*d.size := by
  let b := (gain P s t f g).union d
  let h := fun w => (bucket (assign P f g) b.list w).length
  have q (w : Int) (m : w ∈ d.list) :
      (newly P w t f g).size+1 ≤ h w + 3 := by
    have r := places hp ns nt cf cg e m (nd w m).1 (nd w m).2
    exact Nat.le_trans (Nat.succ_le_succ r) (Nat.le_refl _)
  have z := charge_le q
  rw [charge_add _ h,charge_const] at z
  have k : charge d.list h ≤ b.size := bucket_sum ..
  have l : b.size ≤ (gain P s t f g).size + d.size := card_union ..
  change _ ≤ charge d.list h + d.size*3 at z
  unfold visits; omega

theorem Alters.visits (hp : 0 < P) (ns : Inside P s) (nt : Inside P t)
    (nd : Inside P d) (cf : Circle P f) (cg : Circle P g) (e : Alters P s d f g)
    (inc : ∀ x ∈ s, x ∈ t) :
    Two.visits P d t f g + (transmit P f s).size ≤
      (transmit P g t).size + 5*d.size := by
  have a := visit_total hp ns nt nd cf cg e
  have := e.loss ns inc
  have := card_split (transmit P g t) (transmit P f s)
  unfold gain at a
  omega

theorem Alters.stable (hp : 0 < P) (nt : Inside P t)
    (cf : Circle P f) (cg : Circle P g) (e : Alters P s d f g)
    (inc : ∀ x ∈ s, x ∈ t) {y : Int} (out : ¬repeats P (dirty P d s t f g) y) (x : Int) :
    (repeats P s x ∧ f x = y) ↔ (repeats P t x ∧ g x = y) := by
  unfold repeats dirty at out
  rw [mem_union,mem_union] at out
  constructor
  · rintro ⟨m,k⟩
    refine ⟨inc _ m,?_⟩
    exact (Decidable.byContradiction (fun n : f x ≠ g x =>
      out (.inl (.inl (by rw [←k]; exact e x m n))))).symm.trans k
  · rintro ⟨m,k⟩
    have ms : repeats P s x := Classical.byContradiction fun h =>
      out (.inl (.inr (by rw [← k]; exact trans_hit cg ((mem_diff ..).mpr ⟨m,h⟩))))
    refine ⟨ms,?_⟩
    by_cases q : f x = g x
    · exact q.trans k
    have hd := div_diff.mpr (Int.emod_emod (f x) P)
    have a : f (x+(f x%P-f x)) = f x%P := cf.align (Int.emod_emod ..).symm
    have b := repeats_per P t x m _ hd
    have c : y+(f x%P-f x) ∈ newly P (f x%P) t f g :=
      (mem_newly hp nt cf _).mpr ⟨_,b,a,by rw [cg.shift _ _ hd,k]⟩
    exact False.elim (out (.inr ((mem_image ..).mpr
      ⟨_,(mem_of ..).mpr (List.mem_flatMap.mpr ⟨_,e _ ms q,c⟩),shift_mod _ hd⟩)))

theorem Alters.outside (hp : 0 < P) (ns : Inside P s) (nt : Inside P t)
    (cf : Circle P f) (cg : Circle P g) (e : Alters P s d f g)
    (inc : ∀ x ∈ s, x ∈ t) {y : Int} (out : y ∉ dirty P d s t f g) :
    y ∈ transmit P f s ↔ y ∈ transmit P g t := by
  by_cases b : 0 ≤ y ∧ y < P
  · have ey := Int.emod_eq_of_lt b.1 b.2
    have u : repeats P (transmit P f s) y ↔ repeats P (transmit P g t) y := by
      rw [transmit_eq ns cf,transmit_eq nt cg]
      exact exists_congr (e.stable (y:=y) hp nt cf cg inc (by unfold repeats; rwa [ey]))
    simpa only [repeats,ey] using u
  · exact iff_of_false (fun m => b (transmit_inside hp _ _ y m))
      (fun m => b (transmit_inside hp _ _ y m))

theorem Alters.sample (hp : 0 < P) (ns : Inside P s) (nt : Inside P t)
    (cf : Circle P f) (cg : Circle P g) (e : Alters P s d f g)
    (inc : ∀ x ∈ s, x ∈ t) {y : Int} (out : y ∉ dirty P d s t f g) :
    (transmit P f s).entries (fun z => num (pre P s f z)) y =
      (transmit P g t).entries (fun z => num (pre P t g z)) y := by
  have same := e.outside hp ns nt cf cg inc out
  unfold entries
  by_cases i : y ∈ transmit P f s
  · have b := transmit_inside hp f s _ i
    have u := e.stable (y:=y) hp nt cf cg inc (by
      unfold repeats; rwa [Int.emod_eq_of_lt b.1 b.2])
    have v := (u _).mp ((pre_member hp ns cf b.1 b.2).mp i)
    have w := (u _).mpr ((pre_member hp nt cg b.1 b.2).mp (same.mp i))
    have eq := Int.le_antisymm (pre_le hp cf w.1 (Int.le_of_eq w.2.symm))
      (pre_le hp cg v.1 (Int.le_of_eq v.2.symm))
    simp [i,same.mp i,eq]
  · simp [i,← same]

end Two
