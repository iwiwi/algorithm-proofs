module
public import Two.Frontier.Coupled

@[expose] public section
namespace Two.Duo
open Keys

/-! A direct certificate for omitting one gate. The two untouched
sides can have any lengths. Composition is in execution order. -/

def gapBook (P w : Int) (a c : Duo) (f : Int → Int) : Book :=
  let k := one (c.f w%P)
  ⟨k,transmit P (fun y => c.f (a.f (adj P f y))) k,
    (k.union (one (c.d w%P))).union (one (c.d (floorOut P a.f w)%P))⟩

def inline (a c : Duo) (g : Int → Int) : Duo :=
  ⟨fun x => c.f (g (a.f x)),
   fun x => max (c.f (a.f x)) (max (c.f (g (a.d x))) (c.d (g (a.f x))))⟩

variable {P w b x z : Int} {a c : Duo}

theorem Ok.over (hp : 0<P) (h : a.Ok P) (lo : a.f x ≤ z) (hi : z<a.d x) :
    floorOut P a.f z = a.f x := by
  have l := h.base.mono ((adj_le hp h.base x z).mpr lo)
  have r := adj_at hp h.base z
  by_cases u : a.f x < a.f (adj P a.f z)
  · have := h.gap u; omega
  exact Int.le_antisymm (Int.not_lt.mp u) l

/-- If omission strictly separates the first two outputs, the new
first output is attained at the last point of the old first fiber. -/
theorem atTip {g : Int → Int} (hp : 0<P) (h : a.Ok P) (k : c.Ok P) (m : Lift P g)
    (l : (inline a c g).f x<(a.cat c).f x) (r : (a.cat c).f x<(inline a c g).d x) :
    (a.cat c).f (tip P (inline a c g).f x)=(a.cat c).f x := by
  have f : Circle P (inline a c g).f := (h.base.cat m.circle).cat k.base
  let y := tip P (inline a c g).f x
  have b : a.f x ≤ a.f y := h.base.mono (tip_above hp f _)
  by_cases q : a.f x < a.f y
  · have j : c.f (g (a.d x)) ≤ c.f (g (a.f y)) := k.base.mono (m.mono (h.gap q))
    have t : c.f (g (a.f y))=c.f (g (a.f x)) := tip_eq hp f x
    have v : c.d (g (a.f x)) ≤ c.f (a.f x) := k.gap l
    simp only [inline,cat] at l r
    omega
  exact congrArg c.f (Int.le_antisymm (Int.not_lt.mp q) b)

theorem gapBook_bound (P w : Int) (a c : Duo) (f : Int → Int) :
    let q := gapBook P w a c f
    q.base.size ≤ 1 ∧ q.mid.size ≤ 1 ∧ q.endpts.size ≤ 3 := by
  refine ⟨Nat.le_refl _,Nat.le_trans (transmit_size ..) (Nat.le_refl _),?_⟩
  exact Nat.le_trans (card_union ..) (Nat.add_le_add (card_union ..) (Nat.le_refl 1))

theorem singleBook (hp : 0<P) (h : a.Ok P) (k : c.Ok P) (low : b-P<w) :
    let z := inline a c (gate P w b)
    Covers P z (a.cat c) (gapBook P w a c z.f) := by
  let g := gate P w b
  have m := lift_gate hp low
  have cut (x : Int) (l : g x ≠ x) : g x%P=w%P := (gate_or ..).resolve_left l
  let z := inline a c g
  have s (x : Int) (e : z.f x < (a.cat c).f x) : z.f x % P ∈ one (c.f w%P) := by
    change c.f (g (a.f x)) < c.f (a.f x) at e
    exact (mem_one ..).mpr (k.base.congr (cut _ (by intro t; rw [t] at e; omega)))
  have d (x : Int) : g (a.f x) ≤ g (a.d x) := m.mono (h.le x)
  refine ⟨fun x => k.base.mono (m.down _),?_,s,?_,?_,?_⟩
  · intro x
    have := k.base.mono (m.down (a.d x))
    have := k.high.mono (m.down (a.f x))
    have := k.le (a.f x)
    simp only [inline,cat]
    omega
  · intro x e
    change max (c.f (a.f x)) (max (c.f (g (a.d x))) (c.d (g (a.f x)))) <
      max (c.f (a.d x)) (c.d (a.f x)) at e
    by_cases q : g (a.f x)=a.f x
    · have l := cut (a.d x) (by intro t; rw [q,t] at e; omega)
      have z := k.base.mono (d x)
      rcases Int.lt_or_eq_of_le z with r|r
      · have y := k.gap r
        rw [q] at z y
        right
        apply (mem_one ..).mpr
        change max (c.f (a.f x)) (max (c.f (g (a.d x))) (c.d (g (a.f x)))) % P=_
        rw [q,Int.max_eq_left y,Int.max_eq_right z]
        exact k.base.congr l
      left
      exact (mem_one ..).mpr ((congrArg (·%P) r).trans (k.base.congr l))
    left
    exact (mem_one ..).mpr (k.base.congr (cut _ q))
  · intro x l r
    have j := atTip hp h k m l r
    have f : Circle P z.f := (h.base.cat m.circle).cat k.base
    have u : Circle P (fun y => (a.cat c).f (adj P z.f y)) :=
      (f.adjoint hp).cat (h.cat k).base
    exact (mem_image ..).mpr ⟨_,s x l,(u.congr (Int.emod_emod ..)).trans
      (congrArg (·%P) j)⟩
  · intro x e ne
    change z.d x < (a.cat c).d x at e
    change z.d x ≠ c.f (a.f x) at ne
    have eq : z.d x = max (c.f (a.f x)) (max (c.f (g (a.d x))) (c.d (g (a.f x)))) := rfl
    change z.d x < max (c.f (a.d x)) (c.d (a.f x)) at e
    apply (mem_union ..).mpr
    by_cases m₁ : z.d x=c.f (g (a.d x))
    · have u := cut (a.d x) (by
        intro t; rw [t] at m₁
        have l : c.f (a.f x)<c.f (a.d x) := by omega
        have := k.gap l
        omega)
      exact .inl ((mem_union ..).mpr (.inl ((mem_one ..).mpr
        ((congrArg (·%P) m₁).trans (k.base.congr u)))))
    have n₁ : z.d x = c.d (g (a.f x)) := by omega
    by_cases q : g (a.f x) = a.f x
    · have u := cut (a.d x) (by intro t; rw [t,q] at eq; omega)
      have v := d x
      rw [q] at v
      have l := h.over hp v (show g (a.d x)<a.d x by
        have t : c.f (g (a.d x)) < c.f (a.d x) := by rw [q] at n₁; omega
        exact Int.lt_of_not_ge (fun z => Int.not_le_of_gt t (k.base.mono z)))
      rw [q,←l] at n₁
      exact .inr ((mem_one ..).mpr ((congrArg (·%P) n₁).trans
        (k.high.congr ((floor_circle hp h.base).congr u))))
    exact .inl ((mem_union ..).mpr (.inr ((mem_one ..).mpr
      ((congrArg (·%P) n₁).trans (k.high.congr (cut _ q))))))

theorem withOne {s t : List Job} {j : Job} (hp : 0<P) (v : Valid (t++j::s)) :
    ofJobs P (t++j::s) = inline (ofJobs P s) (ofJobs P t) (j.single P) := by
  have q : Valid (j::s) := fun u h => v u (List.mem_append_right _ h)
  have k : Valid t := fun u h => v u (List.mem_append_left _ h)
  rw [jobs_cat hp v]
  unfold cat ofJobs inline
  congr 1
  · funext x
    simp only [capped_cons hp q,first]
    have up := (first_lift hp k)
    rcases Int.le_total (first P s x) (j.single P (capped P s x)) with e|e
    · rw [Int.max_eq_right e]
      have := up.mono e
      omega
    rw [Int.max_eq_left e]
    have := up.mono e
    omega

theorem eraseOne {s t : List Job} {j : Job} (hp : 0<P) (v : Valid (t++j::s)) :
    ∃ q, Covers P (ofJobs P (t++j::s)) (ofJobs P (t++s)) q ∧
      q.base.size ≤ 1 ∧ q.mid.size ≤ 1 ∧ q.endpts.size ≤ 3 := by
  have u : Valid (j::s) := fun y h => v y (List.mem_append_right _ h)
  have w : Valid t := fun y h => v y (List.mem_append_left _ h)
  have l := valid_cons u
  have e : Valid (t++s) := by
    intro y r
    exact (List.mem_append.mp r).elim (w _) (l.2 _)
  rw [withOne hp v,jobs_cat hp e]
  exact ⟨_,singleBook hp (jobs_ok hp l.2) (jobs_ok hp w)
    (by have := l.1; omega : (j.l:Int)-P<j.r-P),gapBook_bound ..⟩

/-- A sequence of certificates can be joined without storing a
cross product. A disappearing fallback becomes a first label. -/
theorem Covers.chain {r : Duo} {u v : Book} (q : Covers P a c u) (w : Covers P c r v) :
    Covers P a r ⟨u.base.union v.base,u.mid.union v.mid,
      (u.endpts.union v.endpts).union v.base⟩ := by
  have shift (x : Int) (m : a.f x<r.f x) : Supports P (u.base.union v.base) (a.f x) := by
    apply (mem_union ..).mpr
    rcases Int.lt_or_eq_of_le (q.lo x) with l|l
    · exact .inl (q.shift _ l)
    exact .inr (by rw [l]; exact w.shift _ (by omega))
  refine ⟨fun i => Int.le_trans (q.lo i) (w.lo i),fun i => Int.le_trans (q.hi i) (w.hi i),
    shift,?_,?_,?_⟩
  · intro x h
    rcases Int.lt_or_eq_of_le (q.hi x) with e|e
    · exact (q.touch x e).imp (fun h => (mem_union ..).mpr (.inl h))
        (fun h => (mem_union ..).mpr (.inl h))
    rcases w.touch x (by omega) with l|l
    · left
      rcases Int.lt_or_eq_of_le (q.lo x) with d|d
      · exact (mem_union ..).mpr (.inl (q.shift _ d))
      rw [d]
      exact (mem_union ..).mpr (.inr l)
    right
    rw [e]
    exact (mem_union ..).mpr (.inr l)
  · intro x l h
    apply (mem_union ..).mpr
    rcases Int.lt_or_eq_of_le (w.lo x) with e|e
    · exact .inr (w.inner _ e (Int.lt_of_lt_of_le h (q.hi _)))
    left
    rw [←e]
    exact q.inner _ (by omega) (by omega)
  · intro x l h
    apply (mem_union ..).mpr
    rcases Int.lt_or_eq_of_le (q.hi x) with e|e
    · by_cases y : a.d x=c.f x
      · right
        rw [y]
        have := w.lo x
        exact w.shift _ (by omega)
      exact .inl ((mem_union ..).mpr (.inl (q.extra _ e y)))
    rw [e]
    exact .inl ((mem_union ..).mpr (.inr (w.extra x (by omega) (by omega))))

theorem omission {s t : List Job} (hp : 0<P) (p : s.Sublist t) (v : Valid t) :
    ∃ q, Covers P (ofJobs P t) (ofJobs P s) q ∧
      q.base.size ≤ t.length-s.length ∧ q.mid.size ≤ t.length-s.length ∧
      q.endpts.size ≤ 4*(t.length-s.length) := by
  suffices ∀ r : List Job, Valid (r++t) →
      ∃ q, Covers P (ofJobs P (r++t)) (ofJobs P (r++s)) q ∧
        q.base.size ≤ t.length-s.length ∧ q.mid.size ≤ t.length-s.length ∧
        q.endpts.size ≤ 4*(t.length-s.length) from this [] v
  clear v
  induction p with
  | slnil =>
    intro r _
    exact ⟨⟨empty,empty,empty⟩,⟨fun _ => Int.le_refl _,fun _ => Int.le_refl _,
      fun _ e => (Int.lt_irrefl _ e).elim,fun _ e => (Int.lt_irrefl _ e).elim,
      fun _ e => (Int.lt_irrefl _ e).elim,fun _ e => (Int.lt_irrefl _ e).elim⟩,
      Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  | @cons s t j p ih =>
    intro r h
    have l : Valid (r++j::s) := by
      intro i y
      apply h
      exact List.mem_append.mpr ((List.mem_append.mp y).imp id (fun w => (List.Sublist.cons_cons j p).subset w))
    obtain ⟨k,b,k₁,k₂,k₃⟩ := eraseOne hp l
    have z := ih (r++[j]) (by simpa only [List.append_assoc,List.singleton_append] using h)
    simp only [List.append_assoc,List.singleton_append] at z
    obtain ⟨q,a,j₁,j₂,j₃⟩ := z
    have u := card_union q.base k.base
    have w := card_union q.mid k.mid
    have z := card_union q.endpts k.endpts
    have e := card_union (q.endpts.union k.endpts) k.base
    have := p.length_le
    refine ⟨_,a.chain b,?_⟩
    simp only [List.length_cons]
    omega
  | @cons_cons s t j _ ih =>
    intro r h
    simpa only [List.append_assoc,List.singleton_append,List.length_cons,Nat.add_sub_add_right]
      using ih (r++[j]) (by simpa only [List.append_assoc,List.singleton_append] using h)

end Two.Duo
