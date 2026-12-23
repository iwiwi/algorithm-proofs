module

public import Two.Sample

@[expose] public section

namespace Two

open Keys Machine Cell

/-- Only one old output residue can change. The direction can be either
increasing (a forward transfer) or decreasing (its right adjoint). -/
def Local (P w : Int) (f g : Int → Int) := ∀ x, f x = g x ∨ f x % P = w%P

variable {P a b w : Int} {s t : Keys} {f g : Int → Int}

theorem lower_len (hp : 0 < P) (c : Circle P f) (w : Int) :
    adj P f w - P < lower P f w := by
  have := (lower_le hp c _ w).mp (Int.le_refl (lower P f w))
  have z := adj_le hp c (lower P f w+P) w
  rw [c.shift _ _ (Int.dvd_refl _)] at z
  omega

theorem transmit_size (P : Int) (f : Int → Int) (s : Keys) :
    (transmit P f s).size ≤ s.size := card_image ..

theorem Local.loss (d : Local P w f g) (sub : ∀ x ∈ s, x ∈ t) :
    ((transmit P f s).diff (transmit P g t)).size ≤ 1 := by
  apply card_cover (l:=[w%P])
  intro x hx
  obtain ⟨a,b⟩ := (mem_diff ..).mp hx
  obtain ⟨y,m,rfl⟩ := (mem_image ..).mp a
  rcases d y with e|e
  · exact False.elim (b ((mem_image ..).mpr ⟨y,sub _ m,congrArg (·%P) e.symm⟩))
  · exact List.mem_singleton.mpr e

def newly (P w : Int) (t : Keys) (f g : Int → Int) : Keys :=
  outputs P t (lower P f w) (adj P f w) g

theorem mem_newly (hp : 0 < P) (n : Inside P t) (c : Circle P f) (y : Int) :
    y ∈ newly P w t f g ↔ ∃ x, repeats P t x ∧ f x = w ∧ g x = y := by
  rw [newly,mem_outputs hp n (lower_len hp c w)]
  simp only [adj_le hp c,lower_le hp c]
  constructor
  · rintro ⟨x,h,a,b,e⟩; exact ⟨x,h,by omega,e⟩
  · rintro ⟨x,h,a,e⟩; exact ⟨x,h,by omega,by omega,e⟩

theorem new_endpoints (hp : 0 < P) (ns : Inside P s) (nt : Inside P t)
    (c : Circle P f) (h : Circle P g) (d : Local P w f g) {y : Int}
    (m : y ∈ newly P w t f g) (old : y%P ∈ transmit P f s) :
    y%P = w%P ∨ y = g (lower P f w) ∨ y = g (adj P f w) := by
  obtain ⟨x,_,a,rfl⟩ := (mem_newly hp nt c _).mp m
  have l := (lower_le hp c x w).mpr (by omega)
  have r := (adj_le hp c x w).mpr (by omega)
  change repeats P (transmit P f s) (g x) at old
  rw [transmit_eq ns c] at old
  obtain ⟨z,_,e⟩ := old
  by_cases q : g x%P = w%P
  · exact .inl q
  have u := (d z).resolve_right (by rw [e]; exact q)
  by_cases b : z ≤ lower P f w
  · have := h.mono b
    have := h.mono l
    omega
  by_cases b' : adj P f w ≤ z
  · have := h.mono b'
    have := h.mono r
    omega
  have := lower_le hp c z w
  have := adj_le hp c z w
  have t' : g x = w := by omega
  exact False.elim (q (by rw [t']))

theorem new_card (hp : 0 < P) (ns : Inside P s) (nt : Inside P t)
    (c : Circle P f) (h : Circle P g) (d : Local P w f g) :
    (newly P w t f g).size ≤
      ((transmit P g t).diff (transmit P f s)).size + 4 := by
  let l := lower P f w
  let r := adj P f w
  let gain := (transmit P g t).diff (transmit P f s)
  let labels := ((gain.list.map (turn P (g r))) ++
    [g l,g r,turn P (g r) w,g r-P])
  have eq : labels.length = gain.size+4 := by simp [labels,size]
  apply Nat.le_trans (m:=labels.length) _ (Nat.le_of_eq eq)
  apply card_cover
  intro y m
  obtain ⟨x,v,u,e⟩ := (mem_newly hp nt c _).mp m
  have hx : x ≤ r := (adj_le hp c _ _).mpr (by omega)
  have lx := (lower_le hp c x w).mpr (Int.le_of_eq u.symm)
  have a := h.mono hx
  have b := h.mono (Int.le_trans (Int.le_of_lt (lower_len hp c w)) lx)
  rw [Int.sub_eq_add_neg, h.shift _ _ (Int.dvd_neg.mpr (Int.dvd_refl _))] at b
  change g r + -P ≤ _ at b
  by_cases low : y = g r-P
  · simp [labels,low]
  have z : turn P (g r) y = y := turn_eq (by omega) (by omega)
  by_cases old : y%P ∈ transmit P f s
  · rcases new_endpoints hp ns nt c h d m old with q|q|q
    · have j : turn P (g r) w = y := (turn_same _ q.symm).trans z
      simp [labels,j]
    · change y = g l at q
      simp [labels,q]
    · change y = g r at q
      simp [labels,q]
  · have ng : y%P ∈ gain := by
      apply (mem_diff ..).mpr
      constructor
      · change repeats P (transmit P g t) y
        rw [transmit_eq nt h]
        exact ⟨x,v,e⟩
      · exact old
    exact List.mem_append_left _ (List.mem_map.mpr
      ⟨y%P,ng,(turn_same _ (Int.emod_emod y P)).trans z⟩)

def affected (P w : Int) (s t : Keys) (f g : Int → Int) : Keys :=
  ((newly P w t f g).image (fun y => y%P)).union
    ((transmit P g (t.diff s)).union (one (w%P)))

theorem Local.stable (hp : 0 < P) (nt : Inside P t)
    (c : Circle P f) (h : Circle P g) (d : Local P w f g) (sub : ∀ x ∈ s, x ∈ t)
    {y : Int} (out : y%P ∉ affected P w s t f g) (x : Int) :
    (repeats P s x ∧ f x = y) ↔ (repeats P t x ∧ g x = y) := by
  constructor
  · rintro ⟨r,e⟩
    refine ⟨sub _ r,?_⟩
    rcases d x with u|u
    · exact u.symm.trans e
    exfalso; apply out
    simp only [affected,mem_union,mem_one]
    exact .inr (.inr (e ▸ u))
  · rintro ⟨r,e⟩
    have m : repeats P s x := by
      change x%P ∈ s
      apply Decidable.byContradiction
      intro a
      apply out
      simp only [affected,mem_union]
      exact .inr (.inl ((mem_image ..).mpr
        ⟨x%P,(mem_diff ..).mpr ⟨r,a⟩,by rw [← e]; exact h.congr (Int.emod_emod ..)⟩))
    refine ⟨m,?_⟩
    rcases d x with u|u
    · exact u.trans e
    exfalso
    apply out
    have hd := div_diff.mpr u.symm
    apply (mem_union ..).mpr
    left
    apply (mem_image ..).mpr
    refine ⟨y+(w-f x),?_,shift_mod _ hd⟩
    exact (mem_newly hp nt c _).mpr
      ⟨_,repeats_per _ _ _ r _ hd,c.align u,by rw [h.shift _ _ hd,e]⟩

theorem sample_stable (hp : 0 < P) (ns : Inside P s) (nt : Inside P t)
    (c : Circle P f) (h : Circle P g) (d : Local P w f g) (sub : ∀ x ∈ s, x ∈ t)
    {y : Int} (out : y ∉ affected P w s t f g) :
    (transmit P f s).entries (fun z => num (pre P s f z)) y =
      (transmit P g t).entries (fun z => num (pre P t g z)) y := by
  by_cases b : 0 ≤ y ∧ y < P
  · have ey := Int.emod_eq_of_lt b.1 b.2
    have e := Local.stable (y:=y) hp nt c h d sub (by rwa [ey])
    have same : y ∈ transmit P f s ↔ y ∈ transmit P g t := by
      have eq : repeats P (transmit P f s) y ↔ repeats P (transmit P g t) y := by
        rw [transmit_eq ns c,transmit_eq nt h]
        exact exists_congr e
      simpa only [repeats,ey] using eq
    unfold entries
    by_cases i : y ∈ transmit P f s
    · have v := (e _).mp ((pre_member hp ns c b.1 b.2).mp i)
      have u := (e _).mpr ((pre_member hp nt h b.1 b.2).mp (same.mp i))
      have eq := Int.le_antisymm (pre_le hp c u.1 (Int.le_of_eq u.2.symm))
        (pre_le hp h v.1 (Int.le_of_eq v.2.symm))
      simp [i,same.mp i,eq]
    · simp [i,← same]
  · have j : y ∉ transmit P f s := fun k => b (transmit_inside hp _ _ y k)
    have k : y ∉ transmit P g t := fun k => b (transmit_inside hp _ _ y k)
    simp [entries,j,k]

end Two
