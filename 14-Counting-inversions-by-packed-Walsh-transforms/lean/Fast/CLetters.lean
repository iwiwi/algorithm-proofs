module

public import Fast.CClass

@[expose] public section
namespace Fast.Cascade
open Mat

open Letters

variable {F : Type} [Field F] {l q : ℕ}

def letters (hl : l%2=1) (v : Label l q) : Direction (Slots l q) :=
  ⟨dir v, norm_dir hl v⟩

theorem letter_eq (hl : l%2=1) (v : Label l q) (r : Ortho (Slots l q)) :
    ((letters hl v).roll r).x = ((change hl v).trans r).e (unitBit none) := by
  change r.e (dir v) = r.e ((change hl v).e (unitBit none))
  rw [change, Ortho.point_apply none (dir v) (norm_dir hl v) rfl]

def plainAlign (s : Finset (Fin l)) (v : Label l q) :=
  align s (fun _ => true) v

theorem erase (hl : l%2=1) {s : Finset (Fin l)} (he : s.card%2=0) (v : Label l q) :
    ((letters hl v).roll (plainAlign s v)).x = dir v + same s v := by
  have h : dot (Letters.pick s (fun _ : Slot l q => true)) (dir v) = 1 := by
    rw [dot_dir]
    simp only [Letters.pick,color,Bool.and_true,decide_eq_true_eq,Finset.sum_boole]
    apply bit_nat_one
    have e := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i => i ∈ s)
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.card_univ,Fintype.card_fin] at e
    omega
  rw [letter_eq,plainAlign,align_apply hl he,h,vone]

theorem erased_support (s : Finset (Fin l)) (v : Label l q) :
    ∀ k, marks Finset.univ v k = false → (dir v + same s v) k = 0 := by
  rintro (_|⟨i,a⟩) h
  · rfl
  have e : a ≠ v i := by simpa [marks] using h
  simp [same,dir,e]

theorem erased_disjoint {s : Finset (Fin l)} {v w : Label l q} (hs : s = common v w) :
    ∀ k, marks Finset.univ v k = true → (dir w + same s w) k = 0 := by
  rintro (_|⟨i,a⟩) h
  · contradiction
  have e : a = v i := by simpa [marks] using h
  by_cases f : v i = w i <;> simp [same,dir,e,hs,common,f]

def separate (hl : l%2=1) (s : Finset (Fin l)) (a : Mat F (Label l q) (Label l q))
    (h : ∀ w v, a w v ≠ 0 → s = common v w ∧ s.card%2=0) :
    Separated (letters hl) a where
  s := plainAlign s
  valid := by
    intro w v hw
    obtain ⟨hs,he⟩ := h w v hw
    rw [erase hl he,erase hl he]
    exact ⟨(align_eq hs _).symm,erased_support _ _,erased_disjoint hs,erased_support _ _⟩

/-- One class per set of agreeing positions, independent of the alphabet. -/
theorem cover (hl : l%2=1) (hf : Large F l) (q : ℕ) :
    ∃ a : Finset (Fin l) → Mat F (Label l q) (Label l q),
      (∀ k, Nonempty (Separated (letters hl) (a k))) ∧
      ∀ w v, (lm F l q ⊚ rm F l q) w v + ∑ k, a k w v = idm F _ w v := by
  classical
  let a (c : Finset (Fin l)) (w v : Label l q) :=
    if common v w = c then idm F (Label l q) w v - (lm F l q ⊚ rm F l q) w v else 0
  refine ⟨a,fun c => ⟨separate hl c (a c) ?_⟩,?_⟩
  · intro w v ha
    have e : common v w = c := by by_contra hn; simp [a,hn] at ha
    subst c
    simp only [a,ite_true] at ha
    exact ⟨rfl,support hf v w ha⟩
  · intro w v
    simp [a]

end Fast.Cascade
