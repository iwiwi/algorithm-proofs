module
public import Two.Frontier.BranchLift
public import Two.Billed

@[expose] public section
namespace Two
open Keys

/-- A list of old outputs sufficient on the input set of a sampled image. -/
def Alters (P : Int) (s d : Keys) (f g : Int → Int) :=
  ∀ x, repeats P s x → f x ≠ g x → repeats P d (f x)

/-- A list of old outputs sufficient on the entire line. -/
def ShiftOn (P : Int) (d : Keys) (f g : Int → Int) :=
  ∀ x, f x ≠ g x → repeats P d (f x)

structure Release (P : Int) (d : Keys) (f g : Int → Int) : Prop where
  le : ∀ x, f x ≤ g x
  whereAt : ShiftOn P d f g

variable {P : Int} {s t d : Keys} {f g : Int → Int}

theorem ShiftOn.alters (e : ShiftOn P d f g) (s : Keys) : Alters P s d f g :=
  fun x _ n => e x n

theorem trans_hit (cf : Circle P f) {x : Int} (m : repeats P s x) :
    repeats P (transmit P f s) (f x) :=
  (mem_image ..).mpr ⟨_,m,cf.congr (Int.emod_emod ..)⟩

theorem ShiftOn.adj (hp : 0 < P) (cf : Circle P f) (cg : Circle P g)
    (e : Release P d f g) :
    ShiftOn P (transmit P (Two.adj P f) d) (Two.adj P f) (Two.adj P g) := by
  intro y h
  let x := Two.adj P f y
  have low : Two.adj P g y ≤ x :=
    (adj_le hp cf ..).mpr (Int.le_trans (e.le _) (adj_at hp cg _))
  have le := adj_at hp cf y
  have neq : f x ≠ g x := fun q => h (Int.le_antisymm
    ((adj_le hp cg ..).mpr (q ▸ le)) low)
  have tip : Two.adj P f (f x) = x :=
    Int.le_antisymm ((cf.adjoint hp).mono le) ((adj_le hp cf ..).mpr (Int.le_refl _))
  have u := trans_hit (cf.adjoint hp) (e.whereAt _ neq)
  rw [tip] at u; exact u

theorem Alters.loss (ns : Inside P s) (e : Alters P s d f g) (incl : ∀ x ∈ s, x ∈ t) :
    ((transmit P f s).diff (transmit P g t)).size ≤ d.size := by
  apply card_mono
  intro x u
  obtain ⟨a,b⟩ := (mem_diff ..).mp u
  obtain ⟨y,l,rfl⟩ := (mem_image ..).mp a
  have m : repeats P s y := by rw [repeats,Int.emod_eq_of_lt (ns _ l).1 (ns _ l).2]; exact l
  exact e _ m (fun h => b ((mem_image ..).mpr ⟨y,incl _ l,congrArg (·%P) h.symm⟩))

def bucket (r : Int → Int) (l : List Int) (w : Int) :=
  l.filter (fun x => decide (r x = w))

theorem bucket_sum (r : Int → Int) (l : List Int) (d : Keys) :
    charge d.list (fun w => (bucket r l w).length) ≤ l.length := by
  induction l with
  | nil => simp [bucket]
  | cons x l ih =>
    have h (w : Int) : (bucket r (x::l) w).length =
        (if decide (r x = w) then 1 else 0) + (bucket r l w).length := by
      by_cases e : r x = w <;> simp [bucket,e,Nat.add_comm]
    simp only [h,charge_add,List.length_cons]
    have t : charge d.list (fun w => if decide (r x = w) then 1 else 0) ≤ 1 := by
      by_cases e : r x ∈ d
      · exact Nat.le_of_eq (charge_point d.nodup (fun w => decide (r x = w)) e
          (by simp [eq_comm]) (fun _ => 1))
      · have a := charge_bound (l:=d.list) (f:=fun w => if decide (r x = w) then 1 else 0)
          (k:=0) (by intro w m; have u : r x ≠ w := fun h => e (h ▸ m); simp [u])
        omega
    omega

def gain (P : Int) (s t : Keys) (f g : Int → Int) :=
  (transmit P g t).diff (transmit P f s)

def assign (P : Int) (f g : Int → Int) (y : Int) := f (adj P g y) % P

theorem places (hp : 0 < P) (ns : Inside P s) (nt : Inside P t)
    (cf : Circle P f) (cg : Circle P g) (e : Alters P s d f g)
    {w : Int} (mem : w ∈ d) (wl : 0 ≤ w) (wr : w < P) :
    (newly P w t f g).size ≤ (bucket (assign P f g) ((gain P s t f g).union d).list w).length + 2 := by
  let l := lower P f w
  let r := adj P f w
  let z := bucket (assign P f g) ((gain P s t f g).union d).list w
  apply Nat.le_trans (m:=((z.map (turn P (g r))) ++ [g l,g r]).length) _ (by simp [z])
  apply card_cover
  intro y h
  obtain ⟨x,m,a,rfl⟩ := (mem_newly hp nt cf _).mp h
  have u : l ≤ x := (lower_le hp cf ..).mpr (Int.le_of_eq a.symm)
  have v : x ≤ r := (adj_le hp cf ..).mpr (Int.le_of_eq a)
  by_cases eq : g x = g l ∨ g x = g r
  · simp; grind
  have inside (b : Int) (t : g b = g x) : f b = w := by
    have g₁ := cg.mono u
    have g₂ := cg.mono v
    have b₁ : l ≤ b := Int.le_of_not_gt (fun q => by
      have := cg.mono (Int.le_of_lt q); omega)
    have b₂ : b ≤ r := Int.le_of_not_gt (fun q => by
      have := cg.mono (Int.le_of_lt q); omega)
    exact Int.le_antisymm ((adj_le hp cf ..).mp b₂) ((lower_le hp cf ..).mp b₁)
  have b : g x % P ∈ (gain P s t f g).union d := by
    apply (mem_union ..).mpr
    by_cases k : g x % P ∈ transmit P f s
    · right
      change repeats P (transmit P f s) (g x) at k
      rw [transmit_eq ns cf] at k
      obtain ⟨a',m',r'⟩ := k
      by_cases q : f a' = g a'
      · have b₀ := inside _ (q.symm.trans r')
        rw [← r',b₀,Int.emod_eq_of_lt wl wr]
        exact mem
      · rw [←r']; exact e _ m' q
    · exact .inl ((mem_diff ..).mpr ⟨trans_hit cg m,k⟩)
  have n : assign P f g (g x%P) = w := by
    have p : g (adj P g (g x)) = g x := tip_eq hp cg _
    exact (cf.congr ((cg.adjoint hp).congr (Int.emod_emod ..))).trans (by
      rw [inside _ p,Int.emod_eq_of_lt wl wr])
  have low := cg.mono (show r + -P ≤ l by have := lower_len hp cf w; dsimp [r,l]; omega)
  rw [cg.shift _ _ (Int.dvd_neg.mpr (Int.dvd_refl _))] at low
  have := cg.mono u
  have y := turn_eq (by omega : g r-P < g x) (cg.mono v)
  exact List.mem_append_left _ (List.mem_map.mpr
    ⟨_,List.mem_filter.mpr ⟨b,decide_eq_true n⟩,
      (turn_same _ (Int.emod_emod ..)).trans y⟩)

end Two
