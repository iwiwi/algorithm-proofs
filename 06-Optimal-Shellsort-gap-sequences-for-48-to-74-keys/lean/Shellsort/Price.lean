module

public import Shellsort.Arithmetic
public import Shellsort.Charges

/-!
# Parallel computation of the prices of all nine possible residues

Work back from the last pass. For one residue the next position is the tip
of its packed chain, regardless of the old position within that chain.
-/

@[expose] public section
namespace Shellsort.Price

open Planes Rank

/-- Name the intermediate values by position so reduction can share them. -/
def memo {α : Type} (n : Nat) (blank : α) (f : Nat → α) : Nat → α :=
  let l := (List.range n).map f
  fun j => l[j]?.getD blank

theorem memo_of_lt {α : Type} {n j : Nat} {blank : α} {f : Nat → α} (hj : j < n) :
    memo n blank f j = f j := by
  simp [memo,List.getElem?_map,List.getElem?_range hj]

abbrev Board := Nat → Nat
abbrev Cells := Nat → Word

def measure (h : Nat) (V : Board) : Cells := memo h [] fun r =>
  tally 4 ((positions 48 h r).map V)

def paint (d h : Nat) (C : Cells) : Board := memo 48 0 fun p =>
  above (C (p%h)) (constant 4 d (p/h))

def single (d h : Nat) (V : Board) (p : Nat) : Word :=
  let flags := (positions p h (p % h)).map V
  tally 6 (orAll flags :: flags.map (cut d))

def sample (h : Nat) (V : Board) (F : Cells) : Cells := memo h [] fun r =>
  (positions 48 h r).foldl (fun t p => muxWord (V p) (F p) t) (F r)

def extendPrices (d h : Nat) (before after : Board) (laterFees : Cells) : Cells :=
  let t := sample h after laterFees
  memo 48 [] fun p => addWord (single d h before p) (t (p%h))

def prices (d : Nat) (C : Cells) : Cells :=
  let A := paint d 9 C
  let B := paint d 7 (measure 7 A)
  let D := paint d 4 (measure 4 B)
  let f₁ := memo 48 [] (single d 1 D)
  let f₄ := extendPrices d 4 B D f₁
  let f₇ := extendPrices d 7 A B f₄
  sample 9 A f₇

variable {i d h w : Nat} {V : Board} {C : Cells} {M : Mark} {c : Counts}

def Depicts (i : Nat) (V : Board) (M : Mark) : Prop :=
  ∀ j < 48, bit i (V j) = M j

def Represents (i n : Nat) (F : Cells) (f : Counts) : Prop :=
  ∀ j < n, val i (F j) = f j

def Width (n w : Nat) (F : Cells) : Prop :=
  ∀ j < n, (F j).length = w

theorem mass_eq (hv : Depicts i V M) (l : List Nat) (hl : ∀ p ∈ l, p < 48) :
    pop i (l.map V) = mass M l := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,pop,hv p (hl p (by simp)),ih (by grind)]
    cases hp : M p <;> simp [mass,hp,Nat.add_comm]

theorem measure_correct (hv : Depicts i V M) (hh : h = 4 ∨ h = 7) :
    Represents i h (measure h V) (counts h M) := by
  intro r hr
  have hp : 0 < h := by omega
  have hm := mass_eq hv (positions 48 h r)
    (fun _ ht => ((mem_positions hp hr).mp ht).1)
  unfold measure
  rw [memo_of_lt hr,tally_eq,hm]
  · rfl
  · have hl := pop_le i ((positions 48 h r).map V)
    rw [List.length_map,pos_len] at hl
    rcases hh with rfl|rfl <;> omega

theorem paint_correct (hd : bit i d = true) (hc : Represents i h C c) (hh : 4 ≤ h) :
    Depicts i (paint d h C) (packed h c) := by
  intro p hp
  have ht : p / h ≤ p / 4 := Nat.div_le_div_left hh (by decide)
  unfold paint packed
  rw [memo_of_lt hp]
  apply Bool.eq_iff_iff.mpr
  rw [above_true,hc _ (Nat.mod_lt _ (by omega)),const_val _ _ _ hd (by omega)]
  simp

theorem pop_cut (hd : bit i d = true) (l : List Nat) :
    pop i (l.map (cut d)) + pop i l = l.length := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,pop,pop,bit_cut,hd,List.length_cons]
    cases bit i p <;> simp <;> omega

@[simp] theorem width_single (d h : Nat) (V : Board) (p : Nat) :
    (single d h V p).length = 6 := by simp [single]

theorem single_correct (hd : bit i d = true) (hv : Depicts i V M)
    (hp : 0 < h) : Represents i 48 (single d h V) (fee h M) := by
  intro p hlt
  let l := (positions p h (p%h)).map V
  have hm : pop i l = mass M (positions p h (p%h)) :=
    mass_eq hv _ (fun j hj => Nat.lt_trans ((mem_positions hp (Nat.mod_lt _ hp)).mp hj).1 hlt)
  have hl : l.length = p/h := by rw [show l = _ from rfl,List.length_map,earlier_length _ hp]
  have hz := pop_cut hd l
  have hbit := orAll_false i l
  have ht := Nat.div_le_self p h
  change val i (tally 6 (orAll l :: l.map (cut d))) = p/h - (mass M _ - 1)
  rw [tally_eq,pop,←hm]
  · cases hb : bit i (orAll l) <;> simp [hb] at hbit ⊢ <;> omega
  · have hh := pop_le i (orAll l :: l.map (cut d))
    rw [List.length_cons,List.length_map] at hh
    omega

theorem sample_correct {F : Cells} {f : Counts}
    (hv : Depicts i V (packed h c)) (hf : Represents i 48 F f)
    (hw : Width 48 w F) (hfit : Fits h c) (hp : 0 < h) (hn : h ≤ 48) :
    Represents i h (sample h V F) (fun r => f (tip h c r)) ∧
    Width h w (sample h V F) := by
  have aux (r : Nat) (hr : r < h) :
      let out := sample h V F r
      val i out = f (tip h c r) ∧ out.length = w := by
    let ps (k : Nat) := (List.range k).map (fun j => r + h*j)
    let init (k : Nat) :=
      (ps k).foldl (fun t p => muxWord (V p) (F p) t) (F r)
    have good (k : Nat) (hk : k ≤ (48+(h-1)-r)/h) :
        val i (init k) = f (r+h*(min k (c r) - 1)) ∧ (init k).length = w := by
      induction k with
      | zero =>
        have hr' : r < 48 := by omega
        simpa [init,ps] using And.intro (hf r hr') (hw r hr')
      | succ k ih =>
        have ht : r+h*k < 48 := (positions_lt hp).mp hk
        obtain ⟨he,hl⟩ := ih (by omega)
        have ha : bit i (V (r+h*k)) = decide (k < c r) := by
          rw [hv _ ht,packed,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr,
              Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hr,Nat.zero_add]
        have hs : init (k+1) = muxWord (V (r+h*k)) (F (r+h*k)) (init k) := by
          simp [init,ps,List.range_succ]
        rw [hs,val_muxWord _ _ _ _ ((hw _ ht).trans hl.symm),
          muxWord_length,hw _ ht,hl,hf _ ht,he,ha]
        by_cases hc : k < c r
        · rw [Nat.min_eq_left hc]
          simp [hc]
        · rw [Nat.min_eq_right (by omega : c r ≤ k),Nat.min_eq_right (by omega : c r ≤ k+1)]
          simp [hc]
    have hc := hfit r hr
    rw [pos_len] at hc
    have hi := good _ (Nat.le_refl _)
    rw [Nat.min_eq_right hc] at hi
    simp only [sample,memo_of_lt hr]
    exact hi
  exact ⟨fun r hr => (aux r hr).1,fun r hr => (aux r hr).2⟩

theorem extend_correct {F : Cells} {f : Counts} {U : Board}
    (hd : bit i d = true) (hv : Depicts i V M)
    (hu : Depicts i U (packed h (counts h M))) (hf : Represents i 48 F f)
    (hw : Width 48 w F) (hp : 0 < h) (hn : h ≤ 48) (hw' : 6 ≤ w) :
    Represents i 48 (extendPrices d h V U F)
      (fun p => fee h M p + f (tip h (counts h M) (p%h))) ∧
    Width 48 (w+1) (extendPrices d h V U F) := by
  have ht := sample_correct hu hf hw (fits_counts _ _) hp hn
  constructor
  · intro p hlt
    unfold extendPrices
    rw [memo_of_lt hlt,val_addWord,single_correct hd hv hp p hlt,ht.1 _ (Nat.mod_lt p hp)]
  · intro p hlt
    unfold extendPrices
    rw [memo_of_lt hlt,addWord_length,width_single,ht.2 _ (Nat.mod_lt p hp)]
    omega

theorem prices_correct (hd : bit i d = true) (hc : Represents i 9 C c)
    (hfit : Fits 9 c) : Represents i 9 (prices d C) (later c) := by
  have ha := paint_correct hd hc (by decide)
  have hb := paint_correct hd (measure_correct ha (h:=7) (.inr rfl)) (by decide)
  have hd' := paint_correct hd (measure_correct hb (h:=4) (.inl rfl)) (by decide)
  let D := paint d 4 (measure 4 (paint d 7 (measure 7 (paint d 9 C))))
  let f₁ := memo 48 [] (single d 1 D)
  have h₁ : Represents i 48 f₁
      (fee 1 (packed 4 (counts 4 (packed 7 (counts 7 (packed 9 c)))))) := by
    intro j hj
    unfold f₁
    rw [memo_of_lt hj]
    exact single_correct hd hd' (by decide) j hj
  have w₁ : Width 48 6 f₁ := by
    intro j hj
    unfold f₁
    rw [memo_of_lt hj,width_single]
  have h₄ := extend_correct hd hb hd' h₁ w₁ (by decide) (by decide) (by decide)
  have h₇ := extend_correct hd ha hb h₄.1 h₄.2 (by decide) (by decide) (by decide)
  exact (sample_correct ha h₇.1 h₇.2 hfit (by decide) (by decide)).1

end Shellsort.Price
