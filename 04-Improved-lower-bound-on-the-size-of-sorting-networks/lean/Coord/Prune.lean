module

-- Adapted from ButterflyBarrierLB, SortForge (MIT, copyright 2026 totomanov).
-- Pinned provenance and license in THIRD_PARTY.md.
public import Coord.Network

@[expose] public section

namespace ButterflyBarrierLB

def swapFin {n : Nat} (a b w : Fin n) : Fin n :=
  if w = a then b else if w = b then a else w

theorem swapFin_involutive {n : Nat} (a b w : Fin n) : swapFin a b (swapFin a b w) = w := by
  unfold swapFin; grind

def relabelNet {k : Nat} (π : Fin k → Fin k) : Net k → Net k
  | [] => []
  | c :: cs => ⟨π c.lo, π c.hi⟩ :: relabelNet π cs

theorem relabelNet_length {k : Nat} (π : Fin k → Fin k) (net : Net k) :
    (relabelNet π net).length = net.length := by
  induction net with
  | nil => rfl
  | cons _ cs ih => simp [relabelNet, ih]

theorem applyNet_relabel {k : Nat} (π inv : Fin k → Fin k)
    (h1 : ∀ i, inv (π i) = i) (_h2 : ∀ i, π (inv i) = i)
    (net : Net k) (u : Fin k → Bool) :
    ∀ i, applyNet (relabelNet π net) u (π i) = applyNet net (fun j => u (π j)) i := by
  induction net generalizing u with
  | nil => intro i; rfl
  | cons c cs ih =>
    intro i; simp only [relabelNet, applyNet]; rw [ih]; congr 1; funext j
    simp only [CE.applyBool]
    have hinj : ∀ a b : Fin k, π a = π b ↔ a = b := fun a b =>
      ⟨fun h => by rw [← h1 a, ← h1 b, h], fun h => by rw [h]⟩
    simp only [hinj]

def splitNet {n k0 k1 : Nat} : Net n → (Fin n → Sum (Fin k0) (Fin k1)) →
    Net k0 × Net k1 × (Fin n → Sum (Fin k0) (Fin k1))
  | [], tag => ([], [], tag)
  | c :: cs, tag =>
    match tag c.lo, tag c.hi with
    | Sum.inl i, Sum.inl j =>
      let (n0, n1, tag') := splitNet cs tag
      (⟨i, j⟩ :: n0, n1, tag')
    | Sum.inr i, Sum.inr j =>
      let (n0, n1, tag') := splitNet cs tag
      (n0, ⟨i, j⟩ :: n1, tag')
    | Sum.inl _, Sum.inr _ =>
      splitNet cs tag
    | Sum.inr _, Sum.inl _ =>
      splitNet cs (fun w => tag (swapFin c.lo c.hi w))

def lift0 {n k0 k1 : Nat} (tag : Fin n → Sum (Fin k0) (Fin k1)) (u0 : Fin k0 → Bool) : Fin n → Bool :=
  fun w => match tag w with | Sum.inl i => u0 i | Sum.inr _ => true

def lift1 {n k0 k1 : Nat} (tag : Fin n → Sum (Fin k0) (Fin k1)) (u1 : Fin k1 → Bool) : Fin n → Bool :=
  fun w => match tag w with | Sum.inl _ => false | Sum.inr j => u1 j

def tagColor {n k0 k1 : Nat} (tag : Fin n → Sum (Fin k0) (Fin k1)) : Fin n → Bool :=
  fun w => match tag w with | Sum.inl _ => false | Sum.inr _ => true

theorem splitNet_spec {n k0 k1 : Nat} (net : Net n) (tag : Fin n → Sum (Fin k0) (Fin k1))
    (hinj : ∀ w1 w2, tag w1 = tag w2 → w1 = w2) :
    let (n0, n1, tag') := splitNet net tag
    (∀ w1 w2, tag' w1 = tag' w2 → w1 = w2) ∧
    (tagColor tag' = applyNet net (tagColor tag)) ∧
    (n0.length + n1.length + collisions net (tagColor tag) = net.length) ∧
    (∀ u0, applyNet net (lift0 tag u0) = lift0 tag' (applyNet n0 u0)) ∧
    (∀ u1, applyNet net (lift1 tag u1) = lift1 tag' (applyNet n1 u1)) := by
  induction net generalizing tag with
  | nil => exact ⟨hinj, rfl, by simp [collisions], fun _ => rfl, fun _ => rfl⟩
  | cons c cs ih =>
    simp only [splitNet, applyNet, collisions]
    cases hlo : tag c.lo with
    | inl i =>
      cases hhi : tag c.hi with
      | inl j =>
        have hcol : c.applyBool (tagColor tag) = tagColor tag := by
          funext w; simp only [CE.applyBool, tagColor, hlo, hhi]
          by_cases hw1 : w = c.lo
          · subst hw1; simp [hlo]
          · by_cases hw2 : w = c.hi
            · subst hw2; simp [hw1, hhi]
            · simp [hw1, hw2]
        have hnc : ¬(tagColor tag c.lo ≠ tagColor tag c.hi) := by simp [tagColor, hlo, hhi]
        have hl0 : ∀ u0, c.applyBool (lift0 tag u0) = lift0 tag (CE.applyBool ⟨i, j⟩ u0) := by
          intro u0; funext w; simp only [CE.applyBool, lift0, hlo, hhi]
          by_cases hw1 : w = c.lo
          · subst hw1; simp [hlo]
          · by_cases hw2 : w = c.hi
            · subst hw2
              have hij : j ≠ i := fun h => hw1 (hinj _ _ (by rw [hlo, hhi, h]))
              simp [hw1, hhi, hij]
            · cases htw : tag w with
              | inl m =>
                have hm1 : m ≠ i := fun h => hw1 (hinj _ _ (by rw [htw, hlo, h]))
                have hm2 : m ≠ j := fun h => hw2 (hinj _ _ (by rw [htw, hhi, h]))
                simp [hw1, hw2, hm1, hm2]
              | inr _ => simp [hw1, hw2]
        have hl1 : ∀ u1, c.applyBool (lift1 tag u1) = lift1 tag u1 := by
          intro u1; funext w; simp only [CE.applyBool, lift1, hlo, hhi]
          by_cases hw1 : w = c.lo
          · subst hw1; simp [hlo]
          · by_cases hw2 : w = c.hi
            · subst hw2; simp [hw1, hhi]
            · simp [hw1, hw2]
        rcases ih tag hinj with ⟨hinj', htc, hlen, hsim0, hsim1⟩
        refine ⟨hinj', by rw [hcol, htc], ?_, ?_, ?_⟩
        · simp only [hnc, ↓reduceIte, Nat.zero_add, hcol, List.length_cons]; omega
        · intro u0; simp only [applyNet]; rw [hl0, hsim0]
        · intro u1; rw [hl1, hsim1]
      | inr j =>
        have hcol : c.applyBool (tagColor tag) = tagColor tag := by
          funext w; simp only [CE.applyBool, tagColor, hlo, hhi]
          by_cases hw1 : w = c.lo
          · subst hw1; simp [hlo]
          · by_cases hw2 : w = c.hi
            · subst hw2; simp [hw1, hhi]
            · simp [hw1, hw2]
        have hl0 : ∀ u0, c.applyBool (lift0 tag u0) = lift0 tag u0 := by
          intro u0; funext w; simp only [CE.applyBool, lift0, hlo, hhi]
          by_cases hw1 : w = c.lo
          · subst hw1; simp [hlo]
          · by_cases hw2 : w = c.hi
            · subst hw2; simp [hw1, hhi]
            · simp [hw1, hw2]
        have hl1 : ∀ u1, c.applyBool (lift1 tag u1) = lift1 tag u1 := by
          intro u1; funext w; simp only [CE.applyBool, lift1, hlo, hhi]
          by_cases hw1 : w = c.lo
          · subst hw1; simp [hlo]
          · by_cases hw2 : w = c.hi
            · subst hw2; simp [hw1, hhi]
            · simp [hw1, hw2]
        rcases ih tag hinj with ⟨hinj', htc, hlen, hsim0, hsim1⟩
        refine ⟨hinj', by rw [hcol, htc], ?_, ?_, ?_⟩
        · simp [tagColor, hlo, hhi, hcol]; omega
        · intro u0; rw [hl0, hsim0]
        · intro u1; rw [hl1, hsim1]
    | inr i =>
      cases hhi : tag c.hi with
      | inl j =>
        let tagS := fun w => tag (swapFin c.lo c.hi w)
        have hinjS : ∀ w1 w2, tagS w1 = tagS w2 → w1 = w2 := fun w1 w2 h => by
          have hs := hinj _ _ h
          have := congrArg (swapFin c.lo c.hi) hs
          simpa [swapFin_involutive] using this
        have hcol : c.applyBool (tagColor tag) = tagColor tagS := by
          funext w; simp only [CE.applyBool, tagColor, tagS, swapFin, hlo, hhi]
          by_cases hw1 : w = c.lo
          · subst hw1; simp [hhi]
          · by_cases hw2 : w = c.hi
            · subst hw2; simp [hw1, hlo]
            · simp [hw1, hw2]
        have hl0 : ∀ u0, c.applyBool (lift0 tag u0) = lift0 tagS u0 := by
          intro u0; funext w; simp only [CE.applyBool, lift0, tagS, swapFin, hlo, hhi]
          by_cases hw1 : w = c.lo
          · subst hw1; simp [hhi]
          · by_cases hw2 : w = c.hi
            · subst hw2; simp [hw1, hlo]
            · simp [hw1, hw2]
        have hl1 : ∀ u1, c.applyBool (lift1 tag u1) = lift1 tagS u1 := by
          intro u1; funext w; simp only [CE.applyBool, lift1, tagS, swapFin, hlo, hhi]
          by_cases hw1 : w = c.lo
          · subst hw1; simp [hhi]
          · by_cases hw2 : w = c.hi
            · subst hw2; simp [hw1, hlo]
            · simp [hw1, hw2]
        rcases ih tagS hinjS with ⟨hinj', htc, hlen, hsim0, hsim1⟩
        refine ⟨hinj', by rw [hcol, htc], ?_, ?_, ?_⟩
        · simp [tagColor, hlo, hhi, hcol, tagS]; simp only [tagS] at hlen; omega
        · intro u0; rw [hl0, hsim0]
        · intro u1; rw [hl1, hsim1]
      | inr j =>
        have hcol : c.applyBool (tagColor tag) = tagColor tag := by
          funext w; simp only [CE.applyBool, tagColor, hlo, hhi]
          by_cases hw1 : w = c.lo
          · subst hw1; simp [hlo]
          · by_cases hw2 : w = c.hi
            · subst hw2; simp [hw1, hhi]
            · simp [hw1, hw2]
        have hnc : ¬(tagColor tag c.lo ≠ tagColor tag c.hi) := by simp [tagColor, hlo, hhi]
        have hl0 : ∀ u0, c.applyBool (lift0 tag u0) = lift0 tag u0 := by
          intro u0; funext w; simp only [CE.applyBool, lift0, hlo, hhi]
          by_cases hw1 : w = c.lo
          · subst hw1; simp [hlo]
          · by_cases hw2 : w = c.hi
            · subst hw2; simp [hw1, hhi]
            · simp [hw1, hw2]
        have hl1 : ∀ u1, c.applyBool (lift1 tag u1) = lift1 tag (CE.applyBool ⟨i, j⟩ u1) := by
          intro u1; funext w; simp only [CE.applyBool, lift1, hlo, hhi]
          by_cases hw1 : w = c.lo
          · subst hw1; simp [hlo]
          · by_cases hw2 : w = c.hi
            · subst hw2
              have hij : j ≠ i := fun h => hw1 (hinj _ _ (by rw [hlo, hhi, h]))
              simp [hw1, hhi, hij]
            · cases htw : tag w with
              | inl _ => simp [hw1, hw2]
              | inr m =>
                have hm1 : m ≠ i := fun h => hw1 (hinj _ _ (by rw [htw, hlo, h]))
                have hm2 : m ≠ j := fun h => hw2 (hinj _ _ (by rw [htw, hhi, h]))
                simp [hw1, hw2, hm1, hm2]
        rcases ih tag hinj with ⟨hinj', htc, hlen, hsim0, hsim1⟩
        refine ⟨hinj', by rw [hcol, htc], ?_, ?_, ?_⟩
        · simp only [hnc, ↓reduceIte, Nat.zero_add, hcol, List.length_cons]; omega
        · intro u0; rw [hl0, hsim0]
        · intro u1; simp only [applyNet]; rw [hl1, hsim1]

def mkInitTag {n : Nat} (x : Fin n → Bool) :
    { tag : Fin n → Sum (Fin (n - countOnes x)) (Fin (countOnes x)) //
      (∀ w1 w2, tag w1 = tag w2 → w1 = w2) ∧ tagColor tag = x } := by
  let cnt0 (m : Nat) : Nat := ((List.finRange n).take m).foldr (fun i acc => (if x i then 0 else 1) + acc) 0
  let cnt1 (m : Nat) : Nat := ((List.finRange n).take m).foldr (fun i acc => (if x i then 1 else 0) + acc) 0
  have htake_succ : ∀ (m : Nat) (hm : m < n),
      (List.finRange n).take (m + 1) = (List.finRange n).take m ++ [⟨m, hm⟩] := by
    intro m hm
    rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hm)]
    simp [List.getElem_finRange]
  have hstep : ∀ (m : Nat) (hm : m < n),
      cnt0 (m + 1) = cnt0 m + (if x ⟨m, hm⟩ then 0 else 1) ∧
      cnt1 (m + 1) = cnt1 m + (if x ⟨m, hm⟩ then 1 else 0) := by
    intro m hm
    have hfold_app : ∀ (f : Fin n → Nat) (l : List (Fin n)) (a : Fin n),
        (l ++ [a]).foldr (fun i acc => f i + acc) 0 = l.foldr (fun i acc => f i + acc) 0 + f a := by
      intro f l a; induction l with
      | nil => simp
      | cons z zs ih => simp only [List.cons_append, List.foldr_cons, ih]; omega
    exact ⟨by simp only [cnt0, htake_succ m hm, hfold_app],
           by simp only [cnt1, htake_succ m hm, hfold_app]⟩
  have htot1 : cnt1 n = countOnes x := by
    simp only [cnt1, countOnes, List.take_of_length_le (Nat.le_of_eq (@List.length_finRange n))]
  have htot01 : cnt0 n + cnt1 n = n := by
    simp only [cnt0, cnt1, List.take_of_length_le (Nat.le_of_eq (@List.length_finRange n))]
    suffices ∀ l : List (Fin n),
        l.foldr (fun i acc => (if x i then 0 else 1) + acc) 0 +
        l.foldr (fun i acc => (if x i then 1 else 0) + acc) 0 = l.length by
      have := this (List.finRange n); rwa [List.length_finRange] at this
    intro l; induction l with
    | nil => simp
    | cons z zs ih => simp only [List.foldr_cons, List.length_cons]; cases x z <;> simp <;> omega
  have hmono0 : ∀ a b, a ≤ b → b ≤ n → cnt0 a ≤ cnt0 b := by
    intro a b hab hbn; induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; exact Nat.le_refl _
    | succ k ih =>
      by_cases h : a = k + 1
      · subst h; exact Nat.le_refl _
      · have := ih (by omega) (by omega); have hs := (hstep k (by omega)).1; omega
  have hmono1 : ∀ a b, a ≤ b → b ≤ n → cnt1 a ≤ cnt1 b := by
    intro a b hab hbn; induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; exact Nat.le_refl _
    | succ k ih =>
      by_cases h : a = k + 1
      · subst h; exact Nat.le_refl _
      · have := ih (by omega) (by omega); have hs := (hstep k (by omega)).2; omega
  refine ⟨fun w =>
    if hx : x w = false then
      Sum.inl ⟨cnt0 w.val, by
        have hs := (hstep w.val w.isLt).1
        have hm := hmono0 (w.val + 1) n (by omega) (Nat.le_refl n)
        simp only [Fin.eta, hx, Bool.false_eq_true, ↓reduceIte] at hs; omega⟩
    else
      Sum.inr ⟨cnt1 w.val, by
        have hs := (hstep w.val w.isLt).2
        have hm := hmono1 (w.val + 1) n (by omega) (Nat.le_refl n)
        have hxt : x w = true := by cases h : x w <;> simp_all
        simp only [Fin.eta, hxt, ↓reduceIte] at hs; omega⟩, ?_, ?_⟩
  · intro w1 w2 heq
    by_cases h1 : x w1 = false <;> by_cases h2 : x w2 = false
    · simp only [h1, h2, ↓reduceDIte, Sum.inl.injEq, Fin.mk.injEq] at heq
      exact Classical.byContradiction fun hne => by
        by_cases hlt : w1.val < w2.val
        · have hs := (hstep w1.val w1.isLt).1
          have hm := hmono0 (w1.val + 1) w2.val (by omega) (by omega)
          simp only [Fin.eta, h1, Bool.false_eq_true, ↓reduceIte] at hs; omega
        · have hgt : w2.val < w1.val := by have : w1.val ≠ w2.val := fun h => hne (Fin.ext h); omega
          have hs := (hstep w2.val w2.isLt).1
          have hm := hmono0 (w2.val + 1) w1.val (by omega) (by omega)
          simp only [Fin.eta, h2, Bool.false_eq_true, ↓reduceIte] at hs; omega
    · simp only [h1, h2, ↓reduceDIte] at heq; cases heq
    · simp only [h1, h2, ↓reduceDIte] at heq; cases heq
    · simp [h1, h2] at heq
      have h1t : x w1 = true := by cases h : x w1 <;> simp_all
      have h2t : x w2 = true := by cases h : x w2 <;> simp_all
      exact Classical.byContradiction fun hne => by
        by_cases hlt : w1.val < w2.val
        · have hs := (hstep w1.val w1.isLt).2
          have hm := hmono1 (w1.val + 1) w2.val (by omega) (by omega)
          simp only [Fin.eta, h1t, ↓reduceIte] at hs; omega
        · have hgt : w2.val < w1.val := by have : w1.val ≠ w2.val := fun h => hne (Fin.ext h); omega
          have hs := (hstep w2.val w2.isLt).2
          have hm := hmono1 (w2.val + 1) w1.val (by omega) (by omega)
          simp only [Fin.eta, h2t, ↓reduceIte] at hs; omega
  · funext w; simp only [tagColor]
    by_cases hx : x w = false
    · simp [hx]
    · have hxt : x w = true := by cases h : x w <;> simp_all
      simp [hxt]

theorem fin_inj_bijective {k : Nat} (f : Fin k → Fin k) (hinj : ∀ a b, f a = f b → a = b) :
    ∃ inv : Fin k → Fin k, (∀ i, inv (f i) = i) ∧ (∀ i, f (inv i) = i) := by
  have hnodup_map : ∀ (l : List (Fin k)), l.Nodup → (l.map f).Nodup := by
    intro l; induction l with
    | nil => intro _; exact List.nodup_nil
    | cons a as iha =>
      intro hnd; rcases List.nodup_cons.mp hnd with ⟨ha, has⟩
      refine List.nodup_cons.mpr ⟨fun hmem => ?_, iha has⟩
      rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
      exact ha (hinj b a hfb ▸ hb)
  have hsurj : ∀ y : Fin k, ∃ x : Fin k, f x = y := by
    intro y
    have hnodup : ((List.finRange k).map f).Nodup := hnodup_map _ (List.nodup_finRange k)
    have hmem : y ∈ (List.finRange k).map f := by
      exact Classical.byContradiction fun hnot => by
        have hnd2 : (y :: (List.finRange k).map f).Nodup := List.nodup_cons.mpr ⟨hnot, hnodup⟩
        have hsub : ∀ z ∈ y :: (List.finRange k).map f, z ∈ List.finRange k := fun z _ => List.mem_finRange z
        have hle : (y :: (List.finRange k).map f).length ≤ (List.finRange k).length := by
          suffices ∀ (l1 l2 : List (Fin k)), l1.Nodup → (∀ z ∈ l1, z ∈ l2) → l1.length ≤ l2.length from
            this _ _ hnd2 hsub
          intro l1; induction l1 with
          | nil => intro _ _ _; exact Nat.zero_le _
          | cons a as iha =>
            intro l2 hnd hs
            rcases List.nodup_cons.mp hnd with ⟨hanot, has⟩
            have ha2 : a ∈ l2 := hs a (List.mem_cons_self ..)
            have hle' := iha (l2.erase a) has fun z hz => by
              have hza : z ≠ a := fun h => hanot (h ▸ hz)
              exact (List.mem_erase_of_ne hza).mpr (hs z (List.mem_cons_of_mem a hz))
            have hlen : (l2.erase a).length + 1 = l2.length := by
              rw [List.length_erase_of_mem ha2]
              have : 0 < l2.length := List.length_pos_of_mem ha2; omega
            simp only [List.length_cons]; omega
        simp at hle; omega
    rcases List.mem_map.mp hmem with ⟨x, _, hfx⟩
    exact ⟨x, hfx⟩
  let inv : Fin k → Fin k := fun y => Classical.choose (hsurj y)
  exact ⟨inv, fun x => hinj _ _ (Classical.choose_spec (hsurj (f x))), fun y => Classical.choose_spec (hsurj y)⟩

theorem binomial_pruning {n : Nat} (net : Net n) (hsort : Sorts n net) (x : Fin n → Bool) :
    ∃ (net0 : Net (n - countOnes x)) (net1 : Net (countOnes x)),
      Sorts (n - countOnes x) net0 ∧ Sorts (countOnes x) net1 ∧
      net0.length + net1.length + collisions net x = net.length := by
  let k1 := countOnes x
  let k0 := n - k1
  have hk1_le : k1 ≤ n := countOnes_le x
  obtain ⟨tag, hinj, hcol⟩ := mkInitTag x
  have hspec := splitNet_spec net tag hinj
  rcases hsplit : splitNet net tag with ⟨n0, n1, tag'⟩
  rw [hsplit] at hspec
  rcases hspec with ⟨hinj', htc, hlen, hsim0, hsim1⟩
  rw [hcol] at htc hlen
  have hout_c : countOnes (applyNet net x) = k1 := countOnes_applyNet net x
  have hleft : ∀ j : Fin k0, ∃ i : Fin k0, tag' ⟨j.val, by omega⟩ = Sum.inl i := by
    intro j
    have hfalse : applyNet net x ⟨j.val, by omega⟩ = false := by
      have hiff := sorted_iff_countOnes (hsort x) ⟨j.val, by omega⟩
      rw [hout_c] at hiff
      cases hv : applyNet net x ⟨j.val, by omega⟩
      · rfl
      · exfalso; have hle := hiff.mp hv; simp only at hle; have := j.isLt; omega
    have htc' := congrFun htc ⟨j.val, by omega⟩
    rw [hfalse] at htc'
    cases ht : tag' ⟨j.val, by omega⟩ with
    | inl i => exact ⟨i, rfl⟩
    | inr _ => simp [tagColor, ht] at htc'
  have hright : ∀ j : Fin k1, ∃ i : Fin k1, tag' ⟨k0 + j.val, by omega⟩ = Sum.inr i := by
    intro j
    have htrue : applyNet net x ⟨k0 + j.val, by omega⟩ = true := by
      have hiff := sorted_iff_countOnes (hsort x) ⟨k0 + j.val, by omega⟩
      rw [hout_c] at hiff
      exact hiff.mpr (by show n ≤ k0 + j.val + k1; omega)
    have htc' := congrFun htc ⟨k0 + j.val, by omega⟩
    rw [htrue] at htc'
    cases ht : tag' ⟨k0 + j.val, by omega⟩ with
    | inl _ => simp [tagColor, ht] at htc'
    | inr i => exact ⟨i, rfl⟩
  let f0 : Fin k0 → Fin k0 := fun j => Classical.choose (hleft j)
  have hf0_spec : ∀ j, tag' ⟨j.val, by omega⟩ = Sum.inl (f0 j) := fun j => Classical.choose_spec (hleft j)
  have hf0_inj : ∀ a b, f0 a = f0 b → a = b := fun a b h => by
    have heq := hinj' ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ (by rw [hf0_spec, hf0_spec, h])
    exact Fin.ext (Fin.mk.inj heq)
  obtain ⟨π0, hπ0_1, hπ0_2⟩ := fin_inj_bijective f0 hf0_inj
  let f1 : Fin k1 → Fin k1 := fun j => Classical.choose (hright j)
  have hf1_spec : ∀ j, tag' ⟨k0 + j.val, by omega⟩ = Sum.inr (f1 j) := fun j => Classical.choose_spec (hright j)
  have hf1_inj : ∀ a b, f1 a = f1 b → a = b := fun a b h => by
    have heq := hinj' ⟨k0 + a.val, by omega⟩ ⟨k0 + b.val, by omega⟩ (by rw [hf1_spec, hf1_spec, h])
    have : k0 + a.val = k0 + b.val := Fin.mk.inj heq
    exact Fin.ext (by omega)
  obtain ⟨π1, hπ1_1, hπ1_2⟩ := fin_inj_bijective f1 hf1_inj
  refine ⟨relabelNet π0 n0, relabelNet π1 n1, ?_, ?_, ?_⟩
  · intro u0 j1 j2 hj h1
    have h1' : applyNet n0 (fun i => u0 (π0 i)) (f0 j1) = true := by
      have := applyNet_relabel π0 f0 hπ0_2 hπ0_1 n0 u0 (f0 j1)
      rw [hπ0_1 j1, h1] at this; exact this.symm
    have h2' : applyNet n0 (fun i => u0 (π0 i)) (f0 j2) = true := by
      have hnet_sort := hsort (lift0 tag (fun i => u0 (π0 i))) ⟨j1.val, by omega⟩ ⟨j2.val, by omega⟩ hj
      rw [hsim0] at hnet_sort; simp only [lift0, hf0_spec] at hnet_sort
      exact hnet_sort h1'
    have := applyNet_relabel π0 f0 hπ0_2 hπ0_1 n0 u0 (f0 j2)
    rwa [hπ0_1 j2, h2'] at this
  · intro u1 j1 j2 hj h1
    have h1' : applyNet n1 (fun i => u1 (π1 i)) (f1 j1) = true := by
      have := applyNet_relabel π1 f1 hπ1_2 hπ1_1 n1 u1 (f1 j1)
      rw [hπ1_1 j1, h1] at this; exact this.symm
    have h2' : applyNet n1 (fun i => u1 (π1 i)) (f1 j2) = true := by
      have hnet_sort := hsort (lift1 tag (fun i => u1 (π1 i))) ⟨k0 + j1.val, by omega⟩ ⟨k0 + j2.val, by omega⟩
        (show k0 + j1.val ≤ k0 + j2.val from Nat.add_le_add_left hj k0)
      rw [hsim1] at hnet_sort; simp only [lift1, hf1_spec] at hnet_sort
      exact hnet_sort h1'
    have := applyNet_relabel π1 f1 hπ1_2 hπ1_1 n1 u1 (f1 j2)
    rwa [hπ1_1 j2, h2'] at this
  · rw [relabelNet_length, relabelNet_length]; exact hlen

end ButterflyBarrierLB
