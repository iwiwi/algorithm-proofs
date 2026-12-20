module

public import Coord.Play

/-! # Bookkeeping on finite lists -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

variable {α β : Type} {n : Nat}

def ntotal (f : α → Nat) : List α → Nat
  | [] => 0
  | a::l => f a + ntotal f l

theorem ntotal_perm (f : α → Nat) {l k : List α} (h : l.Perm k) : ntotal f l = ntotal f k := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [ntotal,ih]
  | swap => simp only [ntotal]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem ntotal_mono {f g : α → Nat} (l : List α) (h : ∀ a ∈ l, f a ≤ g a) :
    ntotal f l ≤ ntotal g l := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a l ih =>
    exact Nat.add_le_add (h a (.head _)) (ih (fun x hx => h x (.tail _ hx)))

theorem ntotal_const (l : List α) (c : Nat) : ntotal (fun _ => c) l = l.length*c := by
  induction l with
  | nil => simp [ntotal]
  | cons a l ih => simp only [ntotal,List.length_cons,Nat.add_mul,ih]; omega

theorem ntotal_bound {f : α → Nat} {c : Nat} (l : List α) (h : ∀ a, f a ≤ c) :
    ntotal f l ≤ l.length*c :=
  Nat.le_trans (ntotal_mono (g:=fun _ => c) l (fun a _ => h a)) (Nat.le_of_eq (ntotal_const l c))

theorem ntotal_two {f g : Fin n → Nat} {a b : Fin n} (he : a ≠ b) {d : Nat}
    (h : f a + f b + d ≤ g a + g b) (hs : ∀ x, x ≠ a → x ≠ b → f x ≤ g x) :
    ntotal f (List.finRange n) + d ≤ ntotal g (List.finRange n) := by
  have ha := List.perm_cons_erase (List.mem_finRange a)
  have hb : b ∈ (List.finRange n).erase a := by
    simp [List.mem_erase_of_ne (Ne.symm he)]
  have hc := ha.trans ((List.perm_cons_erase hb).cons a)
  rw [ntotal_perm f hc,ntotal_perm g hc]
  have hn := hc.nodup_iff.mp (List.nodup_finRange _)
  simp only [List.nodup_cons,List.mem_cons,not_or] at hn
  have hh := ntotal_mono (f:=f) (g:=g) (((List.finRange n).erase a).erase b)
    (fun x hx => hs x (fun e => hn.1.2 (e ▸ hx)) (fun e => hn.2.1 (e ▸ hx)))
  simp only [ntotal]; omega

theorem rsum_perm (f : α → Rat) {l k : List α} (h : l.Perm k) :
    sumListRat f l = sumListRat f k := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [sumListRat,ih]
  | swap => simp only [sumListRat]; grind
  | trans _ _ h1 h2 => exact h1.trans h2

theorem rsum_map (f : β → Rat) (g : α → β) (l : List α) :
    sumListRat f (l.map g) = sumListRat (fun x => f (g x)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [sumListRat,List.map_cons,ih]

theorem rsum_count (f : Fin n → Rat) (l : List (Fin n)) :
    sumListRat f l = sumFinRat (fun i => (l.count i : Rat)*f i) := by
  induction l with
  | nil =>
    simp only [sumListRat,List.count_nil,show ((0:Nat):Rat)=0 from rfl,Rat.zero_mul,sumFinRat_const,Rat.mul_zero]
  | cons a l ih =>
    rw [sumListRat,ih,sumFinRat_split_one a (fun i => ((a::l).count i : Rat)*f i),
      sumFinRat_split_one a (fun i => (l.count i : Rat)*f i)]
    have he : ∀ i, (if i=a then 0 else ((a::l).count i : Rat)*f i) =
        (if i=a then 0 else (l.count i : Rat)*f i) := by
      intro i; by_cases h : i=a
      · simp [h]
      · rw [List.count_cons_of_ne (Ne.symm h)]
    rw [sumFinRat_congr _ _ he,List.count_cons_self,Rat.natCast_add]; grind

end Coordinated
