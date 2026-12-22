module

public import RangeMode.SiftFormat

@[expose] public section

namespace RangeMode.Sift
open Probe Packed Thin Digits Deep Fringe Ladder

def row (n : Nat) (f : Mask) (g : Nat) :=
  (List.range n).filter fun k => f (g*n+k)

theorem row_range (n : Nat) (f : Mask) (g : Nat) : Range n (row n f g) :=
  ⟨List.pairwise_lt_range.filter _,fun _ hx => List.mem_range.mp (List.mem_filter.mp hx).1⟩

theorem list_count (n : Nat) (f : Mask) :
    ((List.range n).filter f).length = weight n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.length_append,ih]
    change _ = weight n f + bit (f n)
    cases h : f n <;> simp [h,bit]

theorem row_count (n : Nat) (f : Mask) (g : Nat) :
    (row n f g).length = weight n (fun k => f (g*n+k)) := list_count ..

theorem row_sum (n q : Nat) (f : Mask) :
    total q (fun g => (row n f g).length) = weight (q*n) f := by
  induction q with
  | zero => rw [Nat.zero_mul]; rfl
  | succ q ih =>
    rw [total,ih,row_count,Nat.succ_mul,weight,weight,weight,Mix.total_plus]

def lift (d : Nat) (xs : List Nat) := xs.map fun x => d+x
def portion (n : Nat) (S test : Mask) (g : Nat) :=
  (row n S g).filter (fun x => test (g*n+x))

theorem halves_row (n : Nat) (S test : Mask) (g : Nat) :
    row (n+n) (fun i => S i && test i) g =
    portion n S test (2*g) ++ lift n (portion n S test (2*g+1)) := by
  have ha : 2*g*n = g*(n+n) := by rw [← Nat.two_mul]; ac_rfl
  have hb : (2*g+1)*n = g*(n+n)+n := by rw [Nat.succ_mul,ha]
  simp only [row,List.range_add,List.filter_append,List.filter_map,portion,lift,
    List.filter_filter,Function.comp_def,ha,hb,Nat.add_assoc]
  simp only [Bool.and_comm]

namespace Format

abbrev Tape := List Nat
def contents (p : Format) (w : Tape) := w.flatMap p.read
def Valid (p : Format) (xs : List Nat) (w : Tape) : Prop :=
  (∀ c ∈ w, c < p.size) ∧ p.contents w = xs ∧ w.length*p.a ≤ xs.length+p.a

def split (p : Format) : Nat → List Nat → Tape
  | 0, _ => []
  | s+1, xs =>
    if xs.isEmpty then []
    else p.code (xs.take p.a) :: p.split s (xs.drop p.a)

theorem split_ok {p : Format} {s : Nat} {xs : List Nat} (h : Range p.n xs)
    (hs : xs.length ≤ s) : p.Valid xs (p.split s xs) := by
  induction s generalizing xs with
  | zero => simp [show xs=[] by simpa using hs,split,Valid,contents]
  | succ s ih =>
    rw [split]
    split
    · rename_i he; simp [List.isEmpty_iff.mp he,Valid,contents]
    · rename_i hn
      have hl : (xs.take p.a).length ≤ p.a := by rw [List.length_take]; omega
      have hp := p.ha
      have hh : (xs.drop p.a).length ≤ s := by rw [List.length_drop]; omega
      obtain ⟨h₁,h₂,h₃⟩ := ih (h.drop p.a) hh
      refine ⟨?_,?_,?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hf
        · exact code_lt hl
        · exact h₁ _ hf
      · unfold contents at *
        rw [List.flatMap_cons,decode hl (h.take _),h₂,List.take_append_drop]
      · rw [List.length_cons,Nat.succ_mul]
        rw [List.length_drop] at h₃
        by_cases hg : xs.length ≤ p.a
        · have he : p.split s (xs.drop p.a) = [] := by
            rw [List.drop_eq_nil_of_le hg]; cases s <;> rfl
          simp [he]
        · omega

end Format

end RangeMode.Sift
