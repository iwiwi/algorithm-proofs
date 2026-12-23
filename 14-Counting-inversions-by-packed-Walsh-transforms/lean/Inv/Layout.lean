module

public import Inv.Append

@[expose] public section
namespace Inv

/-- A level has p equal intervals of length b*a covering the padded permutation. -/
structure Level (q : Scale) (b a p : Nat) : Prop where
  bp : 0 < b
  ap : 0 < a
  pp : 0 < p
  digit : a ≤ q.R
  cover : p*(b*a) = q.N

/-- Four times the start of an interval. Spare cells cover an empty tail and a spill. -/
def place (i s : Nat) := 4*(i*s)

variable {q : Scale} {b a p j k : Nat} {xs : List Nat}

theorem place_next (i s : Nat) : place (i+1) s = place i s + 4*s := by
  rw [place, place, Nat.succ_mul i, Nat.mul_add]

theorem place_later {i j : Nat} (h : i < j) (s : Nat) : place i s + 4*s ≤ place j s := by
  rw [← place_next]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)

theorem place_left (b a i : Nat) :
    place (2*i) (b*a) = place i (b*(a*2)) := by
  rw [place, place, Nat.mul_assoc 2, Nat.mul_comm 2, ← Nat.mul_assoc b,
    Nat.mul_assoc i]

theorem place_right (b a i : Nat) :
    place (2*i+1) (b*a) = place i (b*(a*2)) + 4*(b*a) := by
  rw [place_next, place_left]

namespace Level

variable (h : Level q b a p)
include h

theorem sp : 0 < b*a := Nat.mul_pos h.bp h.ap

theorem size : b*a ≤ q.N := by
  rw [← h.cover]
  exact Nat.le_mul_of_pos_left _ h.pp

theorem bn : b ≤ q.N := Nat.le_trans (Nat.le_mul_of_pos_right b h.ap) h.size

theorem pn : p ≤ q.N := by
  rw [← h.cover]
  exact Nat.le_mul_of_pos_right p h.sp

theorem end_le (hj : j < p) : (j+1)*(b*a) ≤ q.N := by
  rw [← h.cover]
  exact Nat.mul_le_mul_right _ hj

theorem limit (hj : j < p) : place j (b*a) + 4*(b*a) ≤ 4*q.N := by
  rw [← place_next]
  exact Nat.mul_le_mul_left _ (h.end_le hj)

theorem room (hj : j < p) : place j (b*a) + b*a + 1 < q.s := by
  have := h.limit hj
  have := q.npos
  unfold Scale.s
  omega

theorem length (hx : xs.Perm (List.range q.N)) (hj : j < p) :
    (row xs b a j).length = b*a := row_length hx h.sp (h.end_le hj)

theorem prefixLength (hx : xs.Perm (List.range q.N)) (j : Nat) (hj : j < p) (k : Nat) :
    (row (xs.take k) b a j).length ≤ b*a := by
  have he := h.length hx hj
  have hj' := row_append (xs.take k) (xs.drop k) b a j
  rw [List.take_append_drop] at hj'
  rw [hj', List.length_append] at he
  omega

theorem digits (xs : List Nat) (j : Nat) : Digits q.R (row xs b a j) :=
  fun _ hm => Nat.lt_of_lt_of_le (row_lt h.ap hm) h.digit

theorem parent {x : Nat} (hx : x < q.N) : x/(b*a) < p := by
  rw [Nat.div_lt_iff_lt_mul h.sp, h.cover]
  exact hx

end Level

theorem Level.next (h : Level q b (a*2) p) : Level q b a (2*p) := by
  have := h.ap
  have := h.digit
  refine ⟨h.bp,by omega,Nat.mul_pos (by decide) h.pp,by omega,?_⟩
  rw [← h.cover, Nat.mul_assoc 2, Nat.mul_comm 2, ← Nat.mul_assoc b, Nat.mul_assoc p]

namespace RAM

variable {r : Tape} {m u : Heap}

/-- Contents at all group starts, with a padded input and an independent output counter. -/
def Rows (q : Scale) (m : Heap) (xs : List Nat) (b a p : Nat) :=
  ∀ j, j < p → Holds q.R q.L (m 3) (place j (b*a)) (row xs b a j)

def Region (m u : Heap) (lo hi : Nat) :=
  ∀ i, i < lo ∨ hi ≤ i → u 3 i = m 3 i

/-- Permanent banks common to all stages within the outer loop. -/
structure Stable (q : Scale) (m u : Heap) : Prop where
  input : u 0 = m 0
  table : Table q u

theorem Stable.trans {v : Heap} (h : Stable q m u) (g : Stable q u v) : Stable q m v :=
  ⟨g.input.trans h.input,g.table⟩

theorem Table.pushed_kept {i l v : Nat} (ht : Table q m) : Table q (pushed q m i l v) := by
  apply ht.keep
  intro b hb _
  exact pushed_other (by intro he; subst b; exact (by decide : ¬ 5 ≤ (3 : Bank).val) hb)

theorem Table.store_kept {i x : Nat} {b : Bank} (ht : Table q m) (hb : b.val < 5) :
    Table q (wr m b i x) := by
  apply ht.keep
  intro d hd _
  exact wr_other (by intro e; subst d; omega)

theorem evalPlace {e f : E} (x y : Nat) (h1 : Eval q.w q.s r m e x)
    (h2 : Eval q.w q.s r m f y) (hl : x*y ≤ q.N) :
    Eval q.w q.s r m (4*(e*f)) (place x y) :=
  (Eval.const (k := 4) (q := q) (by decide)).mul (h1.mul h2 (q.small hl)) (q.linear (by omega))

theorem placeEval (h : Level q b a p) {e f : E} (hj : j < p)
    (h1 : Eval q.w q.s r m e j) (h2 : Eval q.w q.s r m f (b*a)) :
    Eval q.w q.s r m (4*(e*f)) (place j (b*a)) := by
  apply evalPlace _ _ h1 h2
  have hh := h.end_le hj
  rw [Nat.succ_mul] at hh
  omega

end RAM
end Inv
