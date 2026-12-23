module

public import Fast.VStart

@[expose] public section
namespace Fast.Vec
open Inv Inv.RAM Fast.Tab

/-- After all contributions below b have been accumulated. -/
def Accounted (a : Inv.Scale) (xs : List ℕ) (b : ℕ) (m : Heap) :=
  ∀ i, i < a.N → m 9 i + atScale xs b i = atScale xs 1 i

structure Scan (a : Inv.Scale) (xs : List ℕ) (b d : ℕ) (m v : Heap) (i : ℕ) : Prop where
  input : v 0=m 0
  stream : v 3=m 3
  counts : ∀ u, u ≤ a.N → v 2 u=seen (xs.take i) b u
  estimate : ∀ u, u < a.N → Accurate (xs.take i) b d u (v 4 u)
  done : ∀ j, j < i → v 9 j + atScale xs (b*d) j=atScale xs 1 j
  left : ∀ j, i ≤ j → j < a.N → v 9 j + atScale xs b j=atScale xs 1 j

structure Context (a : Inv.Scale) (xs : List ℕ) (b d : ℕ) : Prop where
  perm : xs.Perm (List.range a.N)
  bp : 0 < b
  bn : b ≤ a.N
  dp : 0 < d
  dn : d ≤ a.N

structure Regs (a : Inv.Scale) (b d : ℕ) (r : Tape) : Prop where
  n : r 3=a.N
  base : r 22=b
  size : r 23=d

structure Point (xs : List ℕ) (b i : ℕ) (r : Tape) : Prop where
  index : r 27=i
  key : r 33=value xs i/b
  ordinal : r 34=seen (xs.take i) b (value xs i/b)

variable {a : Inv.Scale} {m u v : Heap} {r : Tape}
  {b d i j : ℕ} {xs ys : List ℕ}

theorem Regs.set (f : Regs a b d r) (i z : ℕ) (hi : 23 < i) : Regs a b d (put r i z) :=
  ⟨(put_ne (by omega)).trans f.n,(put_ne (by omega)).trans f.base,(put_ne (by omega)).trans f.size⟩

theorem Context.length (g : Context a xs b d) : xs.length=a.N :=
  g.perm.length_eq.trans List.length_range

theorem Context.lt (g : Context a xs b d) (hi : i < a.N) : value xs i < a.N :=
  List.mem_range.mp (g.perm.mem_iff.mp (value_mem (by rw [g.length]; exact hi)))

theorem Context.key (g : Context a xs b d) (hi : i < a.N) : value xs i/b < a.N :=
  (Nat.div_le_self _ _).trans_lt (g.lt hi)

theorem seen_le (xs : List ℕ) (i b u : ℕ) : seen (xs.take i) b u ≤ i :=
  List.countP_le_length.trans (List.length_take_le _ _)

theorem atScale_le (xs : List ℕ) (b i : ℕ) : atScale xs b i ≤ i :=
  (above_bound _ _ _).trans (List.length_take_le _ _)

theorem add_eq (s : Scan a xs b d m v i) (hi : i < a.N) :
    v 9 i + piece (xs.take i) b d (value xs i/b) + atScale xs (b*d) i = atScale xs 1 i := by
  have h := s.left i le_rfl hi
  unfold atScale at *
  rw [above_split (xs.take i) b d] at h
  omega

theorem target_lt (g : Context a xs b d) (hi : i < a.N)
    (hs : slot (xs.take i) b d (value xs i) < value xs i/b%d) :
    target (xs.take i) b d (value xs i) < a.N := by
  have := g.key hi
  have he := Nat.div_add_mod (value xs i/b) d
  rw [mul_comm] at he
  unfold target
  omega

def plus (xs : List ℕ) (b d i : ℕ) (v : Heap) :=
  wr v 9 i (v 9 i + piece (xs.take i) b d (value xs i/b))

def cycle (xs : List ℕ) (b d y : ℕ) (v : Heap) :=
  let j := target xs b d y
  if slot xs b d y < y/b%d then wr v 4 j (v 4 j+d) else v

def afterPoint (xs : List ℕ) (b d i : ℕ) (v : Heap) :=
  wr (cycle (xs.take i) b d (value xs i) (plus xs b d i v)) 2 (value xs i/b)
    (seen (xs.take i) b (value xs i/b)+1)

theorem cycle_keep (xs : List ℕ) (b d y : ℕ) (v : Heap) :
    Only 4 v (cycle xs b d y v) := by
  unfold cycle; dsimp
  split
  · exact Only.wrote _ _ _ _
  exact Only.same _ _

theorem cycle_get (xs : List ℕ) (b d y j : ℕ) (v : Heap) :
    cycle xs b d y v 4 j = v 4 j + delta xs b d j y := by
  by_cases e : slot xs b d y < y/b%d
  · by_cases h : target xs b d y=j
    · subst j; simp [cycle,delta,e]
    simp [cycle,delta,e,h,Ne.symm h]
  simp [cycle,delta,e]

theorem Scan.step (s : Scan a xs b d m v i) (g : Context a xs b d) (hi : i < a.N) :
    Scan a xs b d m (afterPoint xs b d i v) (i+1) := by
  have el := snoc (xs:=xs) (i:=i) (by rw [g.length]; exact hi)
  have h := cycle_keep (xs.take i) b d (value xs i) (plus xs b d i v)
  constructor
  · rw [afterPoint,wr_other (by decide),h 0 (by decide)]
    simp +decide [plus,s.input]
  · rw [afterPoint,wr_other (by decide),h 3 (by decide)]
    simp +decide [plus,s.stream]
  · intro j hj
    rw [el,seen_append,afterPoint,wr_self,h 2 (by decide)]
    by_cases e : value xs i/b=j
    · subst j; simp
    simp +decide [e,Ne.symm e,plus,s.counts j hj]
  · intro j hj
    rw [el,afterPoint,wr_other (by decide),cycle_get]
    simp +decide only [plus,wr_other]
    exact (s.estimate j hj).step g.dp _
  · intro j hj
    rw [afterPoint,wr_other (by decide),h 9 (by decide),plus,wr_self]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h'|rfl
    · rw [put_ne (by omega)]
      exact s.done _ h'
    rw [put_eq]; exact add_eq s hi
  intro j hj hj'
  rw [afterPoint,wr_other (by decide),h 9 (by decide),plus,wr_self,put_ne (by omega)]
  exact s.left j (by omega) hj'

end Fast.Vec
