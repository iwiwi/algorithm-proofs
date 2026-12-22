module

public import RangeMode.Spec

@[expose] public section

/-! Four sites per hidden index. The first permutation lists each
even key before its adjacent odd mate. In the second permutation we
may exchange exactly one such pair. -/
namespace RangeMode.Probe

def even (i : Nat) := 2*i
def odd (i : Nat) := 2*i+1

def first (m h : Nat) := (List.range m).map (fun i => if i = h then odd i else even i)
def second (m h : Nat) := (List.range m).map (fun i => if i = h then even i else odd i)
def block (m h : Nat) := first m h ++ second m h

/-- The special labels are 0 through 2m-1. -/
def fillers (m start len : Nat) := List.range' (2*m+start) len

/-- W fillers, two selected block starts a and b counted from the
    beginning of their respective halves, and pad trailing positions.
    h=m is the unswapped baseline. -/
structure Layout where
  m : Nat
  W : Nat
  a : Nat
  b : Nat
  pad : Nat
deriving Repr

namespace Layout

variable (z : Layout)
def left := fillers z.m 0 z.a
def middle := fillers z.m z.a (z.W-z.a) ++ fillers z.m 0 z.b
def tail := fillers z.m z.b (z.W-z.b) ++ List.replicate z.pad (2*z.m+z.W)

def data (h : Nat) :=
  z.left ++ (block z.m z.m ++ (z.middle ++ (block z.m h ++ z.tail)))

def base := z.data z.m
def start := z.a + z.m
def half := z.W + 2*z.m
def stop := z.half + z.b + z.m
def size := 2*z.half + z.pad

structure Valid : Prop where
  pos : 0 < z.m
  disjoint : z.b ≤ z.a
  fits : z.a ≤ z.W

end Layout

@[simp] theorem length_first (m h : Nat) : (first m h).length = m := by simp [first]
@[simp] theorem length_second (m h : Nat) : (second m h).length = m := by simp [second]
@[simp] theorem length_block (m h : Nat) : (block m h).length = 2*m := by
  simp [block,Nat.two_mul]
@[simp] theorem length_fillers (m a n : Nat) : (fillers m a n).length = n := by simp [fillers]

theorem mem_fillers {m a n x : Nat} : x ∈ fillers m a n ↔ 2*m+a ≤ x ∧ x < 2*m+a+n := by
  simp only [fillers, List.mem_range', Nat.one_mul]
  constructor
  · rintro ⟨i,hi,he⟩; omega
  · rintro ⟨hl,hr⟩
    exact ⟨x-(2*m+a), by omega, by omega⟩

theorem filler_nodup (m a n : Nat) : (fillers m a n).Nodup := List.nodup_range'

theorem nodup_image {m : Nat} {f : Nat → Nat}
    (h : ∀ i j, f i = f j → i = j) : ((List.range m).map f).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  exact List.Pairwise.imp (fun {a b} hne he => hne (h a b he)) List.nodup_range

theorem first_nodup (m h : Nat) : (first m h).Nodup := by
  apply nodup_image
  intro i j he
  simp only [even,odd] at he
  split at he <;> split at he <;> omega

theorem second_nodup (m h : Nat) : (second m h).Nodup := by
  apply nodup_image
  intro i j he
  simp only [even,odd] at he
  split at he <;> split at he <;> omega

theorem at_most_one {xs : List Nat} (hn : xs.Nodup) (x : Nat) : xs.count x ≤ 1 := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨hy,ht⟩ := List.nodup_cons.mp hn
    by_cases he : y = x
    · subst y; simp [List.count_eq_zero_of_not_mem hy]
    · rw [List.count_cons_of_ne he]; exact ih ht

theorem in_first {m h x : Nat} :
    x ∈ first m h ↔ ∃ i < m, (if i = h then odd i else even i) = x := by simp [first]

theorem in_second {m h x : Nat} :
    x ∈ second m h ↔ ∃ i < m, (if i = h then even i else odd i) = x := by simp [second]

theorem first_small {m h x : Nat} (hx : x ∈ first m h) : x < 2*m := by
  obtain ⟨i,hi,he⟩ := in_first.mp hx
  unfold even odd at he
  split at he <;> omega

theorem second_small {m h x : Nat} (hx : x ∈ second m h) : x < 2*m := by
  obtain ⟨i,hi,he⟩ := in_second.mp hx
  unfold even odd at he
  split at he <;> omega

theorem shared_key {m h x : Nat} (hs : x ∈ second m m) (hf : x ∈ first m h) : x = odd h := by
  obtain ⟨i,hi,he⟩ := in_first.mp hf
  obtain ⟨j,hj,he'⟩ := in_second.mp hs
  unfold even odd at *
  split at he <;> split at he' <;> omega

theorem extract (L Q R : List Nat) :
    slice (L ++ Q ++ R) L.length (L.length+Q.length) = Q := by
  rw [slice,List.append_assoc,List.drop_left,Nat.add_sub_cancel_left,List.take_left]

namespace Layout
variable {z : Layout}

theorem valid_size (hz : z.Valid) (h : Nat) : (z.data h).length = z.size := by
  obtain ⟨_,hb,ha⟩ := hz
  simp [data,left,middle,tail,size,half]
  omega

theorem valid_range (hz : z.Valid) : z.start < z.stop ∧ z.stop ≤ z.size := by
  obtain ⟨hm,hb,ha⟩ := hz
  unfold start stop half size
  unfold half; omega

theorem slice_data (hz : z.Valid) (h : Nat) :
    slice (z.data h) z.start z.stop = second z.m z.m ++ z.middle ++ first z.m h := by
  let L := z.left ++ first z.m z.m
  let Q := second z.m z.m ++ z.middle ++ first z.m h
  let R := second z.m h ++ z.tail
  have he : z.data h = L ++ Q ++ R := by simp [data,block,L,Q,R]
  have hl : z.start = L.length := by simp [start,L,left]
  have hr : z.stop = L.length+Q.length := by
    have ht := hz.fits
    simp [stop,half,L,left,Q,middle]
    omega
  rw [he,hl,hr,extract]

theorem middle_nodup (hz : z.Valid) : z.middle.Nodup := by
  have hl := hz.disjoint
  apply List.nodup_append.mpr
  refine ⟨filler_nodup _ _ _,filler_nodup _ _ _,?_⟩
  intro a ha b hb
  rw [mem_fillers] at ha hb; omega

theorem middle_large {x : Nat} (hx : x ∈ z.middle) : 2*z.m ≤ x := by
  simp only [middle,List.mem_append,mem_fillers] at hx; omega

theorem unique (hz : z.Valid) {h x : Nat} (hh : h < z.m)
    (hm : IsMode (slice (z.data h) z.start z.stop) x) : x = odd h := by
  have hf : odd h ∈ first z.m h := in_first.mpr ⟨h,hh,by simp⟩
  have hs : odd h ∈ second z.m z.m :=
    in_second.mpr ⟨h,hh,by simp [Nat.ne_of_lt hh]⟩
  have hm' := hm.2 (odd h)
  rw [slice_data hz, List.count_append,List.count_append,List.count_append,List.count_append] at hm'
  have hl := List.count_pos_iff.mpr hf
  have hr := List.count_pos_iff.mpr hs
  have hu := at_most_one (first_nodup z.m h) x
  have hv := at_most_one (second_nodup z.m z.m) x
  have hw := at_most_one (middle_nodup hz) x
  by_cases hx : x ∈ z.middle
  · have hb := middle_large hx
    have he := List.count_eq_zero_of_not_mem
      (show x ∉ first z.m h from fun hi => Nat.not_lt.mpr hb (first_small hi))
    have he' := List.count_eq_zero_of_not_mem
      (show x ∉ second z.m z.m from fun hi => Nat.not_lt.mpr hb (second_small hi))
    omega
  · have hzero := List.count_eq_zero_of_not_mem hx
    exact shared_key (m := z.m) (List.count_pos_iff.mp (by omega)) (List.count_pos_iff.mp (by omega))

end Layout
end RangeMode.Probe
