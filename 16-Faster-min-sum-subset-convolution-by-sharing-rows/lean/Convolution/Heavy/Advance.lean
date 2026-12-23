module

public import Convolution.Heavy.Rows

@[expose] public section
set_option autoImplicit false

/-! Beyond a gap of one a candidate can never matter again, since
the two low digits together are strictly smaller than twice the radix. -/

namespace MSSC.Heavy

def Item.mark (a : Item) (g : Int) : Item := (a.left,a.right,g)

namespace Digit

def keep (q : Digit) (m : Int) (a : Item) :=
  if q.val a = m then [a.mark 0] else if q.val a = m+1 then [a.mark 1] else []

def next (q : Digit) (r : Rows) :=
  restrict q.n fun s => (r s).flatMap (q.keep (q.best r s))

variable {q : Digit} {r : Rows} {s : Mask} {m : Int} {a t : Item}

theorem keep_iff : t ∈ q.keep m a ↔ good m (q.val a) ∧ t = a.mark (q.val a-m) := by
  rw [good_iff]
  unfold keep
  split
  · rename_i h
    simp [h]
  · rename_i h
    split
    · rename_i he
      simp [he,show m+1-m=1 by omega]
    · rename_i e
      simp [h,e]

theorem next_on (hs : s ∈ cube q.n) (r : Rows) :
    q.next r s = (r s).flatMap (q.keep (q.best r s)) := ite_eq_left hs

theorem next_full (h : Full q.n r) : Full q.n (q.next r) := by
  intro s hs
  rw [next_on hs]
  constructor
  · obtain ⟨a,ha,e⟩ := (least h hs).1
    exact List.length_pos_of_mem (a:=a.mark 0)
      (List.mem_flatMap.mpr ⟨a,ha,by simp [keep,e]⟩)
  · intro t ht
    obtain ⟨a,ha,g⟩ := List.mem_flatMap.mp ht
    obtain ⟨e,rfl⟩ := keep_iff.mp g
    rw [good_iff] at e
    exact ⟨((h _ hs).2 _ ha).1,by simp only [Item.mark,Item.flag]; omega⟩

theorem keep_length (q : Digit) (m : Int) (a : Item) :
    (q.keep m a).length + hit (good m (q.val a) = false) = 1 := by
  unfold keep good
  split
  · rename_i h; simp [h]
  · rename_i h; split <;> rename_i e <;> simp [h,e]

theorem next_volume (q : Digit) (r : Rows) :
    volume q.n (q.next r) + q.discard r = volume q.n r := by
  unfold volume discard losses
  rw [← mass_add]
  apply mass_congr
  intro s hs
  rw [next_on hs,length_bind,← mass_add]
  rw [mass_congr (g:=fun _ => 1) (fun _ _ => keep_length ..),mass_const,Nat.mul_one]

theorem discard_bound (q : Digit) (r : Rows) : q.discard r ≤ volume q.n r := by
  have := next_volume q r
  omega

theorem shrinks (q : Digit) (r : Rows) : volume q.n (q.next r) ≤ volume q.n r := by
  have := next_volume q r
  omega

def Join (q u v : Digit) :=
  u.n=q.n ∧ v.n=q.n ∧ q.w=u.w+v.w ∧
  (∀ s ∈ cube q.n, q.X s = u.X s*(2:Int)^v.w + v.X s) ∧
  (∀ s ∈ cube q.n, q.Y s = u.Y s*(2:Int)^v.w + v.Y s)

variable {u v : Digit}

theorem Join.val (j : Join q u v) (hs : s ∈ cube q.n) (ha : Eligible s a) :
    q.val a = u.val a*(2:Int)^v.w + (v.X a.left+v.Y a.right) := by
  have hl : a.left ∈ cube q.n := mem_cube.mpr (ha.1.len.1.trans (mem_cube.mp hs))
  have hr : a.right ∈ cube q.n := mem_cube.mpr (ha.1.len.2.trans (mem_cube.mp hs))
  simp only [Digit.val,j.2.2.2.1 _ hl,j.2.2.2.2 _ hr,j.2.2.1,Int.pow_add,Int.add_mul,Int.mul_assoc]
  omega

end Digit
end MSSC.Heavy
