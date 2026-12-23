module

public import Convolution.Heavy.Advance

@[expose] public section
set_option autoImplicit false

/-! Joining two digit problems. The higher part supplies the next
active rows. The lower problem includes the surviving high gaps in
its item values. -/

namespace MSSC.Heavy.Digit

variable {q u v : Digit} {r : Rows} {s : Mask} {a t : Item} {m : Int}

theorem carry (v : Digit) (ht : t ∈ u.keep m a) :
    m*(2:Int)^v.w + v.val t = u.val a*(2:Int)^v.w + (v.X a.left + v.Y a.right) := by
  rw [(keep_iff.mp ht).2]
  simp only [val,Item.mark,Item.left,Item.right,Item.flag,Int.sub_mul]
  omega

theorem Join.higher (j : Join q u v) (h : Full q.n r) : Full u.n r := j.1.symm ▸ h

theorem Join.lower (j : Join q u v) (h : Full q.n r) : Full v.n (u.next r) := by
  have e := next_full (j.higher h)
  rw [j.2.1,← j.1]
  exact e

theorem Join.attain (j : Join q u v) (h : Full q.n r) (hs : s ∈ cube q.n) :
    ∃ a ∈ r s, q.val a = u.best r s*(2:Int)^v.w + v.best (u.next r) s := by
  obtain ⟨t,ht,hv⟩ := (least (j.lower h) (by rw [j.2.1]; exact hs)).1
  rw [next_on (q:=u) (s:=s) (by rw [j.1]; exact hs)] at ht
  obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp ht
  exact ⟨a,ha,by rw [j.val hs ((h s hs).2 _ ha),← hv,carry v he]⟩

theorem Join.tight (j : Join q u v) (h : Full q.n r) (hs : s ∈ cube q.n) :
    v.best (u.next r) s + 1 < 2*(2:Int)^v.w := by
  have hs' : s ∈ cube u.n := j.1.symm ▸ hs
  obtain ⟨a,ha,he⟩ := (least (j.higher h) hs').1
  have hm : a.mark 0 ∈ u.next r s := by
    rw [next_on hs']
    exact List.mem_flatMap.mpr ⟨a,ha,by simp [keep,he]⟩
  have ht : v.best (u.next r) s ≤ v.val (a.mark 0) :=
    (least (j.lower h) (s:=s) (by rw [j.2.1]; exact hs)).2 _ hm
  have := v.left a.left
  have := v.right a.right
  simp only [Digit.val,Item.mark,Item.flag,Int.zero_mul,Int.add_zero] at ht
  simp only [Item.left,Item.right] at *
  omega

theorem Join.compare (j : Join q u v) (h : Full q.n r) (hs : s ∈ cube q.n) (ha : a ∈ r s) :
    u.best r s*(2:Int)^v.w + v.best (u.next r) s ≤ q.val a := by
  have hs' : s ∈ cube u.n := by rw [j.1]; exact hs
  have hv : s ∈ cube v.n := by rw [j.2.1]; exact hs
  have hu := (least (j.higher h) hs').2 _ ha
  rw [j.val hs ((h s hs).2 _ ha)]
  by_cases e : good (u.best r s) (u.val a)
  · have hg := (keep_iff (a:=a) (q:=u) (m:=u.best r s) (t:=a.mark (u.val a - u.best r s))).mpr ⟨e,rfl⟩
    have hm : a.mark (u.val a - u.best r s) ∈ u.next r s := by
      rw [next_on hs']; exact List.mem_flatMap.mpr ⟨a,ha,hg⟩
    rw [← carry v hg]
    exact Int.add_le_add_left ((least (j.lower h) hv).2 _ hm) _
  · rw [good_iff] at e
    have he : u.best r s + 2 ≤ u.val a := by omega
    have t := Int.mul_le_mul_of_nonneg_right he (Int.pow_nonneg (m:=v.w) (by decide : (0:Int) ≤ 2))
    rw [Int.add_mul] at t
    have := j.tight h hs
    have := (v.left a.left).1
    have := (v.right a.right).1
    omega

theorem Join.exact (j : Join q u v) (h : Full q.n r) (s : Mask) :
    q.best r s = u.best r s*(2:Int)^v.w + v.best (u.next r) s := by
  by_cases hs : s ∈ cube q.n
  · obtain ⟨a,ha,e⟩ := j.attain h hs
    obtain ⟨⟨t,ht,he⟩,hmin⟩ := least h hs
    have := hmin _ ha
    have := j.compare h hs ht
    omega
  · simp [best,support,j.1,j.2.1,hs]

end MSSC.Heavy.Digit
