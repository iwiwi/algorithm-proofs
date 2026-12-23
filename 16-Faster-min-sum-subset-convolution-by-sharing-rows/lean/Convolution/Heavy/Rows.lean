module

public import Convolution.Heavy.Shrink

@[expose] public section
set_option autoImplicit false

/-! Each entry of the current row records a cut and a leading gap in
{0,1}. Repeated cuts are allowed. A row need only be nonempty. -/

namespace MSSC.Heavy

abbrev Item := Mask × Mask × Int
abbrev Rows := Mask → List Item

def Item.left (a : Item) := a.1
def Item.right (a : Item) := a.2.1
def Item.flag (a : Item) := a.2.2
def blank : Item := ([],[],0)

def Eligible (s : Mask) (a : Item) :=
  Cut a.left a.right s ∧ (a.flag = 0 ∨ a.flag = 1)

def Full (n : Nat) (r : Rows) :=
  ∀ s ∈ cube n, 0 < (r s).length ∧ ∀ a ∈ r s, Eligible s a

def volume (n : Nat) (r : Rows) := mass (cube n) fun s => (r s).length

def restrict (n : Nat) (r : Rows) : Rows := fun s => if s ∈ cube n then r s else []

structure Digit where
  n : Nat
  w : Nat
  X : Table
  Y : Table
  left : ∀ s, 0 ≤ X s ∧ X s < (2:Int)^w
  right : ∀ s, 0 ≤ Y s ∧ Y s < (2:Int)^w

namespace Digit

def data (q : Digit) := (q.n,q.w,q.X,q.Y)
def val (q : Digit) (a : Item) := q.X a.left + q.Y a.right + a.flag * (2:Int)^q.w

def best (q : Digit) (r : Rows) :=
  support (cube q.n) (fun s => Wide.least ((r s).map q.val))

def anchor (q : Digit) (r : Rows) :=
  support (cube q.n) fun s => center q.w (r s) q.val blank

def thin (q : Digit) (r : Rows) :=
  restrict q.n (fun s => shrink (r s) q.val (q.anchor r s))

def discard (q : Digit) (r : Rows) :=
  mass (cube q.n) fun s => losses (r s) q.val (q.best r s)

variable {q : Digit} {r : Rows} {a : Item} {s : Mask}

theorem range (q : Digit) (ha : Eligible s a) :
    0 ≤ q.val a ∧ q.val a < 3 * (2:Int)^q.w := by
  have := q.left a.left; have := q.right a.right
  unfold val
  rcases ha.2 with h|h <;> rw [h] <;> simp only [Int.zero_mul,Int.one_mul] <;> omega

theorem bound (q : Digit) (ha : Eligible s a) : (q.val a).natAbs ≤ 2^(q.w+2) := by
  have := q.range ha
  have e : ((2^q.w:Nat):Int) = (2:Int)^q.w := Int.natCast_pow 2 _
  rw [Nat.pow_add,show 2^2=4 from rfl]; omega

theorem least (h : Full q.n r) (hs : s ∈ cube q.n) :
    (∃ a ∈ r s, q.val a = q.best r s) ∧ ∀ a ∈ r s, q.best r s ≤ q.val a := by
  have hv : 0 < ((r s).map q.val).length := by rw [List.length_map]; exact (h _ hs).1
  obtain ⟨hm,hb⟩ := Wide.least_spec hv
  rw [best,support_on _ hs]
  exact ⟨List.mem_map.mp hm,fun a ha => hb _ (List.mem_map.mpr ⟨a,ha,rfl⟩)⟩

theorem best_bound (h : Full q.n r) (s : Mask) : (q.best r s).natAbs ≤ 2^(q.w+2) := by
  by_cases hs : s ∈ cube q.n
  · obtain ⟨_,ha,e⟩ := (least h hs).1
    rw [← e]; exact q.bound ((h _ hs).2 _ ha)
  · simp [best,support,hs]

theorem anchor_bound (h : Full q.n r) (s : Mask) : (q.anchor r s).natAbs ≤ 2^(q.w+2) := by
  by_cases hs : s ∈ cube q.n
  · rw [anchor,support_on _ hs,center]
    exact q.bound ((h _ hs).2 _ (first_ok (h s hs).1 _).1)
  · simp [anchor,support,hs]

theorem thin_on (hs : s ∈ cube q.n) (r : Rows) :
    q.thin r s = shrink (r s) q.val (q.anchor r s) := ite_eq_left hs

theorem thin_full (h : Full q.n r) : Full q.n (q.thin r) := by
  intro s hs
  rw [thin_on hs]
  obtain ⟨a,ha,_⟩ := (least h hs).1
  obtain ⟨b,hb,_⟩ := same ha q.val (q.anchor r s)
  exact ⟨List.length_pos_of_mem hb,fun _ hv => (h s hs).2 _ (contained hv)⟩

theorem thin_exact (h : Full q.n r) : q.best (q.thin r) = q.best r := by
  funext s
  by_cases hs : s ∈ cube q.n
  · obtain ⟨⟨a,ha,e⟩,hu⟩ := least (thin_full h) hs
    obtain ⟨⟨b,hb,f⟩,hv⟩ := least h hs
    rw [thin_on hs] at ha hu
    obtain ⟨c,hc,hv'⟩ := same hb q.val (q.anchor r s)
    have := hv a (contained ha)
    have := hu c hc
    omega
  · simp [best,support,hs]

theorem thin_volume (h : Full q.n r) :
    volume q.n (q.thin r) ≤
      16*q.discard r + 2^q.n*((keys q.w).length+5) := by
  unfold volume discard
  rw [← mass_mul_left,← length_cube q.n,← mass_const,← mass_add]
  apply mass_le
  intro s hs
  rw [thin_on hs,anchor,support_on _ hs,← Nat.add_assoc]
  exact shrink_size (best_bound h s) (fun _ ha => q.bound ((h s hs).2 _ ha)) _

end Digit
end MSSC.Heavy
