module

public import Fast.Histogram

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

/-- k adjacent regions each reserved for c records and spare cells. -/
structure Zone (a : Inv.Scale) (base c k : ℕ) : Prop where
  cp : 0 < c
  kp : 0 < k
  endAt : base+place k c ≤ 4*a.N

def loc (base c j : ℕ) := base+place j c

variable {a : Inv.Scale} {q : Modulus} {m u v : Heap} {r : Tape}
  {base c k i j x y : ℕ} {xs ys : List ℕ}

theorem loc_mono (base c : ℕ) (h : i ≤ j) : loc base c i ≤ loc base c j :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)) _

theorem loc_next (base c j : ℕ) : loc base c (j+1) = loc base c j + 4*c := by
  rw [loc,loc,place_next,add_assoc]

namespace Zone
variable (z : Zone a base c k)
include z

theorem ck : k*c ≤ a.N := by
  have := z.endAt; unfold place at this; omega

theorem kn : k ≤ a.N := (Nat.le_mul_of_pos_right _ z.cp).trans z.ck
theorem cn : c ≤ a.N := (Nat.le_mul_of_pos_left _ z.kp).trans z.ck

theorem limit (hi : i < k) : loc base c i+4*c ≤ 4*a.N := by
  rw [← loc_next]
  exact (loc_mono _ _ hi).trans z.endAt

theorem room (hi : i < k) : loc base c i+c+1 < a.s := by
  have := z.limit hi; have := z.cp
  unfold Inv.Scale.s; omega

theorem inner (hi : i < k) (hx : x ≤ c) : loc base c i+x+1 < loc base c k := by
  apply lt_of_lt_of_le _ (loc_mono _ _ hi)
  rw [loc_next]; have := z.cp; omega

theorem disjoint (he : i ≠ j) (hx : x ≤ c) (hy : y ≤ c) :
    loc base c j+y < loc base c i ∨ loc base c i+x+1 < loc base c j+y := by
  have := z.cp
  rcases he.lt_or_gt with lt|lt
  · have h := loc_mono base c lt
    rw [loc_next] at h
    exact Or.inr (by omega)
  have h := loc_mono base c lt
  rw [loc_next] at h
  exact Or.inl (by omega)

theorem eval {e f g : E} (hi : i < k) (eb : Eval a.w a.s r m e base)
    (ec : Eval a.w a.s r m f c) (ei : Eval a.w a.s r m g i) :
    Eval a.w a.s r m (e+4*(g*f)) (loc base c i) := by
  have h := (Nat.mul_le_mul_right c hi.le).trans z.ck
  exact eb.add (evalPlace _ _ ei ec h) (a.addr (by have := z.room hi; unfold loc at *; omega))

end Zone

def Child (q : Modulus) (m : Heap) (base c i : ℕ) (xs : List ℕ) :=
  m 2 i = xs.length ∧ Holds q.R q.B (m 3) (loc base c i) xs

def Children (q : Modulus) (m : Heap) (base c k b : ℕ) (xs : List ℕ) :=
  ∀ i, i < k → Child q m base c i (bucket xs b i)

/-- Properties that remain true while processing the current parent. -/
structure Safe (q : Modulus) (m u : Heap) (base c k : ℕ) : Prop where
  ready : Loaded q u
  input : u 0 = m 0
  source : u 4 = m 4
  area : Region m u base (loc base c k)

theorem Safe.refl (base c k : ℕ) (t : Loaded q m) : Safe q m m base c k :=
  ⟨t,rfl,rfl,fun _ _ => rfl⟩

theorem Safe.trans (e : Safe q m u base c k) (f : Safe q u v base c k) :
    Safe q m v base c k :=
  ⟨f.ready,f.input.trans e.input,f.source.trans e.source,
    fun j hj => (f.area j hj).trans (e.area j hj)⟩

theorem Safe.ofOnly (base c k : ℕ) (t : Loaded q m) {b : Bank} (o : Only b m u)
    (hb : b.val < 10) (h0 : 0 ≠ b) (h3 : 3 ≠ b) (h4 : 4 ≠ b) : Safe q m u base c k :=
  ⟨t.one o hb,o _ h0,o _ h4,fun _ _ => by rw [o 3 h3]⟩

theorem Safe.ofWork (base c k : ℕ) (t : Loaded q m) (o : Work m u) : Safe q m u base c k :=
  ⟨t.work o,o _ (by decide) (by decide),o _ (by decide) (by decide),
    fun _ _ => by rw [o 3 (by decide) (by decide)]⟩

theorem Child.keep (e : Child q m base c i xs) (h : u 2=m 2) (g : u 3=m 3) :
    Child q u base c i xs := by unfold Child; rw [h,g]; exact e

theorem Children.keep {b : ℕ} (e : Children q m base c k b xs) (h : u 2=m 2) (g : u 3=m 3) :
    Children q u base c k b xs := fun i hi => (e i hi).keep h g

theorem Moved.safe (e : Moved q m v (loc base c i) xs) (t : Loaded q m)
    (z : Zone a base c k) (hi : i < k) (hl : xs.length ≤ c) : Safe q m v base c k := by
  refine ⟨t.one e.only (by decide),e.only _ (by decide),e.only _ (by decide),?_⟩
  intro j hj
  exact e.away _ (hj.imp (fun h => h.trans_le (Nat.le_add_right _ _))
    (fun h => (z.inner hi hl).trans_le h))

theorem Moved.kept (e : Moved q m v (loc base c i) xs)
    (z : Zone a base c k) (ne : i≠j) (hl : xs.length ≤ c)
    (hy : Child q m base c j ys) (hy' : ys.length ≤ c) : Child q v base c j ys := by
  refine ⟨by rw [e.only 2 (by decide)]; exact hy.1,hy.2.congr q.Bp ?_⟩
  intro l h
  exact e.away _ (z.disjoint ne hl (h.trans hy'))

end Fast.Tab
