module

public import Convolution.Ultra.Success

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! A fallback step scans each active cut directly and charges
the full digit width for both minimum and flag computations. -/

namespace MSSC.Ultra
open Heavy Wide

structure Block {I A : Type} [Model A] (n : I → Nat) (x : I → A)
    (q : I → Digit) (r : I → Rows) (s : I → Mask) where
  source : Source n x q r
  get : Fast n x (fun i => r i (s i))
  key : Known n x s
  onCube : ∀ i, s i ∈ cube (q i).n

abbrev per {I : Type} (q : I → Digit) (r : I → Rows) (s : I → Mask) :=
  fun i => (r i (s i)).length * (q i).w

variable {I A : Type} [Model A] {n : I → Nat} {x : I → A}
    {q : I → Digit} {r : I → Rows} {s : I → Mask} {a : I → Item} {m : I → Int}

def Source.retain (h : Source n x q r) (ha : Known n x a) (g : Long n (width q) x m) :
    Batch n x (fun i => (q i).keep (m i) (a i)) (width q) := by
  have v := h.value ha
  have e := v.eq g
  have f := v.eq (g.add (.lit _ 1))
  have put (d : Int) : Fast n x (fun i => [(a i).mark d]) :=
    (ha.fast.fst.pair (ha.fast.snd.fst.pair (.lit _ d))).cons (.nil _ _)
  refine ⟨(e.both f).save ?_,((Poly.const 1).within _).mono ?_⟩
  · have z := (Fast.id (n:=n) (fun i => (x i,decide ((q i).val (a i) = m i),
      decide ((q i).val (a i) = m i+1)))).snd
    apply ((z.fst.choose ((put 0).attach _) (z.snd.choose ((put 1).attach _) (.nil _ _))).work _).change
    intro i; simp [Digit.keep]
  · intro i; have := Digit.keep_length (q i) (m i) (a i); omega

namespace Block

theorem positive (h : Block n x q r s) (i) : 0 < (r i (s i)).length :=
  (h.source.ready.full i _ (h.onCube i)).1

theorem lengths (h : Block n x q r s) : Small n (fun i => (r i (s i)).length) :=
  ((Small.const (3:Nat)).pow h.source.poly).le fun i =>
    Nat.le_trans (mass_mem_le (h.onCube i) (fun t => (r i t).length)) (h.source.ready.count i)

theorem short (h : Block n x q r s) : ShortRows n (fun i => r i (s i)) :=
  item_small _ (h.source.poly.reindex Sigma.fst) (s:=fun p => s p.1)
    (fun _ => h.onCube _) fun p => (h.source.ready.full _ _ (h.onCube _)).2 _ p.2.property

theorem count (h : Block n x q r s) :
    Within n (fun i => (r i (s i)).length) (per q r s) :=
  .by_le fun i => Nat.le_mul_of_pos_right _ (h.source.pos i)

def minimum (h : Block n x q r s) :
    Work n x (fun i => (q i).best (r i) (s i)) (per q r s) := by
  let l i := r i (s i)
  let v i := (l i).map (q i).val
  have u : Work n x v (per q r s) := by
    apply (h.get.work _).collect (w:=fun i _ => (q i).w)
      ((h.source.member l).value (h.short.arg x)).code
    simp only [mass_const,Nat.mul_add,Nat.mul_one]
    exact (Within.refl _ _).add h.count
  have len (i) : (v i).length = (r i (s i)).length := List.length_map _
  have c := (Within.refl n (width q)).add ((Poly.const 2).within _)
  refine (scan u (by simp only [len]; exact h.lengths)
    (fun i => by rw [len]; exact h.positive i) ?_ c
    (by simp only [len]; exact h.count) (by simp only [len]; exact .refl _ _)).change ?_
  · intro i v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    exact (q i).bound ((h.source.ready.full _ _ (h.onCube _)).2 _ ha)
  · intro i; rw [Digit.best,support_on _ (h.onCube i)]

def keep (h : Block n x q r s) (g : Fast n x (fun i => (q i).best (r i))) :
    Batch n x (fun i => (r i (s i)).flatMap ((q i).keep ((q i).best (r i) (s i))))
      (per q r s) := by
  let l i := r i (s i)
  have hw := (Within.refl n (width q)).add ((Poly.const 2).within _)
  have u := Long.read (g.get h.key) (fun i => Digit.best_bound (h.source.ready.full i) (s i)) hw
  have b := (h.source.member l).retain (h.short.arg x) (u.member l)
  apply ((Batch.fast h.get).grow h.count).flat (w:=fun i _ => (q i).w) b
  simp only [mass_const]
  exact .refl _ _

end Block
end MSSC.Ultra
