module

public import Diameter.Options

@[expose] public section

/-!
# Why sharing a window index preserves the answer

For two queries with the same option number, compare their minima on
a row relative to the first type in the window. The two answers agree
after subtraction. This gives one true scalar correction, including for
rows that are ultimately excluded from the group.
-/

namespace Diameter.Window

variable {X : Type} {v : X → Nat → Int} {x y z : X}
  {I K L : Segment} {short long near : List Nat} {J P d e i j : Nat}
  {w u : Nat → Int} {a b c g δ : Int}

theorem minimum_unique {f : Nat → Int} {Q : Nat → Prop}
    (x : MinimumOn f w Q a) (y : MinimumOn f w Q b) : a = b := by
  obtain ⟨⟨i,m,s⟩,p⟩ := x
  obtain ⟨⟨j,n,t⟩,q⟩ := y
  have := p j n
  have := q i m
  omega

theorem minimum_shift {f : Nat → Int} {Q : Nat → Prop}
    (h : ∀ i, Q i → w i = u i + δ) (base : MinimumOn f u Q b) :
    MinimumOn f w Q (b+δ) := by
  obtain ⟨⟨i,m,s⟩,p⟩ := base
  exact ⟨⟨i,m,by rw [h i m]; omega⟩,fun j n => by rw [h j n]; have := p j n; omega⟩

theorem First.restrict {Q : Nat → Prop} (a : First v w Q x i)
    (inside : K.In i) (sub : ∀ j, K.In j → Q j) :
    MinimumOn (v x) w K.In (v x i+w i) :=
  ⟨⟨i,inside,rfl⟩,fun j m => (a.2 j (sub j m)).1⟩

theorem same_relative (part : Partition I short long)
    (left : Ordered v I x y) (right : Ordered v I y z)
    (pi : I.In i) (pj : I.In j)
    (eq : start (moved v x z) short long i = start (moved v x z) short long j) :
    v y i - v x i = v y j - v x j := by
  rcases Nat.le_total i j with ij|ji
  · exact (stable_relative left right pi.1 pj.2 ij (stable part pi.1 pj.2 eq)).symm
  exact stable_relative left right pj.1 pi.2 ji (stable part pj.1 pi.2 eq.symm)

theorem flat_difference (part : Partition I short long)
    (left : Ordered v I x y) (right : Ordered v I y z)
    (ok : Within I K) (eq : flat (moved v x z) short long K = true)
    (ma : MinimumOn (v x) w K.In a) (mb : MinimumOn (v y) w K.In b) :
    b-a = v y K.lo - v x K.lo := by
  have f := stable part ok.1 ok.2 (decide_eq_true_iff.mp eq)
  have := minimum_unique mb (constant_option left right ok.1 ok.2
    (fun _ h => h) f ma)
  omega

/-- The names for patterns within each K separate all vectors except
for an additive shift. No consistency of names across blocks is needed. -/
theorem shared_shift (part : Partition I short long)
    (left : Ordered v I x y) (right : Ordered v I y z)
    (fee : Planar.Credit.total (moved v x z) short < J) (dk : d < P) (el : e < P)
    (kt : Tiny near K) (lt : Tiny near L) (wk : Within I K) (wl : Within I L)
    (disjoint : ∀ i ∈ near, i ∉ long) (sep : Disjoint K L)
    (names : K = L → d = e → ∃ δ, ∀ i, K.In i → w i = u i + δ)
    (same : number (moved v x z) short long near J P K d =
      number (moved v x z) short long near J P L e)
    (ak : MinimumOn (v x) w K.In a) (bk : MinimumOn (v y) w K.In b)
    (cl : MinimumOn (v x) u L.In c) (gl : MinimumOn (v y) u L.In g) :
    b = g + (a-c) := by
  rcases decode fee dk el kt lt disjoint sep same with ⟨fk,fl,code⟩|⟨ke,de⟩
  · have h1 := flat_difference part left right wk fk ak bk
    have h2 := flat_difference part left right wl fl cl gl
    have := same_relative part left right
      (show I.In K.lo from ⟨wk.1,Nat.le_trans K.order wk.2⟩)
      (show I.In L.lo from ⟨wl.1,Nat.le_trans L.order wl.2⟩) code
    omega
  · obtain ⟨t,h⟩ := names ke de
    subst L
    have := minimum_unique ak (minimum_shift h cl)
    have := minimum_unique bk (minimum_shift h gl)
    omega

/-- The range for the sum of a bin number and a winning block number.
Equal sums imply that both numbers agree. -/
def group (v : X → Nat → Int) (b J : Nat) (short : List Nat)
    (which : X → Nat) (x : X) := bin v b J short x + which x

theorem group_le {b m : Nat} {which : X → Nat} (small : which x < m) :
    group v b J short which x < 2*b/J + m :=
  Nat.add_lt_add_of_le_of_lt (bin_le ..) small

theorem group_order {b : Nat} {which : X → Nat} (ord : Ordered v I x y)
    (part : Partition I short long) (le : which x ≤ which y) :
    group v b J short which x ≤ group v b J short which y ∧
    (group v b J short which x = group v b J short which y →
      bin v b J short x = bin v b J short y ∧ which x = which y) := by
  have := bin_mono (b:=b) (J:=J) ord part.inside
  unfold group; omega

end Diameter.Window
