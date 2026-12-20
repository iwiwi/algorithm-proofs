module

public import Interval.DirectFacts

@[expose] public section

namespace Interval.Direct

open OrderedKeys (Tree Token)
variable {τ : Domain}

structure Built (τ : Domain) where
  patch : Book τ
  work : Nat

def build (w : Params) (z : Fence τ) : Tree τ → Pool τ.T → IndexTree τ → Built τ
  | _, [], s => ⟨reuse s,1⟩
  | .empty, i :: _, _ => ⟨.single (single (bound z) i) i,1⟩
  | .node _ x l r, i :: is, s =>
    let xs := i :: is
    let a := build w z l (lower x xs) s.left
    let b := build w (some x) r (upper x xs) s.right
    let v := fix w (bound z) (joinTest s.top a.patch.top b.patch.top)
    ⟨.fork v.table a.patch b.patch, 1+xs.length+v.blocks w+a.work+b.work⟩

def Built.Valid (X : Times τ) (z : Fence τ) (t : Tree τ) (p : Pool τ.T)
    (f : Fresh) (h : Nat) (v : Built τ) : Prop :=
  ∃ c, Layer X z t p f v.patch (Anchors X f p) c ∧
    v.work + c ≤ 1 + Fast.fee h * (localJobs X f p).length

variable {X : Times τ} {w : Params} {z : Fence τ} {t l r : Tree τ} {x : Token τ}
  {h m : Nat} {p xs : Pool τ.T} {s : IndexTree τ} {f : Fresh}

theorem build_none (idx : Index X z t (older X f p) s)
    (no : localJobs X f p = []) :
    Built.Valid X z t p f h (build w z t [] s) := by
  refine ⟨0, ?_, by simp only [build, no, List.length_nil, Nat.mul_zero, Nat.add_zero, Nat.le_refl]⟩
  rw [build,Anchors,no]; exact reuse_ok no idx

theorem build_leaf {i : Job τ.T} {is : Pool τ.T}
    (reg : Region X z .empty p) (perm : (i :: is).Perm (localJobs X f p)) :
    Built.Valid X z .empty p f h (build w z .empty (i :: is) s) := by
  have mem := List.mem_filter.mp (perm.subset (List.mem_cons_self ..))
  have ok := reg.seen _ mem.1
  have first := reg.starts (num X i) (List.mem_map.mpr ⟨i,mem.1,rfl⟩)
  have eq := reg.single mem.1
  have alone : localJobs X f p = [i] := by rw [eq]; simp [localJobs,mem.2]
  have al : Anchors X f p = [(num X i).r] := by rw [Anchors,alone]; rfl
  refine ⟨bank X z p (Anchors X f p),⟨⟨?_, Within.refl _,?_,?_⟩,rfl⟩,?_⟩
  · simpa [al] using first
  · rw [al,eq]; exact single_ok reg.axis.point ok f
  · rw [alone]; exact .inr ⟨i,rfl,rfl⟩
  · have cap := bank_le X z p (Anchors X f p)
    rw [anchors_length,alone] at cap
    simp only [build,alone,Fast.fee,List.length_cons,List.length_nil] at cap ⊢
    omega

theorem build_ok (world : World w X) (reg : Region X z t p)
    (idx : Index X z t (older X f p) s)
    (perm : xs.Perm (localJobs X f p)) (short : t.height ≤ h) :
    Built.Valid X z t p f h (build w z t xs s) := by
  induction t generalizing h z p xs s with
  | empty =>
    cases xs with
    | nil => exact build_none idx (List.perm_nil.mp perm.symm)
    | cons => exact build_leaf reg perm
  | node m x l r il ir =>
    cases xs with
    | nil => exact build_none idx (List.perm_nil.mp perm.symm)
    | cons i is =>
      let xs := i :: is
      rw [Tree.height] at short
      cases h with
      | zero => omega
      | succ h =>
        have lo : (lower x xs).Perm (localJobs X f (lower x p)) := by
          rw [← jobs_lower]; exact perm.filter _
        have hi : (upper x xs).Perm (localJobs X f (upper x p)) := by
          rw [← jobs_upper]; exact perm.filter _
        have left := idx.left
        have right := idx.right
        rw [older_lower] at left
        rw [older_upper] at right
        obtain ⟨cl,le,lb⟩ := il (h := h) reg.left left lo (by omega)
        obtain ⟨cr,re,rb⟩ := ir (h := h) reg.right right hi (by omega)
        have facts := pair_facts reg le re
        have base := idx.root
        rw [image_base] at base
        have pay := facts.build (base := s.top) world reg.axis.point
        rw [mapped_parts X x reg.order, anchors_parts X f x reg.order] at pay
        have pos : 0 < (localJobs X f p).length := by rw [← perm.length_eq]; exact Nat.succ_pos _
        have paid := pay base (by rw [anchors_length]; exact pos)
        refine ⟨cl+cr+bank X z p (Anchors X f p),?_,?_⟩
        · rw [build]
          refine Layer.fork reg le re paid.good ?_ ?_
          · have above := Layer.freshAbove reg le re
            rw [anchors_parts X f x reg.order] at above
            exact above
          · rw [anchors_parts X f x reg.order]; exact Within.refl _
        · have cost := paid.bill
          rw [anchors_length] at cost
          have sum := congrArg List.length (local_parts reg.order x X f)
          rw [List.length_append] at sum
          rw [build]
          simp only [perm.length_eq]
          exact Fast.build_bill sum lb rb cost

end Interval.Direct
