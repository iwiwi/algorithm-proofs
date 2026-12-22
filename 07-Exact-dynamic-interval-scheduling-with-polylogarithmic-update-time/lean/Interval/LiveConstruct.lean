module

public import Interval.LivePotential

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Tree Token)
variable {τ : Domain}


structure Construction (τ : Domain) where
  patch : Book τ
  work : Nat
  heap : Nat
  temp : Nat

/-- Split the input into two lists. The input scratch is released before
entering the first child. Retain the other input until its turn. -/
def build (w : Params) (z : Fence τ) : Tree τ → Pool τ.T → Spine τ → Construction τ
  | _, [], s => ⟨reuse s,1,1,0⟩
  | .empty, i :: _, _ => ⟨.single i,1,1,1⟩
  | .node _ x l r, i :: is, s =>
    let xs := i :: is
    let lo := lower x xs
    let hi := upper x xs
    let a := build w z l lo s.left
    let b := build w (some x) r hi s.right
    let start := combineStarts x a.patch b.patch
    let v := freshPage w (bound z) s.top a.patch.top b.patch.top start.tall
    ⟨.fork x v.page a.patch b.patch,
      1+4*xs.length+start.tallCost+v.work+a.work+b.work,1+a.heap+b.heap+v.heap,
      max (3*xs.length) (max (hi.length+a.temp) b.temp)⟩

def buildTime (w : Params) (h n m c : Nat) :=
  block w*(1+8*min (h*n) m+c)+4*h*n

def Constructed (X : Times τ) (w : Params) (z : Fence τ) (t : Tree τ) (p : Pool τ.T)
    (f : Fresh) (h : Nat) (v : Construction τ) : Prop :=
  ∃ c, Layer X z t p f v.patch (Anchors X f p) c ∧
    v.work ≤ buildTime w h (localJobs X f p).length t.size c ∧
    Bill X f z t [] p (Anchors X f p).length v.heap ∧
    v.temp ≤ 3*(localJobs X f p).length

variable {X : Times τ} {w : Params} {z : Fence τ} {t l r : Tree τ} {x : Token τ}
  {h m : Nat} {p xs : Pool τ.T} {s : Spine τ} {f : Fresh}

theorem build_min (w : Params) (h n m c : Nat) : 1 ≤ buildTime w h n m c := by
  have := Nat.le_mul_of_pos_right (block w)
    (show 0 < 1+8*min (h*n) m+c by omega)
  unfold buildTime
  have := block_pos w
  omega

theorem build_step {i j k cl cr c ml mr a b d extra : Nat} (sum : i+j=k)
    (tot : m=ml+1+mr) (pos : 0<k)
    (left : a ≤ buildTime w h i ml cl) (right : b ≤ buildTime w h j mr cr)
    (fixed : d + block w*0 ≤ block w*(3+c)) (top : 1+extra ≤ block w) :
    1+4*k+extra+d+a+b ≤ buildTime w (h+1) k m (cl+cr+c) := by
  have bound : 1+8*min (h*i) ml+cl + (1+8*min (h*j) mr+cr) + (3+c) + 1 ≤
      1+8*min ((h+1)*k) m+(cl+cr+c) := by
    rw [Nat.add_mul, Nat.one_mul,← sum,Nat.mul_add]
    omega
  have split : 4*(h+1)*k = 4*h*i + 4*h*j + 4*k := by rw [← sum]; grind
  have lift := Nat.mul_le_mul_left (block w) bound
  rw [Nat.mul_add _ _ 1,Nat.mul_one,Nat.mul_add _ _ (3+c),Nat.mul_add _ _ (1+8*min (h*j) mr+cr)] at lift
  unfold buildTime at left right ⊢
  omega

theorem build_none (idx : Index X z t (older X f p) s)
    (no : localJobs X f p = []) :
    Constructed X w z t p f h (build w z t [] s) := by
  rw [build]
  refine ⟨0,?_,build_min ..,.idle (Nat.le_refl _),Nat.zero_le _⟩
  rw [Anchors,no]; exact reuse_ok no idx

theorem build_leaf {i : Job τ.T} {is : Pool τ.T}
    (reg : Region X z .empty p) (perm : (i :: is).Perm (localJobs X f p)) :
    Constructed X w z .empty p f h (build w z .empty (i :: is) s) := by
  have mem := List.mem_filter.mp (perm.subset (List.mem_cons_self ..))
  have ok := reg.seen _ mem.1
  have first := reg.starts (num X i) (List.mem_map.mpr ⟨i,mem.1,rfl⟩)
  have eq := reg.single mem.1
  have alone : localJobs X f p = [i] := by rw [eq]; simp [localJobs,mem.2]
  have al : Anchors X f p = [(num X i).r] := by rw [Anchors,alone]; rfl
  refine ⟨_,⟨⟨?_,Within.refl _,blank_ok reg.regular (Compact.gap reg).1,
    ?_,?_,⟨Nat.le_refl _,Nat.le_refl _⟩,?_⟩,rfl⟩,build_min ..,.idle (Nat.le_refl _),?_⟩
  · simpa [al] using! first
  · rw [eq]; exact .job ok
  · rw [alone]; exact .job ok
  · rw [alone]; exact .inr ⟨i,rfl,rfl⟩
  · simp [build,alone]

theorem build_ok (world : World w X) (reg : Region X z t p)
    (idx : Index X z t (older X f p) s)
    (perm : xs.Perm (localJobs X f p)) (short : t.height ≤ h)
    (top : h ≤ Direct.height w.w) (bal : t.balanced) :
    Constructed X w z t p f h (build w z t xs s) := by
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
        obtain ⟨cl,le,lb,lh,lt⟩ := il (h := h) reg.left left lo (by omega) (by omega) bal.2.2.2.1
        obtain ⟨cr,re,rb,rh,rt⟩ := ir (h := h) reg.right right hi (by omega) (by omega) bal.2.2.2.2
        have facts := pair_facts reg le re
        have base := idx.root.page
        have prev := (reg.older f).regular
        rw [image_base] at base prev
        have pay := facts.fresh (base:=s.top) (A:=Anchors X f p)
          (high:=(combineStarts x (build w z l (lower x xs) s.left).patch
            (build w (some x) r (upper x xs) s.right).patch).tall)
          world reg.axis.point (le.here.fast world reg.axis.left.point (by omega))
            (re.here.fast world reg.axis.right.point (by omega))
        rw [mapped_parts X x reg.order, anchors_parts X f x reg.order] at pay
        have pos : 0 < (localJobs X f p).length := by rw [← perm.length_eq]; exact Nat.succ_pos _
        have pa : 0 < (Anchors X f p).length := by rw [anchors_length]; exact pos
        have paid := pay reg.sorted prev base (List.Subset.refl _) pa (combine_ok reg le re).tall_iff
        have sum := congrArg List.length (local_parts reg.order x X f)
        rw [List.length_append] at sum
        have ta := tall_time (w:=w) le re (by omega) (by omega)
        rw [build]
        refine ⟨cl+cr+phi X z p (Anchors X f p),?_,?_,?_,?_⟩
        · refine Layer.fork reg le re paid.good ?_ ?_
          · have above := Layer.freshAbove reg le re
            rw [anchors_parts X f x reg.order] at above
            exact above
          · rw [anchors_parts X f x reg.order]; exact Within.refl _
        · simp only [perm.length_eq]
          apply build_step sum bal.1 pos lb rb paid.time
          exact Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right ..) _) ta
        · refine Bill.fork lh rh ?_ pa paid.alloc (Nat.le_refl _)
          rw [← List.length_append,anchors_parts X f x reg.order]
          exact Nat.le_refl _
        · unfold xs at lt rt hi
          simp only [perm.length_eq,hi.length_eq]
          omega

end Interval.Live
