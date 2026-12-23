module

public import Diameter.Skip

@[expose] public section

/-!
# The complete offline level-ancestor index

Use the same half-open records as in the hidden-face index. A parent
edge appears only for versions in which it exists. In particular, roots
require no outgoing record and can vary between versions.
-/

namespace Diameter.Climb
open Planar.QCircuit TimeLine

variable {V D : Type} {A : Layout V D} {t : A.Tree}
  {K : V → Nat} {k b i n h j l r : Nat} {old xs : List (Link V)}
  {ls : List (Layer V)} {jobs : List (Span (Link V))}

abbrev Atlas (V : Type) := Book (List (Layer V))

def assemble (K : V → Nat) (n : Nat) :
    Nat → Nat → Nat → List (Layer V) → List (Span (Link V)) → Meter (Atlas V)
  | 0, l, r, ls, jobs =>
    let t := newLayer K n ls (stable l r jobs)
    ⟨.leaf (t.out::ls), t.work+5*jobs.length+1⟩
  | h+1, l, r, ls, jobs =>
    let t := newLayer K n ls (stable l r jobs)
    if r ≤ l+1 then ⟨.leaf (t.out::ls), t.work+5*jobs.length+1⟩ else
      let m := (l+r)/2
      let more := moving l r jobs
      let left := assemble K n h l m (t.out::ls) more
      let right := assemble K n h m r (t.out::ls) more
      ⟨.branch m left.out right.out, t.work+5*jobs.length+1+left.work+right.work⟩

theorem assemble_cost (keys : Keys K k) (lt : l < r)
    (height : ls.length+h ≤ j) (n : Nat) (jobs : List (Span (Link V))) :
    (assemble K n h l r ls jobs).work ≤ Cluster.units h l r 0 jobs * (perLayer n k j+6) := by
  induction h generalizing l r ls jobs with
  | zero =>
    have now := new_cost keys ls (stable l r jobs) n (h:=j) (by omega)
    have size := Cluster.alone lt jobs 0 0
    have := stable_length l r jobs
    have := Nat.mul_le_mul_right (perLayer n k j)
      (show (stable l r jobs).length+1 ≤ Cluster.units 0 l r 0 jobs by omega)
    rw [assemble,Nat.mul_add _ (perLayer n k j)]
    simp only
    omega
  | succ h ih =>
    have now := new_cost keys ls (stable l r jobs) n (h:=j) (by omega)
    have bound : (newLayer K n ls (stable l r jobs)).work+5*jobs.length+1 ≤
        (0+jobs.length+1)*(perLayer n k j+6) := by
      have := Nat.mul_le_mul_right (perLayer n k j)
        (show (stable l r jobs).length+1 ≤ 0+jobs.length+1 by
          have := stable_length l r jobs; omega)
      rw [Nat.mul_add _ (perLayer n k j)]
      omega
    simp only [assemble]
    split
    · exact Nat.le_trans bound (Nat.mul_le_mul_right _ (Cluster.alone lt jobs _ _))
    let next := (newLayer K n ls (stable l r jobs)).out::ls
    let m := (l+r)/2
    have lm : l < m := by unfold m; omega
    have mr : m < r := by unfold m; omega
    have le : next.length+h ≤ j := by unfold next; rw [List.length_cons]; omega
    have x := ih lm le (moving l r jobs)
    have y := ih mr le (moving l r jobs)
    have all := Nat.add_le_add (Nat.add_le_add bound x) y
    rw [←Nat.add_mul,←Nat.add_mul] at all
    exact Nat.le_trans all (Nat.mul_le_mul_right _
      (Cluster.children lm mr (b:=0) (by omega)))

def Complete (t : A.Tree) (xs : List (Link V)) := Actual t xs ∧ last t xs

theorem Complete.perm (ok : Complete t xs) {ys : List (Link V)} (e : xs.Perm ys) :
    Complete t ys :=
  ⟨fun _ _ m => ok.1 _ _ (e.mem_iff.mpr m),fun x ne => by
    obtain ⟨y,hy⟩ := ok.2 x ne
    exact ⟨y,e.mem_iff.mp hy⟩⟩

def Ready (K : V → Nat) (t : A.Tree) (n h j b : Nat)
    (out : Meter (List (Layer V))) :=
  out.work ≤ h+1 ∧ out.out.length ≤ j+h+1 ∧
    ∃ xs, Complete t xs ∧ Closed K t xs out.out (b+(h+1)*(n+2))

theorem assemble_spec (keys : Keys K k) (lo : l ≤ i) (hi : i < r)
    (bound : r-l ≤ 2^h) (prior : Closed K t old ls b)
    (data : Complete t (old++now i jobs)) (cap : ∀ x, t.depth x < 2^n) :
    Ready K t n h ls.length b ((assemble K n h l r ls jobs).out.get i) := by
  induction h generalizing l r old ls jobs b with
  | zero =>
    rw [Nat.pow_zero] at bound
    have e := data.perm (Cluster.move_perm lo hi old jobs)
    rw [show r = l+1 by omega,TimeLine.unit] at e
    rw [show r = l+1 by omega]
    have all : Complete t (old++stable l (l+1) jobs) := by simpa [now,Cluster.base] using e
    have c := insert_layer keys prior (xs:=stable l (l+1) jobs)
      (fun x y m => all.1 x y (List.mem_append_right _ m)) cap
    exact ⟨by simp [assemble,Book.get],by simp [assemble,Book.get],_,all,by
      rw [Nat.one_mul]; exact c⟩
  | succ h ih =>
    rw [Nat.pow_succ] at bound
    have e := data.perm (Cluster.move_perm lo hi old jobs)
    have next := insert_layer keys prior (xs:=stable l r jobs)
      (fun x y m => e.1 x y (List.mem_append_left _ (List.mem_append_right _ m))) cap
    rw [assemble]
    split
    next small =>
      have no : moving l r jobs = [] := by rw [show r = l+1 by omega, TimeLine.unit]
      rw [no] at e
      have all : Complete t (old++stable l r jobs) := by simpa [now,Cluster.base] using e
      refine ⟨by simp [Book.get],by simp [Book.get],_,all,?_⟩
      exact ⟨next.path,fun x => Nat.le_trans (next.short x) (by rw [Nat.succ_mul (h+1)]; omega),
        next.stop,next.empty⟩
    have lift {out : Meter (List (Layer V))}
        (child : Ready K t n h (ls.length+1) (b+(n+2)) out) :
        Ready K t n (h+1) ls.length b (out.add 1) := by
      obtain ⟨time,size,ys,full,ok⟩ := child
      refine ⟨by rw [Meter.add_work]; omega,by rw [Meter.add_out]; omega,_,full,?_⟩
      rw [Nat.succ_mul (h+1)]
      rw [show b+((h+1)*(n+2)+(n+2)) = b+(n+2)+(h+1)*(n+2) by omega]
      exact ok
    simp only [Book.get]
    split
    · exact lift (ih lo (by assumption) (by omega) next e)
    exact lift (ih (by omega) hi (by omega) next e)

end Diameter.Climb
