module

public import Interval.LiveMedian

@[expose] public section

namespace Interval.Live
open Direct
open Direct.Rope
variable {τ : Domain}


/-- Logical in-order separator ranks. No list of ranks is stored. -/
def keys (X : Times τ) : Rope τ → List Nat
  | .run _ => []
  | .node _ _ _ k l r => keys X l ++ k.val X :: keys X r

def runs : Rope τ → Nat
  | .run _ => 1
  | .node _ _ _ _ l r => runs l + runs r

variable {X : Times τ} {F G : Picture} {a b c : Nat}
  {l r t : Rope τ} {k : Point τ} {v : Tag τ}

theorem runs_eq (X : Times τ) (t : Rope τ) : runs t = (keys X t).length+1 := by
  induction t with
  | run => rfl
  | node _ _ _ _ _ _ il ir =>
    simp only [runs,keys,List.length_append,List.length_cons]; omega

theorem runs_pos (t : Rope τ) : 1 ≤ runs t := by rw [runs_eq []]; omega

theorem link_keys (X : Times τ) (k : Point τ) (l r : Rope τ) :
    keys X (link k l r) = keys X l ++ k.val X :: keys X r := by
  unfold link
  split
  · unfold tiltL
    cases l with
    | run => rfl
    | node _ _ _ _ a b =>
      dsimp only
      split
      · simp [fork,keys]
      · cases b <;> simp [fork,keys]
  split
  · unfold tiltR
    cases r with
    | run => rfl
    | node _ _ _ _ a b =>
      dsimp only
      split
      · simp [fork,keys]
      · cases a <;> simp [fork,keys]
  rfl

theorem meld_keys (X : Times τ) (k : Point τ) (n : Nat) (l r : Rope τ) :
    keys X (meld k n l r).tree = keys X l ++ k.val X :: keys X r := by
  induction n generalizing l r with
  | zero => rfl
  | succ n ih =>
    rw [meld.eq_def]
    dsimp only
    split
    · cases l <;> simp [link_keys,ih,keys,fork]
    split
    · cases r <;> simp [link_keys,ih,keys,fork]
    rfl

theorem join_keys (X : Times τ) (k : Point τ) (l r : Rope τ) :
    keys X (Rope.join k l r).tree = keys X l ++ k.val X :: keys X r := meld_keys _ _ _ _ _

theorem join_runs (k : Point τ) (l r : Rope τ) :
    runs (Rope.join k l r).tree = runs l + runs r := by
  rw [runs_eq [],join_keys,List.length_append,List.length_cons,runs_eq [] l,runs_eq [] r]
  omega

theorem bounds (s : Shows X F a b t) :
    ∀ z ∈ keys X t, a < z ∧ z < b := by
  induction s with
  | run => simp [keys]
  | fork _ L R _ il ir =>
    have := L.lt
    have := R.lt
    simp only [fork,keys,List.mem_append,List.mem_cons]
    rintro z (h|e|h)
    · have := il z h; omega
    · omega
    · have := ir z h; omega

theorem increasing (s : Shows X F a b t) : (keys X t).Pairwise (· < ·) := by
  induction s with
  | run => exact .nil
  | fork _ L R _ il ir =>
    simp only [fork,keys,List.pairwise_append,List.pairwise_cons]
    refine ⟨il,⟨fun z h => (bounds R z h).1,ir⟩,?_⟩
    intro x h y m
    have := (bounds L x h).2
    rcases List.mem_cons.mp m with rfl|hy
    · exact this
    · exact Nat.lt_trans this (bounds R y hy).1

theorem many (s : Shows X F a b t) : 2^(t.height/2) ≤ runs t := by
  induction s with
  | run => simp [Rope.height,runs]
  | @fork a b k l r low L R bal il ir =>
    rw [height_fork]
    let n := (max l.height r.height + 1)/2
    change 2^n ≤ runs l + runs r
    by_cases zero : n = 0
    · rw [zero,Nat.pow_zero]; have := runs_pos l; omega
    have := Nat.pow_le_pow_right (n := 2) (by decide)
      (show n-1 ≤ l.height/2 by unfold n; omega)
    have := Nat.pow_le_pow_right (n := 2) (by decide)
      (show n-1 ≤ r.height/2 by unfold n; omega)
    have : 2^n = 2^(n-1)*2 := by
      rw [← Nat.pow_succ, show (n-1).succ = n by omega]
    omega

structure Page (X : Times τ) (F : Picture) (a b : Nat) (t : Rope τ) : Prop where
  valid : Shows X F a b t
  tight : ∀ z ∈ keys X t, F (z-1) ≠ F z

theorem Page.run (ab : a < b) (safe : Safe X v)
    (const : ∀ x, a ≤ x → x < b → tagVal X v = F x) :
    Page X F a b (.run v) := ⟨.run ab safe const,by simp [keys]⟩

theorem Page.congr (s : Page X F a b t) (eq : ∀ x, a ≤ x → x < b → F x = G x) :
    Page X G a b t := by
  refine ⟨s.valid.congr eq,fun z h => ?_⟩
  have := bounds s.valid z h
  rw [← eq _ (by omega) (by omega),← eq _ (by omega) (by omega)]
  exact s.tight z h

theorem Page.join (left : Page X F a (k.val X) l) (right : Page X F (k.val X) b r)
    (key : k.Low X) (jump : F (k.val X-1) ≠ F (k.val X)) :
    Page X F a b (Rope.join k l r).tree := by
  refine ⟨(join_ok key left.valid right.valid).ok,fun z h => ?_⟩
  rw [join_keys,List.mem_append,List.mem_cons] at h
  rcases h with m|rfl|m
  · exact left.tight z m
  · exact jump
  · exact right.tight z m

theorem list_le {xs ys : List Nat} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    have len := List.length_erase_of_mem (sub (List.mem_cons_self ..))
    have small := ih (ys:=ys.erase x) nd (by
      intro y h
      have ne : y ≠ x := fun e => no (e ▸ h)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ h)))
    have pos : 0 < ys.length := List.length_pos_of_mem (sub (List.mem_cons_self ..))
    rw [List.length_cons]
    omega

theorem Page.limit (h : Page X F 0 (b+1) t) : runs t ≤ (Compact.cuts F b).length+1 := by
  rw [runs_eq X]
  apply Nat.succ_le_succ
  apply list_le ((increasing h.valid).imp Nat.ne_of_lt)
  intro z m
  have := bounds h.valid z m
  exact Compact.mem_cut.mpr ⟨this.1,Nat.le_of_lt_succ this.2,h.tight z m⟩

theorem trim_keys (k : Point τ) (t : Rope τ) :
    (keys X (Rope.before k t).tree ⊆ keys X t) ∧
    (keys X (Rope.after k t).tree ⊆ keys X t) ∧
    runs (Rope.before k t).tree + runs (Rope.after k t).tree ≤ runs t + 1 := by
  induction t with
  | run => exact ⟨fun _ h => h,fun _ h => h,by simp [Rope.before,Rope.after,runs]⟩
  | node _ _ _ y l r il ir =>
    simp only [Rope.before,Rope.after,runs,keys]
    by_cases lt : k.lt y = true
    · by_cases gt : y.lt k = true
      · simp only [ite_eq_left lt,ite_eq_left gt]
        have := runs_pos (Rope.before k r).tree
        have := runs_pos (Rope.after k l).tree
        refine ⟨fun z hz => List.mem_append_left _ (il.1 hz),fun z hz =>
          List.mem_append_right _ (List.mem_cons_of_mem _ (ir.2.1 hz)),by omega⟩
      simp only [ite_eq_left lt,ite_eq_right gt,join_keys,join_runs]
      refine ⟨fun z hz => List.mem_append_left _ (il.1 hz),?_,by omega⟩
      intro z hz
      exact List.mem_append.mpr ((List.mem_append.mp hz).imp (@il.2.1 z) id)
    by_cases gt : y.lt k = true
    · simp only [ite_eq_right lt,ite_eq_left gt,join_keys,join_runs]
      refine ⟨?_,fun z hz => List.mem_append_right _ (List.mem_cons_of_mem _ (ir.2.1 hz)),by omega⟩
      intro z hz
      simp only [List.mem_append,List.mem_cons] at *
      exact hz.imp id (Or.imp id (@ir.1 z))
    simp only [ite_eq_right lt,ite_eq_right gt]
    exact ⟨fun z hz => List.mem_append_left _ hz,fun z hz =>
      List.mem_append_right _ (List.mem_cons_of_mem _ hz),by omega⟩

theorem Page.left (h : Page X F a b t) (key : k.Low X) (ak : a < k.val X)
    (kb : k.val X < b) : Page X F a (k.val X) (Rope.before k t).tree :=
  ⟨(before_ok key h.valid ak kb).ok,fun z m => h.tight z ((trim_keys k t).1 m)⟩

theorem Page.right (h : Page X F a b t) (key : k.Low X) (ak : a < k.val X)
    (kb : k.val X < b) : Page X F (k.val X) b (Rope.after k t).tree :=
  ⟨(after_ok key h.valid ak kb).ok,fun z m => h.tight z ((trim_keys k t).2.1 m)⟩

theorem trim_size (k : Point τ) (t : Rope τ) :
    runs (Rope.before k t).tree + runs (Rope.after k t).tree ≤ runs t + 1 :=
  (trim_keys (X:=[]) k t).2.2

end Interval.Live
