module

public import Interval.LiveLayer

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Token Tree)
variable {τ : Domain}

variable {τ : Domain} {X : Times τ} {z : Fence τ} {t l r : Tree τ} {x : Token τ}
  {m c cl cr : Nat} {p : Pool τ.T} {f : Fresh} {s : Spine τ}
  {u v : Book τ} {A L R : List Nat} {w : Table τ}

theorem pair_facts (h : Region X z (.node m x l r) p)
    (left : Layer X z l (lower x p) f u L cl)
    (right : Layer X (some x) r (upper x p) f v R cr) :
    Pair X ((Direct.bound z).val X) (coord X x.time)
      (image X (lower x p)) (image X (upper x p)) f L R u.top v.top := by
  refine ⟨h.axis.le,h.ends x,right.here.above,h.left.regular,h.right.regular,?_,
    left.here.ready h.left,right.here.ready h.right⟩
  rw [mapped_parts X x h.order]
  exact h.regular

theorem combine_ok (h : Region X z (.node m x l r) p)
    (left : Layer X z l (lower x p) f u L cl)
    (right : Layer X (some x) r (upper x p) f v R cr) :
    Locator.Holds X false (image X p) (combineStarts x u v) := by
  have join := Locator.Holds.fork h.axis.right.point (h.ends x) h.right.starts
    left.here.starts right.here.starts
  rw [mapped_parts X x h.order] at join
  exact join

theorem Layer.fork (h : Region X z (.node m x l r) p)
    (left : Layer X z l (lower x p) f u L cl)
    (right : Layer X (some x) r (upper x p) f v R cr)
    (data : Sheet X (image X p) f A 0 ((Direct.bound z).val X+1) w)
    (above : ∀ a ∈ A, (Direct.bound z).val X ≤ a) (fits : Within (L ++ R) A) :
    Layer X z (.node m x l r) p f (Book.fork x w u v) A (cl+cr+phi X z p A) := by
  have contains := left.here.contains.append right.here.contains
  rw [anchors_parts X f x h.order] at contains
  have owned := left.here.payload
  have rest := right.here.payload
  rw [← jobs_lower] at owned
  rw [← jobs_upper] at rest
  have l := left.here.short
  have r := right.here.short
  refine ⟨⟨above,contains.trans fits,data,combine_ok h left right,?_,?_,Owner.Fits.pair owned rest⟩,
    L,R,cl,cr,left,right,fits,rfl⟩
  · have sub := h.sub (q:=localJobs X f p) List.filter_sublist
    have lim := sub.ends x
    have step := sub.right.starts
    rw [jobs_lower] at lim
    rw [jobs_upper] at step
    have join := Locator.Holds.fork h.axis.right.point lim step left.here.ends right.here.ends
    rw [← image_append,local_parts h.order] at join
    exact join
  · simp only [Book.top,Book.fork,combineStarts,Locator.fork,Locator.depth,Tree.height] at *
    omega

theorem Layer.freshAbove (h : Region X z (.node m x l r) p)
    (left : Layer X z l (lower x p) f u L cl)
    (right : Layer X (some x) r (upper x p) f v R cr) :
    ∀ a ∈ L ++ R, (Direct.bound z).val X ≤ a := by
  intro a ma
  rcases List.mem_append.mp ma with ml | mr
  · exact left.here.above _ ml
  · exact Nat.le_trans h.axis.le (right.here.above _ mr)


theorem older_same (no : localJobs X f p = []) : older X f p = p := by
  apply List.filter_eq_self.mpr
  intro i hi
  by_cases yes : f (num X i) = true
  · have m : i ∈ localJobs X f p := List.mem_filter.mpr ⟨hi,yes⟩
    rw [no] at m
    contradiction
  simp [yes]

theorem Local.inherit (no : localJobs X f p = [])
    (base : Index X z t (older X f p) s)
    (above : ∀ a ∈ A, (bound z).val X ≤ a) : Local X z t p f (reuse s) A := by
  rw [older_same no] at base
  have blank : batchOf f (image X p) = [] := by rw [← image_batch,no]; rfl
  refine ⟨above,?_,⟨base.root.page,fun _ => none,
    .run (by omega) trivial (fun _ _ _ => rfl),?_,fun _ _ _ _ => rfl⟩,base.root.starts,?_,
    ⟨base.root.short,Nat.zero_le _⟩,?_⟩
  · rw [Anchors,no]
    exact ⟨List.nil_subset _,Nat.zero_le _⟩
  · intro x _ _ _ i hi
    by_cases h : f i = true
    · have bad : i ∈ batchOf f (image X p) :=
        List.mem_filter.mpr ⟨(chosen_feasible _ _).1 i hi, h⟩
      rw [blank] at bad
      contradiction
    exact Bool.eq_false_iff.mpr h
  · rw [no]; exact .nil
  · rw [no]; exact Owner.Fits.empty _

theorem phi_nil (X : Times τ) (z : Fence τ) (p : Pool τ.T) : phi X z p [] = 0 := by
  apply Score.empty (Nat.zero_le _)
  rintro x _ _ ⟨_,k,m,_⟩
  contradiction

theorem reuse_ok (no : localJobs X f p = [])
    (base : Index X z t (older X f p) s) : Layer X z t p f (reuse s) [] 0 := by
  induction t generalizing z p s with
  | empty => exact ⟨Local.inherit no base (by simp),(phi_nil ..).symm⟩
  | node m x l r il ir =>
    have left : localJobs X f (lower x p) = [] := by rw [← jobs_lower,no]; rfl
    have right : localJobs X f (upper x p) = [] := by rw [← jobs_upper,no]; rfl
    have a := base.left
    have b := base.right
    rw [older_lower] at a
    rw [older_upper] at b
    exact ⟨Local.inherit no base (by simp),[],[],0,0,il left a,ir right b,Within.refl [],
      by rw [phi_nil]⟩


theorem Layer.reuse_old (old : Layer X z t p f u A c) (no : localJobs X f p = [])
    (base : Index X z t (older X f p) s) : Layer X z t p f (reuse s) A c := by
  induction t generalizing z p u s A c with
  | empty => exact ⟨Local.inherit no base old.here.above,old.2⟩
  | node m x l r il ir =>
    have left : localJobs X f (lower x p) = [] := by rw [← jobs_lower,no]; rfl
    have right : localJobs X f (upper x p) = [] := by rw [← jobs_upper,no]; rfl
    have a := base.left
    have b := base.right
    rw [older_lower] at a
    rw [older_upper] at b
    obtain ⟨h,L,R,cl,cr,le,re,sub,eq⟩ := old
    exact ⟨Local.inherit no base h.above,_,_,_,_,il le left a,ir re right b,sub,eq⟩

end Interval.Live
