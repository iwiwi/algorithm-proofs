module

public import Interval.DirectLayer

@[expose] public section

namespace Interval.Direct

open OrderedKeys (Token Tree)
open Rope (Shows Full)

variable {τ : Domain} {X : Times τ} {z : Fence τ} {t l r : Tree τ} {x : Token τ}
  {m c cl cr : Nat} {p : Pool τ.T} {f : Fresh} {s : IndexTree τ}
  {u v : Book τ} {A L R : List Nat} {w : Table τ}

theorem mapped_parts (X : Times τ) (x : Token τ) (o : InOrder p) :
    image X (lower x p) ++ image X (upper x p) = image X p := by
  rw [← image_append, o.parts]

theorem pair_facts (h : Region X z (.node m x l r) p)
    (left : Layer X z l (lower x p) f u L cl)
    (right : Layer X (some x) r (upper x p) f v R cr) :
    Pair X ((Direct.bound z).val X) (coord X x.time)
      (image X (lower x p)) (image X (upper x p)) f L R u.top v.top := by
  refine ⟨h.axis.le,h.ends x,right.here.above,h.left.regular,h.right.regular,?_,
    left.here.data,right.here.data⟩
  rw [mapped_parts X x h.order]
  exact h.regular

theorem Layer.fork (h : Region X z (.node m x l r) p)
    (left : Layer X z l (lower x p) f u L cl)
    (right : Layer X (some x) r (upper x p) f v R cr)
    (data : DataOK X (Point.val X (Direct.bound z)) (image X p) f A w)
    (above : ∀ a ∈ A, (Direct.bound z).val X ≤ a) (fits : Within (L ++ R) A) :
    Layer X z (.node m x l r) p f (Book.fork w u v) A (cl+cr+bank X z p A) := by
  have contains := left.here.contains.append right.here.contains
  rw [anchors_parts X f x h.order] at contains
  have owned := left.here.payload
  have rest := right.here.payload
  rw [← jobs_lower] at owned
  rw [← jobs_upper] at rest
  exact ⟨⟨above,contains.trans fits,data,Owner.Fits.pair owned rest⟩, L,R,cl,cr,
    left,right,fits,rfl⟩

theorem Layer.freshAbove (h : Region X z (.node m x l r) p)
    (left : Layer X z l (lower x p) f u L cl)
    (right : Layer X (some x) r (upper x p) f v R cr) :
    ∀ a ∈ L ++ R, (Direct.bound z).val X ≤ a := by
  intro a ma
  rcases List.mem_append.mp ma with ml | mr
  · exact left.here.above _ ml
  · exact Nat.le_trans h.axis.le (right.here.above _ mr)

theorem Local.inherit (no : localJobs X f p = [])
    (base : Index X z t (older X f p) s) : Local X z t p f (reuse s) [] := by
  have src := base.root
  rw [image_base] at src
  have blank : batchOf f (image X p) = [] := by rw [← image_batch,no]; rfl
  have data := inherit_ok (A := []) (a := 0) src (Nat.le_refl _) (fun x _ _ i hi =>
    show f i = false from by
      by_cases h : f i = true
      · have bad : i ∈ batchOf f (image X p) :=
          List.mem_filter.mpr ⟨(chosen_feasible _ _).1 i hi, h⟩
        rw [blank] at bad
        contradiction
      exact Bool.eq_false_iff.mpr h)
  refine ⟨by simp,?_,data,?_⟩
  · rw [Anchors,no]
    exact Within.refl _
  · rw [no]; exact Owner.Fits.empty _

theorem reuse_ok (no : localJobs X f p = [])
    (base : Index X z t (older X f p) s) : Layer X z t p f (reuse s) [] 0 := by
  induction t generalizing z p s with
  | empty => exact ⟨Local.inherit no base,(Fast.no_bank ..).symm⟩
  | node m x l r il ir =>
    have left : localJobs X f (lower x p) = [] := by rw [← jobs_lower,no]; rfl
    have right : localJobs X f (upper x p) = [] := by rw [← jobs_upper,no]; rfl
    have a := base.left
    have b := base.right
    rw [older_lower] at a
    rw [older_upper] at b
    exact ⟨Local.inherit no base,[],[],0,0,il left a,ir right b,Within.refl [],
      by simp only [bank, Fast.no_bank]⟩

def single (b : Point τ) (i : Job τ.T) : Table τ :=
  let y := (Point.center i.l).next
  let take : Rope τ := .run (some ⟨1, .center i.r⟩)
  let g := if b.lt y then take else Rope.fork y take (.run none)
  ⟨g,g⟩

theorem single_ok {b : Point τ} {i : Job τ.T} (ob : b.Ok X)
    (hi : Known X i) (f : Fresh) :
    DataOK X (b.val X) [num X i] f [(num X i).r] (single b i) := by
  let y := (Point.center i.l).next
  let F : Rope.Picture := fun t => if t ≤ (num X i).l then some ⟨1, (num X i).r⟩ else none
  have center : (Point.center i.l).Real X := ⟨hi.1,rfl⟩
  have key : y.Low X := center.next_low.1
  have eq : y.val X = (num X i).l+1 := by rw [hi.coords.1]; exact center.next_low.2
  have yes (c : Nat) (nz : 0 < c) (le : c ≤ y.val X) :
      Shows X F 0 c (.run (some ⟨1,.center i.r⟩)) := by
    refine .run nz ⟨Nat.zero_lt_one,hi.real⟩ ?_
    intro t _ tc
    rw [show F t = _ from ite_eq_left (show t ≤ (num X i).l by omega), hi.coords.2]
    rfl
  have showPage : Shows X F 0 (b.val X + 1) (single b i).full := by
    change Shows X F _ _ (if b.lt y then _ else _)
    simp only [Point.lt_iff ob key.ok]
    split
    next lt => exact yes _ (Nat.succ_pos _) lt
    next ge =>
      dsimp only [y] at eq ge
      refine .fork key (yes (Point.val X (Point.center i.l).next) (by omega) (Nat.le_refl _)) (.run (by omega) True.intro ?_)
        ⟨Nat.zero_le _, Nat.zero_le _⟩
      intro t yt _
      simp [F,show ¬ t ≤ (num X i).l by omega,tagVal]
  refine ⟨⟨F,showPage,?_⟩,F,showPage,?_⟩
  · intro t _ _
    unfold F
    split
    next h => simp [Label,scan,imageOf,h,Nat.not_le_of_gt (num X i).pos,Out.add]
    next h => simp [Label,Clean,chosen,h]
  · intro t _ _
    by_cases h : t ≤ (num X i).l <;> simp [Rope.output,F,scan,Out.add,h]

end Interval.Direct
