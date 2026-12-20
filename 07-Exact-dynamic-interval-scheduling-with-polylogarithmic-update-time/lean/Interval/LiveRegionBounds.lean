module

public import Interval.LivePlanBounds

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Tree Token Slots finish LegalStream)
variable {τ : Domain}

namespace Width

def leaves (t : Tree τ) := Eval.vertices t + 1

theorem leaf_sum (m : Nat) (x : Token τ) (l r : Tree τ) :
    leaves (.node m x l r) = leaves l + leaves r := by
  simp only [leaves,Eval.vertices]; omega

theorem leaves_pos (t : Tree τ) : 0 < leaves t := Nat.succ_pos _

def Keys (n : Nat) (xs : Pool τ.T) := ∀ i ∈ xs, i.key < n

variable {n m h d : Nat} {t l r : Tree τ} {x : Token τ} {p q : Pool τ.T}
  {s : Spine τ} {b u v : Book τ} {y : Table τ}

theorem Keys.lower (a : Keys n p) (x : Token τ) : Keys n (Direct.lower x p) :=
  fun i hi => a i (List.mem_filter.mp hi).1

theorem Keys.upper (a : Keys n p) (x : Token τ) : Keys n (Direct.upper x p) :=
  fun i hi => a i (List.mem_filter.mp hi).1

theorem Keys.join (a : Keys n p) (b : Keys n q) : Keys n (p++q) := by
  intro i hi
  exact (List.mem_append.mp hi).elim (a i) (b i)

theorem Keys.pair {a b : Owner τ} (x : Keys n a.jobs) (y : Keys n b.jobs) :
    Keys n (Owner.pair a b).jobs := by
  rw [Owner.pair,Owner.jobs]
  split
  · simp [Keys]
  · exact x.join y

structure Top (d : Nat) (s : Spine τ) : Prop where
  main : Page d s.top
  starts : Directory s.starts

def Columns : Tree τ → Spine τ → Prop
  | .empty,s => Top (leaves (.empty : Tree τ)) s
  | .node m x l r,s =>
    Top (leaves (.node m x l r)) s ∧ Columns l s.left ∧ Columns r s.right

structure Local (n d : Nat) (u : Book τ) : Prop where
  main : Top d u.main
  mask : Page d u.mask.top
  ends : Directory u.ends
  count : u.bag.count ≤ d
  slots : Keys n u.bag.jobs

def Board (n : Nat) : Tree τ → Book τ → Prop
  | .empty,u => Local n (leaves (.empty : Tree τ)) u
  | .node m x l r,u =>
    Local n (leaves (.node m x l r)) u ∧ Board n l u.left ∧ Board n r u.right

def Boards (n : Nat) (t : Tree τ) : Frames τ → Prop
  | [] => True
  | b::bs => Board n t b.patch ∧ Boards n t bs

theorem Columns.here (a : Columns t s) : Top (leaves t) s := by
  cases t
  · exact a
  · exact a.1

theorem Columns.left (a : Columns (.node m x l r) s) : Columns l s.left := a.2.1
theorem Columns.right (a : Columns (.node m x l r) s) : Columns r s.right := a.2.2

theorem Columns.empty (t : Tree τ) : Columns t .empty := by
  induction t with
  | empty => exact ⟨.run True.intro,.blank⟩
  | node _ _ _ _ il ir => exact ⟨⟨.run True.intro,.blank⟩,il,ir⟩

theorem Board.here (a : Board n t u) : Local n (leaves t) u := by
  cases t
  · exact a
  · exact a.1

theorem Board.view (a : Board n t u) : View (leaves t) u.top :=
  ⟨leaves_pos t,⟨a.here.mask,a.here.main.main⟩,a.here.main.starts,a.here.ends⟩

theorem Board.left (a : Board n (.node m x l r) u) : Board n l u.left := a.2.1
theorem Board.right (a : Board n (.node m x l r) u) : Board n r u.right := a.2.2

theorem Board.base (a : Board n t u) : Columns t u.main := by
  induction t generalizing u with
  | empty => exact a.here.main
  | node _ _ _ _ il ir => exact ⟨a.here.main,il a.left,ir a.right⟩

theorem Boards.current {bs : Frames τ} (a : Boards n t bs) :
    Columns t (Live.current bs) := by
  cases bs
  · exact Columns.empty _
  · exact a.1.base

theorem Board.reuse (a : Columns t s) : Board n t (Live.reuse s) := by
  have root : Local n (leaves t) (Live.reuse s) :=
    ⟨a.here,.run True.intro,.blank,Nat.zero_le _,by simp [Keys,Live.reuse,Owner.jobs]⟩
  induction t generalizing s with
  | empty => exact root
  | node _ _ _ _ il ir =>
    refine ⟨root,il a.left ?_,ir a.right ?_⟩ <;>
      exact ⟨Columns.here (by first | exact a.left | exact a.right),
        .run True.intro,.blank,Nat.zero_le _,by simp [Keys,Live.reuse,Owner.jobs]⟩

theorem Board.single {i : Job τ.T} (a : i.key < n) : Board n .empty (Book.single i) :=
  ⟨⟨.run True.intro,.one ..⟩,.run True.intro,.one ..,Nat.le_refl _,
    by simpa [Book.single,Owner.jobs,Keys]⟩

theorem Board.fork (a : Board n l u) (b : Board n r v) (x : Token τ)
    (z : Data (leaves l+leaves r) y) (m : Nat) :
    Board n (.node m x l r) (.fork x y u v) := by
  rw [Board,leaf_sum]
  exact ⟨⟨⟨z.full,a.here.main.starts.fork b.here.main.starts (show 1 ≤ 2 by decide)⟩,
    z.mask,a.here.ends.fork b.here.ends (show 1 ≤ 2 by decide),
    Nat.add_le_add a.here.count b.here.count,a.here.slots.pair b.here.slots⟩,a,b⟩

end Width
end Interval.Live
