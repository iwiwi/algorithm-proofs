module
public import Planar.SHeap
public import Planar.QExtract

@[expose] public section

namespace Planar.SCPU
open Cell QFast
variable {V : Type}

namespace Sheet
def seed : Page V → Bool
  | .seed .. => true
  | .rect .. => false
def offer : Page V → Option Nat
  | .seed _ y => y
  | .rect _ => none
def nr : Page V → Nat
  | .seed .. => 0
  | .rect t => t.n
def nc : Page V → Nat
  | .seed .. => 0
  | .rect t => t.m
def price : Page V → Nat → Nat → Nat
  | .seed .. => fun _ _ => 0
  | .rect t => t.price
def score (p : Page V) : QMinimum.Score := fun i j => price p i j

theorem size (p : Page V) :
    (if seed p then 1 else nr p+nc p) = p.size := by cases p <;> rfl
theorem rows (p : Page V) : nr p ≤ p.size := by
  cases p <;> simp [nr,Page.size]
theorem cols (p : Page V) : nc p ≤ p.size := by
  cases p <;> simp [nc,Page.size]

def tag (e : V → Nat) (z : Option (V × Nat)) : Pos :=
  z.map (fun y => (e y.1,y.2))

def seen (p : Page V) (s : Frame) :=
  Trie.array p.size (fun j => token (s.seen j))
def record (p : Page V) (s : Frame) := pair (seen p s) (engine s.engine)

structure Range (p : Page V) (s : Frame) (W : Nat) : Prop where
  storage : Fits s.engine p.size
  stamps : ∀ j, s.atRow j ≤ W
  finite : ∀ j, p.size ≤ j → s.seen j = none
  trivial : seed p = true → s.engine = blank.engine

variable {p : Page V} {s : Frame} {W k a : Nat}

theorem Range.start (p : Page V) (W : Nat) : Range p p.init W := by
  refine ⟨?_,?_,fun _ _ => Page.init_empty ..,?_⟩
  · cases p with
    | seed => exact Fits.empty _
    | rect t => exact Fits.start _ (rows (.rect t)) (cols (.rect t))
  · intro j;rw [Frame.atRow,Page.init_empty];exact Nat.zero_le _
  · cases p <;> simp [seed,Page.init]

theorem Range.put (r : Range p s W) (b : k < p.size) (u : a ≤ W) :
    Range p (p.put s k a) W := by
  refine ⟨?_,?_,?_,?_⟩
  · cases p with
    | seed => exact r.storage
    | rect t =>
      unfold Page.put update
      dsimp only
      split
      · exact r.storage.insert _ _ (cols (.rect t)) (Nat.le_of_lt b)
      · exact r.storage.erase _ _ (rows (.rect t)) (Nat.le_trans (Nat.sub_le ..) (Nat.le_of_lt b))
  · intro j;rw [Frame.atRow,Page.seen_put];split
    · exact u
    · exact r.stamps _
  · intro j h;rw [Page.seen_put,ite_eq_right (by omega)];exact r.finite j h
  · cases p with
    | seed => exact r.trivial
    | rect => simp [seed]

theorem Range.lift (r : Range p s W) (b : W ≤ a) : Range p s a :=
  ⟨r.storage,fun j => Nat.le_trans (r.stamps j) b,r.finite,r.trivial⟩

theorem Range.depth (r : Range p s W) (o : p.Ok s) :
    s.engine.rows.height ≤ p.size.log2+1 ∧ s.engine.cols.height ≤ p.size.log2+1 := by
  cases p with
  | seed =>
    rw [r.trivial rfl]
    exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | rect t =>
    change Aligned t s at o
    have w := QMinimum.Heap.deep (Page.rect t).size
    have a := rows (Page.rect t);have b := cols (Page.rect t)
    change t.n ≤ _ at a;change t.m ≤ _ at b
    exact ⟨o.horiz.tall (by omega),o.vert.tall (by omega)⟩

theorem start_engine (p : Page V) :
    QMinimum.Heap.start (score p) (nr p) (nc p) = p.init.engine := by
  cases p <;> rfl

theorem update_engine (p : Page V) (s : Frame) (k a : Nat) :
    (if seed p then s.engine else
      if decide (k < nr p) then s.engine.insert (score p) (enroll s k a).offset (nr p) (nc p) k
      else s.engine.erase (score p) s.offset (nr p) (nc p) (k-nr p)) = (p.put s k a).engine := by
  cases p with
  | seed => rfl
  | rect t =>
    by_cases h : k < t.n <;> simp [seed,nr,nc,Page.put,update,h] <;> rfl

theorem offer_eq (e : V → Nat) (p : Page V) (s : Frame) :
    let q := s.engine.top
    let i := Memo.row q
    let j := Memo.col q
    let y := if seed p then
        (if (s.seen 0).isSome then none else offer p)
      else if q.isSome then some (s.atRow i + price p i j) else none
    y.map (fun v => (e (p.vertex (nr p+j)),v)) = tag e (p.front s) := by
  cases p with
  | seed v z =>
    simp only [seed,offer,Page.vertex,Page.front,tag,↓reduceIte]
    cases s.seen 0 <;> cases z <;> rfl
  | rect t =>
    simp only [seed,nr,price,Page.vertex,Page.front,tag,Bool.false_eq_true,↓reduceIte,
      Nat.not_lt.mpr (Nat.le_add_right ..),Nat.add_sub_cancel_left]
    cases s.engine.top <;> rfl

end Sheet

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I}
   {A : I → Type} {e : (i : I) → A i → Nat} {p : (i : I) → Page (A i)}
   {s : I → Frame} {W j : I → Nat}

structure Sheet (G : Ctx I) {A : I → Type} (e : (i : I) → A i → Nat)
    (p : (i : I) → Page (A i)) : Prop where
  seed : G.Test (fun i => SCPU.Sheet.seed (p i))
  offer : G.Opt (fun i => SCPU.Sheet.offer (p i))
  rows : G.Idx (fun i => SCPU.Sheet.nr (p i))
  cols : G.Idx (fun i => SCPU.Sheet.nc (p i))
  score : G.Grid (fun i => SCPU.Sheet.score (p i))
  vertex : ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃j : J → Nat⦄,
    Access G H f → H.Idx j → H.Idx (fun w => e (f w) ((p (f w)).vertex (j w)))

theorem Sheet.pull (u : G.Sheet e p) (q : Access G H f) :
    H.Sheet (A:=fun j => A (f j)) (fun j => e (f j)) (fun j => p (f j)) :=
  ⟨u.seed.pull q,u.offer.pull q,u.rows.pull q,u.cols.pull q,u.score.pull q,
    fun ⦃_ _ _ _⦄ h => u.vertex (q.comp h)⟩

theorem Sheet.size (u : G.Sheet e p) : G.Idx (fun i => (p i).size) :=
  (Idx.choose u.seed (Idx.const _ 1) (u.rows.add u.cols)).same (fun _ => SCPU.Sheet.size _)

theorem Sheet.start (u : G.Sheet e p) :
    G.Paid (fun i => SCPU.Sheet.record (p i) (p i).init) (fun i => (p i).size) := by
  have v := (Engine.start u.score u.rows u.cols).le (t:=fun i => (p i).size)
    (fun i => SCPU.Sheet.cols _)
  have z := u.size.array (f:=fun i j => token ((p i).init.seen j))
    ((atPlace G _).null.same (by intro v;rw [Page.init_empty];rfl))
  exact z.pair (v.same (fun _ => congrArg engine (SCPU.Sheet.start_engine _)))

end Ctx
end Planar.SCPU
