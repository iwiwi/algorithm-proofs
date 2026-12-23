module

public import RangeLIS.Books

@[expose] public section

/-!
Gathering the grouped profiles and accelerating the rightmost active terminal search.
-/

namespace RangeLIS.Fast
open Code

/-! Materialize a list of the outer nodes created by a sequence of
insertions. In the empty tree one path suffices because all subtrees
of equal height have equal handles. -/

structure Entry where
  word : List Nat
  start : Nat
  depth : Nat

def Entry.name (H : Nat) (v : Entry) :=
  V.pair (.num (width v.depth)) (index H v.word v.start v.depth)

def Entry.ok (H : Nat) (U : Pool) (x : Entry) :=
  x.word.length ≤ width H ∧ x.start+width x.depth ≤ width H ∧
    Ready H U x.word x.start x.depth

def inserted (w : List Nat) (x : Nat) : Nat → Nat → List Entry
  | s, 0 => [⟨w,s,0⟩]
  | s, h+1 => ⟨w,s,h+1⟩ :: if x ≤ s+width h then inserted w x s h else inserted w x (s+width h) h

def Visible (H : Nat) (xs : List Entry) (w : List Nat) (s d : Nat) :=
  ∃ v ∈ xs, v.name H = Entry.name H ⟨w,s,d⟩

def Covers (H : Nat) (xs : List Entry) (w : List Nat) : Nat → Nat → Prop
  | s, 0 => Visible H xs w s 0
  | s, d+1 => Visible H xs w s (d+1) ∧
    Covers H xs w s d ∧ Covers H xs w (s+width d) d

variable {H s a d t x z : Nat} {w : List Nat} {xs ys : List Entry} {U : Pool}

theorem insertedLength (w : List Nat) (x s d : Nat) : (inserted w x s d).length = d+1 := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih => rw [inserted,List.length_cons]; split <;> rw [ih]

theorem insertedOk (sz : w.length ≤ width H) (hi : s+width d ≤ width H) (r : Ready H U w s d) :
    ∀ v ∈ inserted w x s d, v.ok H U := by
  induction d generalizing s with
  | zero =>
    intro v mem
    have eq : v = ⟨w,s,0⟩ := List.mem_singleton.mp mem
    exact eq ▸ (show Entry.ok H U ⟨w,s,0⟩ from ⟨sz,hi,r⟩)
  | succ d ih =>
    intro v mem
    rw [inserted] at mem
    rcases List.mem_cons.mp mem with rfl|t
    · exact ⟨sz,hi,r⟩
    have := width_next d
    split at t
    · exact ih (by omega) r.2.1 v t
    · exact ih (by omega) r.2.2 v t

theorem Covers.root (h : Covers H xs w s d) : Visible H xs w s d := by
  cases d with
  | zero => exact h
  | succ => exact h.1

theorem Visible.more (h : Visible H xs w s d) (sub : xs ⊆ ys) : Visible H ys w s d := by
  obtain ⟨v,m,e⟩ := h
  exact ⟨v,sub m,e⟩

theorem Covers.more (h : Covers H xs w s d) (sub : xs ⊆ ys) : Covers H ys w s d := by
  induction d generalizing s with
  | zero => exact h.root.more sub
  | succ d ih => exact ⟨h.root.more sub,ih h.2.1,ih h.2.2⟩

theorem Covers.skip (h : Covers H xs w s d) (out : ¬(s < x ∧ x ≤ s+width d)) :
    Covers H xs (x::w) s d := by
  have v : ∀ a k, Visible H xs w a k → ¬(a < x ∧ x ≤ a+width k) → Visible H xs (x::w) a k := by
    intro a k mem bad
    obtain ⟨v,m,e⟩ := mem
    refine ⟨v,m,e.trans ?_⟩
    simp only [Entry.name,index_skip H w bad]
  induction d generalizing s with
  | zero => exact v _ _ h out
  | succ d ih =>
    have := width_next d
    exact ⟨v _ _ h.1 out,ih h.2.1 (by omega),ih h.2.2 (by omega)⟩

theorem Covers.prepend (h : Covers H xs w s d) (x : Nat) :
    Covers H (inserted (x::w) x s d ++ xs) (x::w) s d := by
  induction d generalizing s with
  | zero => exact ⟨_,List.mem_cons_self ..,rfl⟩
  | succ d ih =>
    rw [inserted,List.cons_append]
    refine ⟨⟨_,List.mem_cons_self ..,rfl⟩,?_⟩
    split
    · exact ⟨(ih h.2.1).more (List.subset_cons_of_subset _ (List.Subset.refl _)),
        (h.2.2.skip (by omega)).more (List.subset_cons_of_subset _ (List.subset_append_right ..))⟩
    · exact ⟨(h.2.1.skip (by omega)).more (List.subset_cons_of_subset _ (List.subset_append_right ..)),
        (ih h.2.2).more (List.subset_cons_of_subset _ (List.Subset.refl _))⟩

theorem emptyCover (H x s d t : Nat) : Covers H (inserted [] x s d) [] t d := by
  induction d generalizing s t with
  | zero =>
    refine ⟨_,List.mem_cons_self ..,?_⟩
    simp only [Entry.name,base_same H s t]
  | succ d ih =>
    rw [inserted]
    refine ⟨⟨_,List.mem_cons_self ..,?_⟩,?_⟩
    · simp only [Entry.name,base_same H s t]
    split <;> exact ⟨(ih _ _).more (List.subset_cons_of_subset _ (List.Subset.refl _)),
      (ih _ _).more (List.subset_cons_of_subset _ (List.Subset.refl _))⟩

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

def pathBody : Code :=
  let m := arg.L.L.quot (lit 2)
  let x := arg.R
  let sub := fun v a => ((m.fork v).fork a).seq .again
  let next := Code.test (m.less x) (sub arg.L.R.R.R (x.minus m)) (sub arg.L.R.R.L x)
  arg.L.fork (.test arg.L.R.R.tag next (lit 0))

def pathCode := Code.fn pathBody

variable {H s d x l r : Nat} {w A : List Nat} {b : Budget} {v : V} {U : Pool}

theorem pathRun (hp : 2 ≤ b.cap) (H : Nat) (w : List Nat) (x s d : Nat) (p : Code) :
    Work b p pathCode (.pair (Entry.name H ⟨w,s,d⟩) (.num (x-s)))
      (line (Entry.name H) (inserted w x s d)) (d+1) := by
  induction d generalizing s with
  | zero =>
    have e := Work.same b pathBody (.pair (Entry.name H ⟨w,s,0⟩) (.num (x-s)))
    exact Work.enter (e.L.fork (e.L.R.R.atom Work.zero))
  | succ d ih =>
    have e := Work.same b pathBody (.pair (Entry.name H ⟨w,s,d+1⟩) (.num (x-s)))
    have m := (e.L.L.quot (Work.lit hp)).out (congrArg V.num (width_half d))
    rw [inserted,line]
    apply Work.enter
    refine Work.weaken (e.L.fork (u := d+1) ?_) (by omega)
    apply e.L.R.R.node
    split
    · exact m.ge e.R (by omega) (((m.fork e.L.R.R.L).fork e.R).use (ih s).again)
    · have r := (e.R.minus m).out (congrArg V.num (show x-s-width d=x-(s+width d) by omega))
      exact m.lt e.R (by omega) (((m.fork e.L.R.R.R).fork r).use (ih (s+width d)).again)

def sweepBody : Code :=
  let w := arg.L.L.R.L
  let key := (arg.L.R.fork arg.R.L).seq accessCode
  let x := w.fork windowCode
  let path := fun t => (x.fork t).seq pathCode
  let next := (arg.L.fork ((arg.R.L.plus (lit 1)).fork arg.R.R)).seq .again
  .test (arg.R.L.less arg.R.R) (((path key).fork next).seq joinCode) (path (lit 1))

def sweepCode := Code.fn sweepBody

def pathCount (H n : Nat) := (n+1)*(H+1)
def sweepCost (H n : Nat) := (n+1)*(3*(H+2))

structure Listed (H : Nat) (A : List Nat) (l r : Nat) (U : Pool) (xs : List Entry) : Prop where
  size : xs.length = pathCount H (r-l)
  valid : ∀ x ∈ xs, x.ok H U
  full : ∀ i, l ≤ i → i ≤ r → Covers H xs (part A i r) 0 H

theorem sweep (hp : width H+1 ≤ b.cap) (read : Reader H v A)
    (size : A.length ≤ width H) (hi : r ≤ A.length) (lr : l ≤ r)
    (hist : History b H A v l r U) (p : Code) :
    ∃ xs, Listed H A l r U xs ∧
      Work b p sweepCode (windowArgs H v l r) (line (Entry.name H) xs) (sweepCost H (r-l)) := by
  have one : 1 ≤ b.cap := by omega
  have two : 2 ≤ b.cap := by have := width_pos H; omega
  generalize eq : r-l = n
  induction n generalizing l with
  | zero =>
    subst_vars
    have e : l = r := by omega
    subst l
    have a := Work.same b sweepBody (windowArgs H v r r)
    obtain ⟨ok,run⟩ := hist r (Nat.le_refl _) (Nat.le_refl _)
    rw [part_self] at ok run
    have path := pathRun two H [] 1 0 H sweepBody
    refine ⟨inserted [] 1 0 H,⟨?_,?_,?_⟩,?_⟩
    · simp [pathCount,insertedLength]
    · exact insertedOk (by simp) (by omega) ok
    · intro i lo up
      rw [show i=r by omega,part_self]
      exact emptyCover ..
    · exact (Work.enter (a.R.L.ge a.R.R (Nat.le_refl _)
        (((a.L.L.R.L.fork run.reframe).fork (Work.lit one)).use path))).weaken
          (by simp [sweepCost]; omega)
  | succ n ih =>
    obtain ⟨ys,y,past⟩ := ih (l := l+1) (by omega) (fun i a c => hist i (by omega) c) (by omega)
    have low : l < A.length := by omega
    have lt : l < r := by omega
    have hit := List.getElem?_eq_getElem low
    have e := part_cons hit lt
    obtain ⟨ok,run⟩ := hist l (Nat.le_refl _) lr
    let xs := inserted (part A l r) A[l] 0 H
    have sz : xs.length = H+1 := insertedLength ..
    have added := insertedOk (x := A[l]) (Nat.le_trans (part_sub ..).length_le size) (by omega) ok
    refine ⟨xs++ys,⟨?_,?_,?_⟩,?_⟩
    · rw [List.length_append,sz,y.size,pathCount,pathCount,eq,show r-(l+1)=n by omega,Nat.succ_mul (n+1)]
      omega
    · intro a mem
      exact (List.mem_append.mp mem).elim (added a) (y.valid a)
    · intro i lo up
      rcases Nat.lt_or_eq_of_le lo with gt|rfl
      · exact (y.full _ gt up).more (List.subset_append_right ..)
      unfold xs
      rw [e]
      exact (y.full _ (Nat.le_refl _) (by omega)).prepend _
    have a := Work.same b sweepBody (windowArgs H v l r)
    have key := (a.L.R.fork a.R.L).use (read hp sweepBody _ _ hit)
    have path := pathRun two H (part A l r) A[l] 0 H sweepBody
    have now := ((a.L.L.R.L.fork run.reframe).fork key).seq path
    have inc := a.R.L.plus (Work.lit one) (by omega : l+1 ≤ b.cap)
    have next := (a.L.fork (inc.fork a.R.R)).use past.again
    exact (Work.enter (a.R.L.lt a.R.R lt ((now.fork next).seq
      (joinRun (Entry.name H) xs ys _)))).weaken (by unfold sweepCost; rw [sz,Nat.succ_mul (n+1)]; omega)

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

/-! At a value node, visit u binary levels at once. Return the suffix
of complete siblings strictly to the right of the reached node. Include
the node itself exactly when it is a leaf. -/

def skip (d u : Nat) := if d ≤ u then 0 else step d u
def lower (s d u i : Nat) := s+i+skip d u
def band (w : List Nat) (s d u i : Nat) := env w (lower s d u i) (s+width d)
def groupIn (H : Nat) (v : V) (d u i : Nat) :=
  V.pair v (.pair (scale d u) (.pair (.num i) (emptyTab H)))

def groupOut (H : Nat) (w : List Nat) (s d u i : Nat) :=
  V.pair (tab H 0 (band w s d u i)) (index H w (s+i) (d-u))

def takeBody : Code :=
  let tree := arg.L
  let w := arg.R.L.L
  let endp := arg.R.L.R
  let half := w.quot (lit 2)
  let i := arg.R.R.L
  let empty := arg.R.R.R
  let next := fun v a => (v.fork ((half.fork endp).fork (a.fork empty))).seq .again
  let add := ((arg.L.L.fork arg.R.L.R.R.L).seq combineCode).fork arg.L.R
  let l := (next tree.R.L i).keep add
  let r := next tree.R.R (i.minus half)
  let stop := (Code.test tree.R.tag empty tree.L).fork tree
  .test (endp.less w) (.test (i.less half) l r) stop

def takeGroup := Code.fn takeBody
def takeSteps (H u : Nat) := (u+1)*(H+2)

variable {H d u i s : Nat} {b : Budget} {U : Pool} {w : List Nat} {p : Code}

theorem skipLe (d u : Nat) : skip d u ≤ step d u := by
  unfold skip; split <;> omega

theorem skipNext (d u : Nat) : skip (d+1) (u+1) = skip d u := by
  simp [skip,scale_diff]

theorem bandEnd (top : i+step d u ≤ width d) (s : Nat) : lower s d u i ≤ s+width d := by
  have := skipLe d u
  unfold lower
  omega

theorem takeSucc (H u : Nat) : takeSteps H (u+1) = takeSteps H u + H+2 := by
  rw [takeSteps,takeSteps,Nat.succ_mul (u+1)]; omega

def Taken (b : Budget) (H u : Nat) (U : Pool) (w : List Nat) (s d i : Nat) (p : Code) :=
  Work b p takeGroup (groupIn H (index H w s d) d u i) (groupOut H w s d u i) (takeSteps H u) ∧
    Extended U H 0 (band w s d u i) (takeSteps H u)

theorem takeLeaf (tree : Ready H U w s 0) (u : Nat) (b : Budget) (p : Code) :
    Taken b H u U w s 0 0 p := by
  have e := Work.same b takeBody (groupIn H (index H w s 0) 0 u 0)
  have le : width 0 ≤ step 0 u := by simp [step]
  have lo : 1 ≤ takeSteps H u := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  unfold Taken groupOut band lower skip
  simp only [Nat.zero_le,ite_true,Nat.add_zero,Nat.zero_sub]
  exact ⟨(Work.enter (e.R.L.R.ge e.R.L.L le ((e.L.R.atom e.L.L).fork e.L))).weaken lo,
    tree.root.extendZero _⟩

theorem takeStop (H s d : Nat) (w : List Nat) (U : Pool) (b : Budget) (p : Code) :
    Taken b H 0 U w s (d+1) 0 p := by
  have e := Work.same b takeBody (groupIn H (index H w s (d+1)) (d+1) 0 0)
  have lo : 1 ≤ takeSteps H 0 := by simp [takeSteps]
  unfold Taken groupOut band lower skip
  rw [ite_eq_right (show ¬d+1 ≤ 0 by omega),step,Nat.sub_zero,Nat.add_zero s,env_plain]
  exact ⟨(Work.enter (e.R.L.R.ge e.R.L.L (Nat.le_refl _) ((e.L.R.node e.R.R.R).fork e.L))).weaken lo,
    (Held.constant ..).extendZero _⟩

theorem takeRun (hp : 2 ≤ b.cap) (len : w.length ≤ b.cap)
    (tree : Ready H U w s d) (al : aligned (step d u) i) (top : i+step d u ≤ width d)
    (p : Code) : Taken b H u U w s d i p := by
  induction d generalizing u s i with
  | zero =>
    rw [show i=0 by simpa [step] using top]
    exact takeLeaf tree u b p
  | succ d ih =>
    cases u with
    | zero =>
      have z : i = 0 := by simp only [step,Nat.sub_zero] at top; omega
      rw [z]
      exact takeStop ..
    | succ u =>
      rw [scale_diff] at top al
      rw [width_next] at top
      let X := groupIn H (index H w s (d+1)) (d+1) (u+1) i
      have e := Work.same b takeBody X
      have m := (e.R.L.L.quot (Work.lit hp)).out (congrArg V.num (width_half d))
      have k := m.fork (e.R.L.R.out (congrArg V.num (scale_diff d u)))
      have small : step (d+1) (u+1) < width (d+1) := by
        rw [scale_diff,width_next]
        have := width_mono (show d-u ≤ d by omega)
        have := width_pos d
        unfold step; omega
      have endp : s+width d+width d = s+width (d+1) := by rw [width_next]; omega
      by_cases lt : i < width d
      · have sub := al.next (end_aligned ..) lt
        obtain ⟨run,L,lc,data⟩ := ih tree.2.1 al sub
        obtain ⟨add,K,kc,joined⟩ := combine_work len (bandEnd sub s) (Nat.le_add_right ..)
          data (tree.2.2.root.extend L) takeBody
        have z := Work.same b takeBody (V.pair (groupOut H w s d u i) X)
        have q := (z.L.L.fork (z.R.L.R.R.L.out (index_summary H w (s+width d) d))).use add
        have left := (e.L.R.L.fork (k.fork (e.R.R.L.fork e.R.R.R))).use run.again
        have go := left.keep (q.fork z.L.R)
        unfold Taken groupOut band lower
        rw [skipNext,Nat.succ_sub_succ,←endp]
        refine ⟨(Work.enter (e.R.L.R.lt e.R.L.L small (e.R.R.L.lt m lt go))).weaken ?_,
          K++L,?_,?_⟩
        · rw [takeSucc]; omega
        · rw [List.length_append,takeSucc]; omega
        · rwa [List.append_assoc]
      · obtain ⟨run,L,lc,data⟩ := ih tree.2.2 ((end_aligned ..).minus al) (by omega)
        have right := (e.L.R.R.fork (k.fork ((e.R.R.L.minus m).fork e.R.R.R))).use run.again
        unfold Taken groupOut band lower
        rw [skipNext,Nat.succ_sub_succ,←endp,show s+i=s+width d+(i-width d) by omega]
        exact ⟨(Work.enter (e.R.L.R.lt e.R.L.L small (e.R.R.L.ge m (by omega) right))).weaken
          (by rw [takeSucc]; omega),L,by rw [takeSucc]; omega,data⟩

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

def entryJob : Code :=
  let ctx := arg.L.L
  let x := arg.L.R
  let D := (x.L.quot ctx.L).larger (lit 1)
  let i := arg.R.times D
  (x.R.fork ((x.L.fork D).fork (i.fork ctx.R))).seq takeGroup.L

def groupBatch : Code :=
  let D := (arg.R.L.quot arg.L.L).larger (lit 1)
  (arg.fork (arg.R.L.quot D)).seq (enumCode entryJob)

def fullBatch := gather groupBatch

def batchData (H u : Nat) := V.pair (.num (width u)) (emptyTab H)
def batches (u : Nat) (x : Entry) :=
  items (fun k => band x.word x.start x.depth u (pos x.depth u k)) (arity x.depth u)

def allBands (u : Nat) (xs : List Entry) := xs.flatMap (batches u)
def surface (H : Nat) (f : Curve) := tab H 0 f
def batchSteps (H u : Nat) := enumCost (width u) (takeSteps H u)
def fullSteps (H u n : Nat) := gatherCost n (batchSteps H u) (width u)

variable {b : Budget} {p : Code} {H u i k s d : Nat} {xs : List Entry} {w : List Nat}
  {x : Entry} {f : Curve} {U : Pool}

theorem depthBound (ok : x.ok H U) : width x.depth ≤ width H := by
  have := ok.2.1
  omega

theorem batchStart (one : 1 ≤ b.cap) (u H : Nat) (x : Entry) (p : Code) :
    let D := (arg.R.L.quot arg.L.L).larger (lit 1)
    let X := V.pair (batchData H u) (x.name H)
    Wire b p (arg.fork (arg.R.L.quot D)) X (.pair X (.num (arity x.depth u))) := by
  have e := Work.same b p (V.pair (batchData H u) (x.name H))
  have t := ((e.R.L.quot e.L.L).larger (Work.lit one)).out (congrArg V.num (stepDiv x.depth u))
  have eq : width x.depth / step x.depth u = arity x.depth u :=
    by rw [← step_full x.depth u,Nat.mul_div_cancel _ (step_pos ..)]; rfl
  exact e.fork ((e.R.L.quot t).out (congrArg V.num eq))

theorem batchArg (one : 1 ≤ b.cap) (cap : width x.depth ≤ b.cap)
    (lt : k < arity x.depth u) (H : Nat) (p : Code) :
    let D := (arg.L.R.L.quot arg.L.L.L).larger (lit 1)
    let a := arg.R.times D
    let body := arg.L.R.R.fork ((arg.L.R.L.fork D).fork (a.fork arg.L.L.R))
    Wire b p body (.pair (.pair (batchData H u) (x.name H)) (.num k))
      (groupIn H (index H x.word x.start x.depth) x.depth u (pos x.depth u k)) := by
  have e := Work.same b p (V.pair (.pair (batchData H u) (x.name H)) (.num k))
  have D := ((e.L.R.L.quot e.L.L.L).larger (Work.lit one)).out (congrArg V.num (stepDiv x.depth u))
  have top : k*step x.depth u+step x.depth u ≤ width x.depth := arityTop lt
  exact e.L.R.R.fork ((e.L.R.L.fork D).fork ((e.R.times D (by omega)).fork e.L.L.R))

theorem batchesSize (x : Entry) (u : Nat) : (batches u x).length ≤ width u := by
  rw [batches,itemsLength]
  exact width_mono (Nat.min_le_right ..)

theorem allSize (u : Nat) (xs : List Entry) : (allBands u xs).length ≤ xs.length * width u :=
  flatBound (fun x _ => batchesSize x u)

theorem fullBatchRun (hp : 2 ≤ b.cap) (cap : width H ≤ b.cap)
    (ok : ∀ x ∈ xs, x.ok H U) (u : Nat) (p : Code) :
    Work b p fullBatch (.pair (batchData H u) (line (Entry.name H) xs))
      (line (surface H) (allBands u xs)) (fullSteps H u xs.length) := by
  apply gatherRun (fun x _ => batchesSize x u)
  intro x hx
  have one : 1 ≤ b.cap := by omega
  have v := ok _ hx
  have sz := Nat.le_trans v.1 cap
  have fit := Nat.le_trans (depthBound v) cap
  apply (batchStart one u H x _).use
  apply Work.weaken (t := enumCost (arity x.depth u) (takeSteps H u))
  · apply enumRun one
    intro k lt
    have run := takeRun hp sz v.2.2 ⟨k,rfl⟩ (arityTop lt) (enumBody entryJob)
    exact (batchArg one fit lt H _).use run.1.L
  · exact Nat.succ_le_succ (Nat.mul_le_mul_right _ (width_mono (Nat.min_le_right ..)))

theorem allValid (hp : 2 ≤ b.cap) (cap : width H ≤ b.cap)
    (ok : ∀ x ∈ xs, x.ok H U) (mem : f ∈ allBands u xs) :
    Up f ∧ f (width H) ≤ width H ∧ Extended U H 0 f (takeSteps H u) := by
  obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp mem
  obtain ⟨k,lt,rfl⟩ := itemsMem.mp hy
  have v := ok _ hx
  have run := takeRun hp (Nat.le_trans v.1 cap) v.2.2 ⟨k,rfl⟩ (arityTop lt) arg
  exact ⟨env_up _ _ _,env_size v.1 ..,run.2⟩

def Holds (H : Nat) (fs : List Curve) (f : Curve) :=
  ∃ g ∈ fs, surface H g = surface H f

def GroupOn (b : Budget) (H u : Nat) (fs : List Curve) (w : List Nat) (s d : Nat) :=
  ∀ i, aligned (step d u) i → i+step d u ≤ width d →
    Holds H fs (band w s d u i) ∧ ∀ p, Wire b p takeGroup (groupIn H (index H w s d) d u i)
      (groupOut H w s d u i)

theorem visibleGroup (hp : 2 ≤ b.cap) (cap : width H ≤ b.cap)
    (ok : ∀ x ∈ xs, x.ok H U)
    (hot : Cached b p fullBatch (.pair (batchData H u) (line (Entry.name H) xs)))
    (v : Visible H xs w s d) (len : w.length ≤ width H) (r : Ready H U w s d) :
    GroupOn b H u (allBands u xs) w s d := by
  obtain ⟨y,mem,eq⟩ := v
  have one : 1 ≤ b.cap := by omega
  have data := ok _ mem
  have fits := Nat.le_trans (depthBound data) cap
  have z := (gatherCached hot mem).after (batchStart one u H y _)
  rcases y with ⟨v,a,t⟩
  change V.pair (.num (width t)) (index H v a t) =
    V.pair (.num (width d)) (index H w s d) at eq
  obtain ⟨wd,ne⟩ := V.pair.inj eq
  have td : t = d := by
    have e : width t = width d := V.num.inj wd
    rcases Nat.lt_trichotomy t d with lt | eq | gt
    · have l := width_mono (show t+1 ≤ d from lt)
      rw [width_next] at l; have := width_pos t; omega
    · exact eq
    · have l := width_mono (show d+1 ≤ t from gt)
      rw [width_next] at l; have := width_pos d; omega
  subst t
  intro i al top
  obtain ⟨k,lt,rfl⟩ := toIndex al top
  have warm := ((enumCached one z lt).after (batchArg one fits lt H _)).before
  have old := (takeRun hp (Nat.le_trans data.1 cap) data.2.2 al top (enumBody entryJob)).1
  change Cached _ _ _ (groupIn H (index H v a d) d u _) at warm
  change Work _ _ _ (groupIn H (index H v a d) d u _) (groupOut H v a d u _) _ at old
  rw [ne] at warm old
  have new := (takeRun hp (Nat.le_trans len cap) r al top (enumBody entryJob)).1
  exact ⟨⟨_,List.mem_flatMap.mpr ⟨_,mem,itemsMem.mpr ⟨k,lt,rfl⟩⟩,congrArg V.left (old.unique new)⟩,
    fun q => (warm.result new rfl).reframe⟩

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

/-! A single collection of first-letter groups for every suffix.
Its size and the size of a covering pool are both linear in the cut
length when the height and the group span are fixed. -/

theorem collect {α β : Type} {xs : List α} {P : α → List β → Prop} {k : Nat}
    (more : ∀ x U W, P x U → U ⊆ W → P x W)
    (one : ∀ x ∈ xs, ∃ U, U.length ≤ k ∧ P x U) :
    ∃ U, U.length ≤ xs.length*k ∧ ∀ x ∈ xs, P x U := by
  induction xs with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨U,sz,h⟩ := one x (List.mem_cons_self ..)
    obtain ⟨W,len,t⟩ := ih (fun y hy => one y (List.mem_cons_of_mem _ hy))
    refine ⟨U++W,by rw [List.length_append,List.length_cons,Nat.succ_mul]; omega,?_⟩
    intro y mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact more _ _ _ h (List.subset_append_left ..)
    exact more _ _ _ (t _ mem) (List.subset_append_right ..)

def windowBands : Code :=
  let list := (arg.L.fork (arg.R.seq sweepCode)).seq fullBatch
  ((arg.R.seq windowCode).fork list).seq arg.R

def groupCount (H u D : Nat) := pathCount H D * width u
def bandPool (H u D : Nat) := groupCount H u D * takeSteps H u
def windowSteps (H u D : Nat) := sweepCost H D + fullSteps H u (pathCount H D)

def Offered (b : Budget) (H u : Nat) (fs : List Curve) (w : List Nat) : Nat → Nat → Prop
  | s, 0 => GroupOn b H u fs w s 0
  | s, d+1 => GroupOn b H u fs w s (d+1) ∧
    Offered b H u fs w s d ∧ Offered b H u fs w (s+width d) d

structure SideReady (b : Budget) (H u : Nat) (A : List Nat) (v : V) (l r : Nat)
    (U : Pool) (fs : List Curve) : Prop where
  hist : History b H A v l r U
  all : ∀ i, l ≤ i → i ≤ r → Offered b H u fs (part A i r) 0 H

structure BandList (H u D : Nat) (U : Pool) (fs : List Curve) : Prop where
  size : fs.length ≤ groupCount H u D
  valid : ∀ f ∈ fs, Up f ∧ f (width H) ≤ width H
  pool : ∃ W : Pool, W.length ≤ bandPool H u D ∧ ∀ f ∈ fs, Held (W++U) H 0 f

variable {b c : Budget} {p : Code} {H u i k s d l r D : Nat} {xs : List Entry} {w A : List Nat}
  {v : V} {fs : List Curve} {U : Pool}

theorem Offered.here (h : Offered b H u fs w s d) : GroupOn b H u fs w s d := by
  cases d with
  | zero => exact h
  | succ => exact h.1

theorem Offered.child (h : Offered b H u fs w s d)
    (al : aligned (step d u) i) (top : i+step d u ≤ width d) :
    Offered b H u fs w (s+i) (d-u) := by
  suffices ∀ t, aligned (step d t) i → i+step d t ≤ width d →
      Offered b H u fs w (s+i) (d-t) from this u al top
  clear al top
  intro t
  induction t generalizing d s i with
  | zero =>
    intro _ hi
    have z : i = 0 := by simp only [step,Nat.sub_zero] at hi; omega
    rwa [z,Nat.add_zero,Nat.sub_zero]
  | succ t ih =>
    intro a k
    cases d with
    | zero =>
      have z : i = 0 := by simpa [step] using k
      rwa [z,Nat.add_zero,Nat.zero_sub]
    | succ d =>
      rw [scale_diff] at a k
      rw [width_next] at k
      rw [Nat.succ_sub_succ]
      by_cases lt : i < width d
      · exact ih h.2.1 a (a.next (end_aligned ..) lt)
      rw [show s+i=s+width d+(i-width d) by omega]
      exact ih h.2.2 ((end_aligned ..).minus a) (by omega)

theorem offerGroups (hp : 2 ≤ b.cap) (cap : width H ≤ b.cap)
    (ok : ∀ x ∈ xs, x.ok H U)
    (hot : Cached b p fullBatch (.pair (batchData H u) (line (Entry.name H) xs)))
    (covers : Covers H xs w s d) (size : w.length ≤ width H) (r : Ready H U w s d) :
    Offered b H u (allBands u xs) w s d := by
  induction d generalizing s with
  | zero => exact visibleGroup hp cap ok hot covers size r
  | succ d ih => exact ⟨visibleGroup hp cap ok hot covers.1 size r,
      ih covers.2.1 r.2.1,ih covers.2.2 r.2.2⟩

theorem bandListSpec (hp : 2 ≤ b.cap) (cap : width H ≤ b.cap)
    (ok : ∀ x ∈ xs, x.ok H U) (sz : xs.length ≤ pathCount H D) (u : Nat) :
    BandList H u D U (allBands u xs) := by
  have e := fun f h => allValid (f := f) (u := u) hp cap ok h
  have size := Nat.le_trans (allSize u xs) (Nat.mul_le_mul_right _ sz)
  obtain ⟨L,le,data⟩ := collect (P := fun f K => Held (K++U) H 0 f)
    (fun _ _ _ t sub => t.mono (List.append_subset.mpr ⟨sub.trans (List.subset_append_left ..),List.subset_append_right ..⟩))
    (fun x m => (e x m).2.2)
  exact ⟨size,fun x m => ⟨(e _ m).1,(e _ m).2.1⟩,L,Nat.le_trans le (Nat.mul_le_mul_right _ size),data⟩

theorem windowRun (hp : width H+1 ≤ b.cap) (read : Reader H v A)
    (size : A.length ≤ width H) (hi : r ≤ A.length) (lr : l ≤ r) (le : r-l ≤ D)
    (hist : History b H A v l r U) (u : Nat) (p : Code) :
    let x := V.pair (batchData H u) (windowArgs H v l r)
    ∃ fs, BandList H u D U fs ∧ Work b p windowBands x (line (surface H) fs) (windowSteps H u D) ∧
      ∀ c : Budget, c.cap = b.cap → Cached c p windowBands x → SideReady c H u A v l r U fs := by
  have two : 2 ≤ b.cap := by have := width_pos H; omega
  have cap := Nat.le_of_succ_le hp
  obtain ⟨xs,t,paths⟩ := sweep hp read size hi lr hist p
  have n : xs.length ≤ pathCount H D := by
    rw [t.size]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ le)
  have run := fullBatchRun two cap t.valid u p
  let x := V.pair (batchData H u) (windowArgs H v l r)
  have a := Work.same b p x
  have first := a.L.fork (a.R.use paths)
  obtain ⟨_,h⟩ := hist _ (Nat.le_refl _) lr
  have z := Work.same b p (V.pair (index H (part A l r) 0 H) (line (surface H) (allBands u xs)))
  have load := ((a.R.use h.reframe).fork (first.seq run)).seq z.R
  refine ⟨_,bandListSpec two cap t.valid n u,load.weaken ?_,?_⟩
  · have e := Nat.mul_le_mul_right (3*(H+2)) (Nat.add_le_add_right le 1)
    have g := Nat.mul_le_mul_right (batchSteps H u + width u + 2) n
    unfold windowSteps sweepCost fullSteps gatherCost
    omega
  intro c eq hot
  have e := Work.same c p x
  have g := hot.before.fork
  have hot' := recover g.2 first eq
  refine ⟨primed_history (by omega) eq hist (g.1.after e.R),?_⟩
  intro i a d
  exact offerGroups (by omega) (by omega) t.valid hot' (t.full _ a d)
    (Nat.le_trans (part_sub ..).length_le size) (hist _ a d).1

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

/-! For the fringe of a guide, compute a single answer on a row cell
or find an activity endpoint in its strict interior. -/

inductive Outline : Nat → V → List Nat → Prop
  | tip {k i j W T} : Outline k (board i j (.num 0) (.pair W T)) [i,j]
  | fork {k i j L R u v} : Outline k L u → Outline k R v →
      Outline (k+1) (board i j (.pair L R) (.num 0)) (i::j::(u++v))

def cutsInside (t : Code) :=
  Code.test (arg.R.L.less t) (t.less arg.R.R) (lit 0)

def cellBody : Code :=
  let c := arg.L.R.L
  let r := c.R
  let next := Code.test (litUp r arg.R.L) r c.L
  let visit := (next.fork arg.R).seq .again
  let check := Code.test (cutsInside r.L.L) (lit 0)
    (.test (cutsInside r.L.R) (lit 0) visit)
  .test c.tag check arg.L.R.R

def cellCode := Code.fn cellBody

def cell (T : V) (a c : Nat) := V.pair T (.pair (.num a) (.num c))

inductive CellResult (b : Budget) (k : Nat) (T : V) (cuts : List Nat) (a c : Nat) : V → Prop
  | split (inside : ∃ i ∈ cuts, a < i ∧ i < c) : CellResult b k T cuts a c (.num 0)
  | entire {v w} (all : ∀ x, a ≤ x → x < c → ∀ p, Work b p edgeCode
      (.pair T (.num x)) (.pair v w) (k+1)) : CellResult b k T cuts a c (.pair v w)

variable {b : Budget} {k a c i j x t : Nat} {T V' z X : V} {xs : List Nat} {p q : Code}

theorem Outline.first (h : Outline k T xs) :
    ∃ i j u v, T = board i j u v ∧ i ∈ xs ∧ j ∈ xs := by
  cases h <;> exact ⟨_,_,_,_,rfl,List.mem_cons_self ..,List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩

theorem insideTest (read : Wire b p q (cell T a c) (.num t)) :
    Tests b p (cutsInside q) (cell T a c) (a < t ∧ t < c) 0 := by
  have e := Work.same b p (cell T a c)
  by_cases lt : a < t
  · obtain ⟨i,w,r⟩ := read.testLT e.R.R
    exact ⟨_,by omega,e.R.L.lt read lt r⟩
  exact ⟨0,by omega,e.R.L.ge read (by omega) Work.zero⟩

theorem litInterval {q' : Code} (read : Wire b p q X (board i j T V'))
    (value : Wire b p q' X (.num x)) :
    Tests b p (litUp q q') X (InBand i j x) 0 := by
  by_cases lt : x < i
  · exact ⟨0,by unfold InBand; omega,value.lt read.L.L lt Work.zero⟩
  obtain ⟨d,e,r⟩ := value.testLT read.L.R
  exact ⟨_,by unfold InBand; omega,value.ge read.L.L (by omega) r⟩

theorem cellRun (h : Outline k T xs) (a c : Nat) (p : Code) :
    ∃ v, CellResult b k T xs a c v ∧ Work b p cellCode (cell T a c) v (k+1) := by
  induction h with
  | @tip k i j W T =>
    let z := board i j (.num 0) (.pair W T)
    have e := Work.same b cellBody (cell z a c)
    refine ⟨_,.entire (v := W) (w := T) ?_,(Work.enter (e.L.R.L.atom e.L.R.R)).weaken (by omega)⟩
    intro x _ _ p
    have t := Work.same b edgeBody (.pair z (.num x))
    exact (Work.enter (t.L.R.L.atom t.L.R.R)).weaken (by omega)
  | @fork k i j L R u v hl hr il ir =>
    obtain ⟨l,r,g,h,rfl,memL,memR⟩ := hr.first
    let z := board i j (.pair L (board l r g h)) (.num 0)
    have e := Work.same b cellBody (cell z a c)
    have first := insideTest (T := z) (a := a) (c := c) e.L.R.L.R.L.L
    have last := insideTest (T := z) (a := a) (c := c) e.L.R.L.R.L.R
    have choose := litInterval (i := l) (j := r) e.L.R.L.R e.R.L
    by_cases low : a < l ∧ l < c
    · exact ⟨_,.split ⟨l,by simp [memL],low⟩,
        (Work.enter (e.L.R.L.node (first.onWire low Work.zero))).weaken (by omega)⟩
    by_cases high : a < r ∧ r < c
    · exact ⟨_,.split ⟨r,by simp [memR],high⟩,
        (Work.enter (e.L.R.L.node (first.offWire low (last.onWire high Work.zero)))).weaken (by omega)⟩
    have same : ∀ x, a ≤ x → x < c → (InBand l r a ↔ InBand l r x) := by
      intro _ _ _
      unfold InBand; omega
    by_cases on : InBand l r a
    · obtain ⟨t,w,y⟩ := ir
      have turn := choose.onWire (s := arg.L.R.L.L) on e.L.R.L.R
      have go := (turn.fork e.R).use y.again
      refine ⟨t,?_,Work.enter (e.L.R.L.node (first.offWire low (last.offWire high go)))⟩
      cases w with
      | split inner =>
        obtain ⟨t,mem,hit⟩ := inner
        exact .split ⟨t,by simp [mem],hit⟩
      | entire all =>
        apply CellResult.entire
        intro x ax xc p
        have t := Work.same b edgeBody (.pair z (.num x))
        have o := litInterval (i := l) (j := r) t.L.R.L.R t.R
        have dir := o.onWire (s := arg.L.R.L.L) ((same x ax xc).mp on) t.L.R.L.R
        exact Work.enter (t.L.R.L.node ((dir.fork t.R).use (all x ax xc p).again))
    · obtain ⟨t,w,y⟩ := il
      have turn := choose.offWire (q := arg.L.R.L.R) on e.L.R.L.L
      have go := (turn.fork e.R).use y.again
      refine ⟨t,?_,Work.enter (e.L.R.L.node (first.offWire low (last.offWire high go)))⟩
      cases w with
      | split inner =>
        obtain ⟨t,mem,hit⟩ := inner
        exact .split ⟨t,by simp [mem],hit⟩
      | entire all =>
        apply CellResult.entire
        intro x ax xc p
        have t := Work.same b edgeBody (.pair z (.num x))
        have o := litInterval (i := l) (j := r) t.L.R.L.R t.R
        have dir := o.offWire (q := arg.L.R.L.R) (mt (same x ax xc).mpr on) t.L.R.L.L
        exact Work.enter (t.L.R.L.node ((dir.fork t.R).use (all x ax xc p).again))

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

def cellJob : Code :=
  let D := arg.L.R.R
  let a := arg.L.R.L.plus (arg.R.times D)
  (arg.L.L.fork (a.fork (a.plus D))).seq cellCode

def rowLine (T : V) (s h u : Nat) :=
  V.pair (.pair T (.pair (.num s) (.num (step h u)))) (.num (arity h u))

def lineSteps (k u : Nat) := width u*(k+1+1)+1

variable {b : Budget} {H h u y x k s i D t : Nat} {T : V} {p : Code} {xs : List Nat}

theorem aligned.extend (h : aligned D x) (k : Nat) : aligned D (x+k*D) := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨_,Nat.add_mul i k D⟩

theorem aligned.narrow (ok : aligned (width h) x) (u : Nat) : aligned (step h u) x := by
  obtain ⟨i,e⟩ := ok
  exact ⟨i*arity h u,by rw [Nat.mul_assoc,arity,step_full,e]⟩

theorem containing (pos : 0 < D) (a : aligned D s) (l : s ≤ x) (r : x < s+D) :
    baseAt D x = s := by
  obtain ⟨al,lo,hi⟩ := at_bounds pos x
  rcases Nat.lt_trichotomy (baseAt D x) s with lt|eq|gt
  · have := al.next a lt; omega
  · exact eq
  have := a.next al gt; omega

theorem fitsBase (lt : x < width H) (le : h ≤ H) :
    baseAt (width h) x + width h ≤ width H := by
  obtain ⟨al,lo,_⟩ := at_bounds (width_pos h) x
  have last : aligned (width h) (width H) := by
    have a := end_aligned H (H-h)
    rwa [step,show H-(H-h)=h by omega] at a
  exact al.next last (by omega)

theorem jobArgs (cap : s+width h ≤ b.cap) (lt : i < arity h u) (p : Code) (T : V) :
    let w := rowLine T s h u
    let a := s+pos h u i
    let D := arg.L.R.R
    let z := arg.L.R.L.plus (arg.R.times D)
    Wire b p (arg.L.L.fork (z.fork (z.plus D))) (.pair w.left (.num i))
      (cell T a (a+step h u)) := by
  have e := Work.same b p (.pair (rowLine T s h u).left (.num i))
  have v : i*step h u + step h u ≤ width h := arityTop lt
  have y := e.L.R.L.plus (e.R.times e.L.R.R (by omega)) (by omega)
  exact e.L.L.fork (y.fork (y.plus e.L.R.R (by omega)))

theorem rowRun (one : 1 ≤ b.cap) (cap : s+width h ≤ b.cap) (t : Outline k T xs)
    (u : Nat) (p : Code) :
    Work b p (eachCode cellJob) (rowLine T s h u) (.num 0) (lineSteps k u) := by
  apply Work.weaken (t := arity h u*(k+1+1)+1)
  · apply each_work one
    intro i lt
    obtain ⟨v,_,run⟩ := cellRun (b := b) t (s+pos h u i) (s+pos h u i + step h u) (eachBody cellJob)
    exact ⟨_,(jobArgs cap lt _ T).use run⟩
  exact Nat.succ_le_succ (Nat.mul_le_mul_right _ (width_mono (Nat.min_le_right ..)))

def Known (b : Budget) (T : V) (s D : Nat) := Cached b arg cellCode (cell T s (s+D))

theorem rowHot (one : 1 ≤ b.cap) (cap : s+width h ≤ b.cap)
    (hot : Cached b p (eachCode cellJob) (rowLine T s h u))
    (al : aligned (width h) s) (lo : s ≤ x) (hi : x < s+width h) :
    Known b T (baseAt (step h u) x) (step h u) := by
  let j := (x-s)/step h u
  have t := at_bounds (step_pos h u) (x-s)
  have small : j*(step h u) < width h := by
    change baseAt (step h u) (x-s) < _
    have := t.2.1; omega
  have lt : j < arity h u := by
    by_cases high : arity h u ≤ j
    · have w := Nat.mul_le_mul_right (step h u) high
      rw [arity,step_full] at w; omega
    omega
  have eq : baseAt (step h u) x = s+pos h u j := by
    have l := t.2.1
    have r := t.2.2
    change _ = s+baseAt (step h u) (x-s)
    exact containing (step_pos ..) ((al.narrow u).extend j) (by omega) (by omega)
  rw [eq]
  exact ((cached_each one hot _ lt).after (jobArgs cap lt _ T)).frame _

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

/-! For each threshold, pay for all children of the cell containing
it at each binary height. A refinement always uses such a cell. -/

def seed (T : V) (H u : Nat) := V.pair T (.pair (.num (width H)) (.num (width u)))
def seedAt (T : V) (H u y : Nat) := V.pair (seed T H u) (.num y)

def makeLine : Code :=
  let w := arg.L.R.L
  let s := (arg.R.quot w).times w
  let D := (w.quot arg.L.R.R).larger (lit 1)
  (arg.L.L.fork (s.fork D)).fork (w.quot D)

def lowerSeed : Code :=
  let w := arg.L.R.L.quot (lit 2)
  (arg.L.L.fork (w.fork arg.L.R.R)).fork arg.R

def plantBody : Code :=
  let now := makeLine.seq (eachCode cellJob)
  let recs := Code.test ((lit 1).less arg.L.R.L) (lowerSeed.seq .again) (lit 0)
  (now.fork recs).seq (lit 0)

def plant := Code.fn plantBody
def ifLegal := Code.test (arg.R.less arg.L.R.L) plant (lit 0)
def seedCells : Code :=
  let root := (arg.L.L.fork ((lit 0).fork arg.L.R.L)).seq cellCode
  (root.fork (warm ifLegal)).seq (lit 0)

def plantSteps (H u k : Nat) := (H+1)*(lineSteps k u+1)
def seedSteps (H u k n : Nat) := k+1+(n*(plantSteps H u k+1)+1)

variable {b : Budget} {H h u y x k s i : Nat} {T : V} {p : Code} {xs : List Nat}

theorem lineArgs (one : 1 ≤ b.cap) (le : y ≤ b.cap) (T : V) (h u : Nat) :
    Wire b plantBody makeLine (seedAt T h u y) (rowLine T (baseAt (width h) y) h u) := by
  have e := Work.same b plantBody (seedAt T h u y)
  have w := e.L.R.L
  have s := (e.R.quot w).times w (Nat.le_trans (Nat.div_mul_le_self ..) le)
  have d := ((w.quot e.L.R.R).larger (Work.lit one)).out (congrArg V.num (stepDiv h u))
  have eq : width h / step h u = arity h u :=
    by rw [←step_full h u,Nat.mul_div_cancel _ (step_pos ..)]; rfl
  exact (e.L.L.fork (s.fork d)).fork ((w.quot d).out (congrArg V.num eq))

theorem plantRun (hp : 2 ≤ b.cap) (cap : width H ≤ b.cap) (t : Outline k T xs)
    (le : h ≤ H) (lt : y < width H) (u : Nat) (p : Code) :
    Work b p plant (seedAt T h u y) (.num 0) (plantSteps h u k) := by
  have one : 1 ≤ b.cap := by omega
  induction h with
  | zero =>
    have e := Work.same b plantBody (seedAt T 0 u y)
    have now := (lineArgs one (by omega : y ≤ b.cap) T 0 u).use
      (rowRun one (Nat.le_trans (fitsBase lt le) cap) t u _)
    rw [plantSteps,Nat.one_mul]
    exact Work.enter ((now.fork ((Work.lit one).ge e.L.R.L (Nat.le_refl _) Work.zero)).seq Work.zero)
  | succ h ih =>
    have e := Work.same b plantBody (seedAt T (h+1) u y)
    have now := (lineArgs one (by omega : y ≤ b.cap) T (h+1) u).use
      (rowRun one (Nat.le_trans (fitsBase lt le) cap) t u _)
    have pos : 1 < width (h+1) := by rw [width_next]; have := width_pos h; omega
    have w := (e.L.R.L.quot (Work.lit hp)).out (congrArg V.num (width_half h))
    have v := (e.L.L.fork (w.fork e.L.R.R)).fork e.R
    exact (Work.enter ((now.fork ((Work.lit one).lt e.L.R.L pos (v.use (ih (by omega)).again))).seq
      Work.zero)).weaken (by unfold plantSteps; rw [Nat.succ_mul (h+1)]; omega)

theorem plantHot (hp : 2 ≤ b.cap) (ly : y < width H) (cap : width H ≤ b.cap)
    (hot : Cached b p plant (seedAt T k u y)) (le : h ≤ k) :
    Cached b plantBody (eachCode cellJob) (rowLine T (baseAt (width h) y) h u) := by
  have one : 1 ≤ b.cap := by omega
  induction k generalizing p with
  | zero =>
    rw [show h=0 by omega]
    exact hot.body.before.fork.1.after (lineArgs one (by omega) T 0 u)
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le le with less|rfl
    · have e := Work.same b plantBody (seedAt T (k+1) u y)
      have pos : 1 < width (k+1) := by rw [width_next]; have := width_pos k; omega
      have w := (e.L.R.L.quot (Work.lit hp)).out (congrArg V.num (width_half k))
      have v := (e.L.L.fork (w.fork e.L.R.R)).fork e.R
      have next := hot.body.before.fork.2.lt (Work.lit one) e.L.R.L pos
      exact ih (next.after v).unroll (by omega)
    exact hot.body.before.fork.1.after (lineArgs one (by omega) T _ u)

def seedArgs (T : V) (H u : Nat) (xs : List Nat) := V.pair (seed T H u) (line V.num xs)

theorem seedRun (hp : 2 ≤ b.cap) (cap : width H ≤ b.cap) (t : Outline k T xs)
    (u : Nat) (p : Code) :
    Work b p seedCells (seedArgs T H u xs) (.num 0) (seedSteps H u k xs.length) := by
  obtain ⟨v,_,root⟩ := cellRun (b := b) t 0 (width H) p
  have a := Work.same b p (seedArgs T H u xs)
  have z := (a.L.L.fork (Work.zero.fork a.L.R.L)).use root
  refine (z.fork (u := xs.length*(plantSteps H u k+1)+1) (z := .num 0) ?_).seq Work.zero
  apply warmRun (e := V.num) (xs := xs)
  intro y _
  have e := Work.same b (warmBody ifLegal) (seedAt T H u y)
  by_cases lt : y < width H
  · exact ⟨_,e.R.lt e.L.R.L lt (plantRun hp cap t (Nat.le_refl _) lt u _)⟩
  exact ⟨_,(e.R.ge e.L.R.L (by omega) Work.zero).weaken (Nat.zero_le _)⟩

structure PrimedCells (b : Budget) (H u : Nat) (T : V) (xs : List Nat) : Prop where
  root : Known b T 0 (width H)
  finer : ∀ h, h ≤ H → ∀ y ∈ xs, y < width H → ∀ x,
    baseAt (width h) y ≤ x → x < baseAt (width h) y + width h →
    Known b T (baseAt (step h u) x) (step h u)

theorem seedHot (hp : 2 ≤ b.cap) (cap : width H ≤ b.cap)
    (hot : Cached b p seedCells (seedArgs T H u xs)) : PrimedCells b H u T xs := by
  have a := Work.same b p (seedArgs T H u xs)
  have z := hot.before.fork
  refine ⟨?_,?_⟩
  · rw [Known,Nat.zero_add]
    exact (z.1.after (a.L.L.fork (Work.zero.fork a.L.R.L))).frame _
  intro h le y mem lt x lo hi
  have e := Work.same b (warmBody ifLegal) (seedAt T H u y)
  have plant := (warmCached z.2 mem).lt e.R e.L.R.L lt
  exact rowHot (by omega) (Nat.le_trans (fitsBase lt le) cap) (plantHot hp lt cap plant le)
    (at_bounds (width_pos _) _).1 lo hi

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

def readCell : Code :=
  let n := arg.L.R.L
  let a := (arg.R.quot n).times n
  (arg.L.L.fork (a.fork (a.plus n))).seq cellCode

def smallerCell : Code :=
  let q := arg.L.R.R
  let w := (arg.L.R.L.quot q).larger (lit 1)
  (arg.L.L.fork (w.fork q)).fork arg.R

def rapidBody : Code :=
  readCell.keep (.test arg.L.tag arg.L ((arg.R.seq smallerCell).seq .again))

def rapid := Code.fn rapidBody
def fringeSteps (h u : Nat) := levelCount h u + if h = 0 then 0 else 1

variable {b : Budget} {H h u y x k s i : Nat} {T W : V} {p : Code} {xs : List Nat}

theorem shorter (pos : 0 < u) (more : 0 < h) : fringeSteps (h-u) u + 1 ≤ fringeSteps h u := by
  unfold fringeSteps
  rcases Nat.lt_or_ge u h with lt|hi
  · rw [←count_fewer pos lt]; split <;> split <;> omega
  · rw [show h-u=0 by omega]
    simp [levelCount,show h ≠ 0 by omega]

theorem smallerWire (one : 1 ≤ b.cap) (T : V) (u h x : Nat) :
    Wire b rapidBody smallerCell (seedAt T h u x) (seedAt T (h-u) u x) := by
  have e := Work.same b rapidBody (seedAt T h u x)
  have w := ((e.L.R.L.quot e.L.R.R).larger (Work.lit one)).out (congrArg V.num (stepDiv h u))
  exact (e.L.L.fork (w.fork e.L.R.R)).fork e.R

theorem rapidRun {h : Nat} (pos : 0 < u) (one : 1 ≤ b.cap) (cap : width H ≤ b.cap)
    (t : Outline k T xs) (data : PrimedCells b H u T xs)
    (lt : x < width H) (le : h ≤ H)
    (ready : Known b T (baseAt (width h) x) (width h)) (p : Code) :
    ∃ v, Work b arg edgeCode (.pair T (.num x)) v (k+1) ∧
      Work b p rapid (seedAt T h u x) v (fringeSteps h u) := by
  let a := baseAt (width h) x
  have hi := fitsBase lt le
  obtain ⟨al,low,high⟩ := at_bounds (width_pos h) x
  obtain ⟨v,result,run⟩ := cellRun (b := b) t a (a+width h) arg
  have e := Work.same b rapidBody (seedAt T h u x)
  have z := e.L.R.L
  have l := (e.R.quot z).times z (by change baseAt (width h) x ≤ _; omega)
  have call := (e.L.L.fork (l.fork (l.plus z (Nat.le_trans hi cap)))).use
    (ready.result run rfl).reframe
  cases result with
  | @entire v w all =>
    have start := Work.same b rapidBody (V.pair (.pair v w) (seedAt T h u x))
    refine ⟨_,all x low high arg,?_⟩
    exact (Work.enter (call.keep (start.L.node start.L))).weaken
      (by unfold fringeSteps levelCount; exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_add_right ..))
  | split inner =>
    obtain ⟨y,m,lo,up⟩ := inner
    have pos' : 0 < h := by
      by_cases zero : h = 0
      · rw [zero,width_zero] at up; omega
      omega
    have eq : baseAt (width h) y = a := containing (width_pos h) al (Nat.le_of_lt lo) up
    have more := data.finer h le y m (by unfold a at *; omega) x
    rw [eq] at more
    obtain ⟨v,cold,next⟩ := rapidRun pos one cap t data lt (h := h-u) (by omega) (more low high) p
    have start := Work.same b rapidBody (V.pair (.num 0) (seedAt T h u x))
    have tr := start.R.use (smallerWire one T u h x)
    exact ⟨v,cold,(Work.enter (call.keep (start.L.atom (tr.use next.again)))).weaken
      (by have := shorter pos pos'; omega)⟩
termination_by h
decreasing_by omega

def QuickFringe (b : Budget) (H u : Nat) (T : V) :=
  ∀ x, x < width H → ∀ v k, Work b arg edgeCode (.pair T (.num x)) v k → ∀ p,
    Work b p rapid (seedAt T H u x) v (fringeSteps H u)

theorem quickFringe (pos : 0 < u) (hp : 2 ≤ b.cap) (cap : width H ≤ b.cap)
    (t : Outline k T xs) (hot : Cached b p seedCells (seedArgs T H u xs)) :
    QuickFringe b H u T := by
  intro x hx v j old p
  have data := seedHot hp cap hot
  have root := data.root
  have eq := containing (width_pos H) (zero_aligned _) (Nat.zero_le x) (by omega)
  rw [←eq] at root
  obtain ⟨z,cold,run⟩ := rapidRun pos (by omega) cap t data hx (Nat.le_refl _) root p
  exact run.out (cold.unique old)

end RangeLIS.Fast
