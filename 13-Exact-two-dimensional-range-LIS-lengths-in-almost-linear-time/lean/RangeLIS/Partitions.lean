module

public import RangeLIS.Ranking

@[expose] public section

/-!
Comparison sorting for balanced partitions. Every input object must survive,
even when a feature takes the same value on many objects.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {α : Type}

def Ordered (K : Keys α) (xs : List α) :=
  xs.Pairwise (fun a c => K.key a ≤ K.key c)

structure Reorder (K : Keys α) (xs ys : List α) : Prop where
  subset : ys ⊆ xs
  size : ys.length ≤ xs.length
  covers : xs ⊆ ys
  sorted : Ordered K ys

variable {K : Keys α} {a c : α} {xs ys zs : List α}

theorem Reorder.self (ok : Ordered K xs) : Reorder K xs xs :=
  ⟨List.Subset.refl _,Nat.le_refl _,List.Subset.refl _,ok⟩

theorem Ordered.head (s : Ordered K (a::xs)) (x : α) (hx : x ∈ xs) : K.key a ≤ K.key x :=
  (List.pairwise_cons.mp s).1 x hx

theorem Ordered.tail (s : Ordered K (a::xs)) : Ordered K xs :=
  (List.pairwise_cons.mp s).2

theorem Ordered.first (s : Ordered K (a::xs)) (x : α) (hx : x ∈ a::xs) : K.key a ≤ K.key x := by
  rcases List.mem_cons.mp hx with rfl|h
  · exact List.le_refl _
  · exact s.head _ h

theorem Reorder.push (s : Reorder K xs ys) (lt : ∀ x ∈ xs, K.key a ≤ K.key x) :
    Reorder K (a::xs) (a::ys) :=
  ⟨List.cons_subset_cons _ s.subset,Nat.succ_le_succ s.size,List.cons_subset_cons _ s.covers,
    List.pairwise_cons.mpr ⟨fun x h => lt x (s.subset h),s.sorted⟩⟩

theorem Reorder.include (s : Reorder K xs zs) (xy : xs ⊆ ys) (size : xs.length ≤ ys.length)
    (cov : ys ⊆ xs) : Reorder K ys zs :=
  ⟨s.subset.trans xy,Nat.le_trans s.size size,cov.trans s.covers,s.sorted⟩

theorem Reorder.swap (s : Reorder K (xs++ys) zs) : Reorder K (ys++xs) zs := by
  have perm : (xs++ys).Perm (ys++xs) := List.perm_append_comm
  exact s.include perm.subset (Nat.le_of_eq perm.length_eq) perm.symm.subset

theorem Reorder.smaller (s : Reorder K (xs++c::ys) zs) (l : Ordered K (a::xs)) (r : Ordered K (c::ys))
    (lt : K.key a ≤ K.key c) : Reorder K (a::xs++c::ys) (a::zs) := by
  rw [List.cons_append]
  apply s.push
  intro x h
  rcases List.mem_append.mp h with u|u
  · exact l.head _ u
  · exact List.le_trans lt (r.first _ u)

def mixBody (cmp : Code) : Code :=
  let x := arg.R.L
  let y := arg.R.R
  let lt := (arg.L.fork (x.L.fork y.L)).seq cmp
  let step := fun u v => (arg.L.fork (u.fork v)).seq .again
  let left := x.L.fork (step x.R y)
  let right := y.L.fork (step x y.R)
  .test x.tag (.test y.tag (.test lt left right) x) y

def mixCode (cmp : Code) := Code.fn (mixBody cmp)

def mixInput {α : Type} (K : Keys α) (v : V) (xs ys : List α) :=
  V.pair v (.pair (line K.name xs) (line K.name ys))

variable {b : Budget} {v : V} {cmp : Code} {j d : Nat}

theorem mixRun {xs ys : List α} (ok : CanCompare b cmp v K j) (l : Ordered K xs) (r : Ordered K ys) (p : Code) :
    ∃ zs, Reorder K (xs++ys) zs ∧
      Work b p (mixCode cmp) (mixInput K v xs ys) (line K.name zs)
        (mergeSteps j (xs.length+ys.length)) := by
  have e := Work.same b (mixBody cmp) (mixInput K v xs ys)
  cases xs with
  | nil =>
    rw [List.nil_append]
    exact ⟨_,Reorder.self r,(Work.enter (e.R.L.atom e.R.R)).weaken (by unfold mergeSteps; omega)⟩
  | cons x xs =>
    cases ys with
    | nil =>
      rw [List.append_nil]
      exact ⟨_,Reorder.self l,(Work.enter (e.R.L.node (e.R.R.atom e.R.L))).weaken
        (by unfold mergeSteps; omega)⟩
    | cons y ys =>
      have u := e.R.L
      have w := e.R.R
      obtain ⟨i,lt,a⟩ := ok x y (mixBody cmp)
      have g := (e.L.fork (u.L.fork w.L)).use a
      simp only [List.length_cons,show xs.length+1+(ys.length+1)=xs.length+ys.length+1+1 by omega]
      rw [mergeMore,mergeMore]
      by_cases q : K.key x < K.key y
      · obtain ⟨zs,s,t⟩ := mixRun ok l.tail r p
        have z := u.L.fork ((e.L.fork (u.R.fork w)).use t.again)
        refine ⟨_,s.smaller l r (List.le_of_lt q),Work.weaken (Work.enter (u.node (w.node (g.yes (lt.mpr q) z)))) ?_⟩
        rw [List.length_cons,←Nat.add_assoc xs.length,mergeMore]; omega
      · have z : i = 0 := Classical.byContradiction fun nz => q (lt.mp nz)
        obtain ⟨zs,s,t⟩ := mixRun ok l r.tail p
        have step := w.L.fork ((e.L.fork (u.fork w.R)).use t.again)
        refine ⟨_,(s.swap.smaller r l (List.not_lt.mp q)).swap,Work.weaken (Work.enter
          (u.node (w.node (g.no z step)))) ?_⟩
        rw [List.length_cons,show xs.length+1+ys.length=xs.length+ys.length+1 by omega,mergeMore]
        omega
termination_by xs.length + ys.length
decreasing_by all_goals subst_vars; simp_all only [List.length_cons]; omega

def arrangeBody (cmp : Code) : Code :=
  let run := fun t => (arg.R.L.fork t).seq .again
  let recs := (run arg.L.L).fork (run arg.L.R)
  let result := (arg.R.L.fork recs).seq (mixCode cmp)
  .test arg.R.R.tag ((arg.R.seq splitCode).keep result) arg.R

def arrangeCode (cmp : Code) := Code.fn (arrangeBody cmp)

theorem arrangeRun {xs : List α} {d : Nat} (ok : CanCompare b cmp v K j) (lim : xs.length ≤ width d) (p : Code) :
    ∃ ys, Reorder K xs ys ∧
      Work b p (arrangeCode cmp) (.pair v (line K.name xs)) (line K.name ys) (sortSteps j xs.length d) := by
  have e := Work.same b (arrangeBody cmp) (.pair v (line K.name xs))
  have m : 1 ≤ sortSteps j xs.length d := by unfold sortSteps; omega
  match xs with
  | [] => exact ⟨[],Reorder.self .nil,(Work.enter (e.R.R.atom e.R)).weaken m⟩
  | [x] => exact ⟨[x],Reorder.self (by simp [Ordered]),(Work.enter (e.R.R.atom e.R)).weaken m⟩
  | x::y::xs =>
    cases d with
    | zero => simp at lim
    | succ d =>
      let all := x::y::xs
      obtain ⟨u,w,sz,s1,s2,cov,sp⟩ := alternating (b := b) K.name all (arrangeBody cmp)
      rw [width_next] at lim
      have size : all.length ≤ width d+width d := lim
      obtain ⟨U,lu,a⟩ := arrangeRun ok (show u.length ≤ width d by omega) p
      obtain ⟨W,lw,c⟩ := arrangeRun ok (show w.length ≤ width d by omega) p
      obtain ⟨Z,h,run⟩ := mixRun ok lu.sorted lw.sorted (arrangeBody cmp)
      have sub : U++W ⊆ all := by
        intro q hq
        apply (cov q).mpr
        exact (List.mem_append.mp hq).imp (fun h => lu.subset h) (fun h => lw.subset h)
      have su := lu.size
      have sw := lw.size
      have small : (U++W).length ≤ all.length := by rw [List.length_append]; omega
      have key : all ⊆ U++W := by
        intro z hz
        exact List.mem_append.mpr (((cov _).mp hz).imp (fun h => lu.covers h) (fun h => lw.covers h))
      have f := Work.same b (arrangeBody cmp)
        (V.pair (.pair (line K.name u) (line K.name w)) (.pair v (line K.name all)))
      have both := ((f.R.L.fork f.L.L).use a.again).fork ((f.R.L.fork f.L.R).use c.again)
      have step := (e.R.use sp).keep ((f.R.L.fork both).seq run)
      refine ⟨_,h.include sub small key,Work.weaken (Work.enter (e.R.R.node step)) ?_⟩
      exact sortAdd sz su sw (Nat.succ_pos _)
termination_by d

end RangeLIS.Blocks

/-!
Partial ranks by the first few levels of a balanced tree.
Each pivot takes a separate code, to handle ties without assuming injective keys.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {α : Type}

inductive Cuts (α : Type) where
  | leaf (xs : List α)
  | split (w : Nat) (pivot : α) (l r : Cuts α)

def Cuts.encode (e : α → V) : Cuts α → V
  | .leaf xs => .pair (.num 0) (line e xs)
  | .split w x l r => .pair (.pair (l.encode e) (r.encode e)) (.pair (.num w) (e x))

def reply (K : Keys α) (x : α) : Cuts α → Nat × List α
  | .leaf xs => (0,xs)
  | .split w c l r =>
    if K.key x < K.key c then reply K x l
    else if K.key c < K.key x then (w + (reply K x r).1,(reply K x r).2)
    else (w-1,[])

inductive Balanced : Nat → Nat → List α → Cuts α → Prop
  | leaf {xs : List α} {d h} (ne : 0 < xs.length) (lim : xs.length ≤ width (h-d)) :
    Balanced d h xs (.leaf xs)
  | split {d h xs c ys L R} :
    Balanced d h xs L → Balanced d h (c::ys) R →
      Balanced (d+1) (h+1) (xs++c::ys) (.split (width (d+1)) c L R)

inductive Below (zs : List α) : Cuts α → Prop
  | hit : Below zs (.leaf zs)
  | left {w x l r} : Below zs l → Below zs (.split w x l r)
  | right {w x l r} : Below zs r → Below zs (.split w x l r)

variable {K : Keys α} {x y : α} {xs ys zs : List α} {d h : Nat} {T : Cuts α}

theorem Balanced.positive (ht : Balanced d h xs T) : 0 < xs.length := by
  cases ht with
  | leaf p _ => exact p
  | split => simp; omega

theorem Balanced.size (ht : Balanced d h xs T) (z : Below zs T) :
    0 < zs.length ∧ zs.length ≤ width (h-d) := by
  induction ht with
  | leaf p u => cases z; exact ⟨p,u⟩
  | split _ _ l r =>
    rw [Nat.succ_sub_succ_eq_sub]
    cases z with
    | left a => exact l a
    | right a => exact r a

theorem Balanced.bound (ht : Balanced d h xs T) (K : Keys α) (x : α) :
    (reply K x T).1 + 1 < width (d+1) := by
  induction ht with
  | @leaf _ d h =>
    have p := width_pos d
    rw [width_next,reply]; dsimp; omega
  | @split d _ _ _ _ _ _ _ _ l r =>
    have p := width_pos (d+1)
    rw [width_next (d+1),reply]
    split
    · omega
    split <;> dsimp <;> omega

theorem Balanced.inside (ht : Balanced d h xs T) (s : Ordered K xs) (mem : x ∈ xs)
    (ne : (reply K x T).2 ≠ []) : x ∈ (reply K x T).2 := by
  induction ht with
  | leaf => exact mem
  | @split d h xs c ys L R l r il ir =>
    obtain ⟨a,b,all⟩ := List.pairwise_append.mp s
    rw [reply] at ne ⊢
    split
    next u =>
      rw [ite_eq_left u] at ne
      apply il a _ ne
      exact (List.mem_append.mp mem).resolve_right fun m =>
        List.not_lt.mpr (Ordered.first b _ m) u
    next u =>
      rw [ite_eq_right u] at ne
      split
      next v =>
        rw [ite_eq_left v] at ne
        apply ir b _ ne
        exact (List.mem_append.mp mem).resolve_left fun m =>
          List.not_lt.mpr (all x m c (List.mem_cons_self ..)) v
      next v => rw [ite_eq_right v] at ne; exact False.elim (ne rfl)

theorem Balanced.monotone (ht : Balanced d h xs T) (lt : K.key x < K.key y) :
    (reply K x T).1 ≤ (reply K y T).1 := by
  induction ht with
  | leaf => exact Nat.le_refl _
  | @split d h a c z L R l r il ir =>
    have xl := l.bound K x
    have wp := width_pos (d+1)
    rw [reply,reply]
    by_cases yc : K.key y < K.key c
    · have xc := List.not_le.mp fun m => List.not_le.mpr lt (List.le_trans (List.le_of_lt yc) m)
      rw [ite_eq_left xc,ite_eq_left yc]
      exact il
    rw [ite_eq_right yc]
    by_cases cx : K.key c < K.key x
    · have cy := List.not_le.mp fun m => List.not_le.mpr lt (List.le_trans m (List.le_of_lt cx))
      rw [ite_eq_right (List.not_lt.mpr (List.le_of_lt cx)),ite_eq_left cx,ite_eq_left cy]
      exact Nat.add_le_add_left ir _
    split
    · split <;> dsimp <;> omega
    split <;> dsimp <;> omega

theorem Balanced.collision (ht : Balanced d h xs T) (neq : K.key x ≠ K.key y)
    (tie : (reply K x T).1 = (reply K y T).1) :
    (reply K x T).2 = (reply K y T).2 ∧ Below (reply K x T).2 T := by
  induction ht with
  | leaf => exact ⟨rfl,.hit⟩
  | @split d h a c z L R l r il ir =>
    have xl := l.bound K x
    have yl := l.bound K y
    have wp := width_pos (d+1)
    rw [reply,reply] at tie ⊢
    by_cases xc : K.key x < K.key c
    · rw [ite_eq_left xc] at tie ⊢
      by_cases yc : K.key y < K.key c
      · rw [ite_eq_left yc] at tie ⊢
        exact ⟨(il tie).1,.left (il tie).2⟩
      rw [ite_eq_right yc] at tie
      split at tie <;> dsimp at tie <;> omega
    rw [ite_eq_right xc] at tie ⊢
    by_cases yc : K.key y < K.key c
    · rw [ite_eq_left yc] at tie
      split at tie <;> dsimp at tie <;> omega
    rw [ite_eq_right yc] at tie ⊢
    by_cases cx : K.key c < K.key x
    · rw [ite_eq_left cx] at tie ⊢
      by_cases cy : K.key c < K.key y
      · rw [ite_eq_left cy] at tie ⊢
        have v := ir (Nat.add_left_cancel tie)
        exact ⟨v.1,.right v.2⟩
      rw [ite_eq_right cy] at tie
      dsimp at tie; omega
    rw [ite_eq_right cx] at tie
    by_cases cy : K.key c < K.key y
    · rw [ite_eq_left cy] at tie
      dsimp at tie; omega
    exact False.elim (neq (List.le_antisymm
      (List.le_trans (List.not_lt.mp cx) (List.not_lt.mp yc))
      (List.le_trans (List.not_lt.mp cy) (List.not_lt.mp xc))))

theorem Balanced.result (ht : Balanced d h xs T) (s : Ordered K xs)
    (a : x ∈ xs) (z : y ∈ xs) (neq : K.key x ≠ K.key y)
    (tie : (reply K x T).1 = (reply K y T).1) :
    Below (reply K x T).2 T ∧ x ∈ (reply K x T).2 ∧ y ∈ (reply K x T).2 := by
  obtain ⟨eq,v⟩ := ht.collision neq tie
  have ne := (ht.size v).1
  have p : (reply K x T).2 ≠ [] := by intro e; rw [e] at ne; contradiction
  exact ⟨v,ht.inside s a p,eq.symm ▸ ht.inside s z (eq ▸ p)⟩

variable {b : Budget} {v : V} {cmp p : Code} {j : Nat}

def cutArg (K : Keys α) (d : Nat) (xs : List α) :=
  V.pair (.num (width d)) (line K.name xs)

def cutBody : Code :=
  let finish := (lit 0).fork arg.R
  let half := (arg.R.fork arg.R).seq halveCode
  let w := arg.R.L.quot (lit 2)
  let call := fun xs => (w.fork xs).seq .again
  let join := ((call arg.L.L).fork (call arg.L.R)).fork (arg.R.L.fork arg.L.R.L)
  .test (arg.L.minus (lit 1)) (.test arg.R.R.tag (half.keep join) finish) finish

def cutCode := Code.fn cutBody

theorem cutWork {h : Nat} {xs : List α} (K : Keys α) (d : Nat) (two : 2 ≤ b.cap) (n : 0 < xs.length)
    (lim : xs.length ≤ width h) (p : Code) :
    ∃ T, Balanced d h xs T ∧
      Work b p cutCode (cutArg K d xs) (T.encode K.name) (orderSteps 0 xs.length h) := by
  have z := Work.same b cutBody (cutArg K d xs)
  have stop := Work.zero.fork z.R
  have test := z.L.minus (Work.lit (show 1 ≤ b.cap by omega))
  have lo : 1 ≤ orderSteps 0 xs.length h := by
    unfold orderSteps; exact Nat.mul_pos n (Nat.mul_pos (by omega) (Nat.succ_pos _))
  cases d with
  | zero =>
    exact ⟨_,.leaf n lim,Work.weaken (Work.enter (test.iszero stop)) lo⟩
  | succ d =>
    have nz : width (d+1) - 1 ≠ 0 := by rw [width_next]; have := width_pos d; omega
    match xs with
    | [] => contradiction
    | [x] =>
      exact ⟨.leaf [x],.leaf n (width_pos _),Work.weaken
        (Work.enter (test.nz nz (z.R.R.atom stop))) lo⟩
    | x::y::ys =>
      cases h with
      | zero => simp at lim
      | succ h =>
        let all := x::y::ys
        have size : all.length ≤ width h+width h := by rw [←width_next]; exact lim
        obtain ⟨a,c,l,r,eq,le,le',s⟩ := halve (b := b) K.name
          (show 2 ≤ all.length by simp [all]) cutBody
        have len : (a::l).length + (c::r).length = all.length := by rw [eq,List.length_append]
        have lsz : (a::l).length ≤ width h := by simp only [List.length_cons] at *; omega
        have rsz : (c::r).length ≤ width h := by simp only [List.length_cons] at *; omega
        obtain ⟨L,t,u⟩ := cutWork K d two (by simp) lsz p
        obtain ⟨R,q,w⟩ := cutWork K d two (by simp) rsz p
        let J := V.pair (.pair (line K.name (a::l)) (line K.name (c::r))) (cutArg K (d+1) all)
        have e := Work.same b cutBody J
        have half := (e.R.L.quot (Work.lit two)).out (congrArg V.num (width_half d))
        have left := (half.fork e.L.L).use u.again
        have right := (half.fork e.L.R).use w.again
        have join := (left.fork right).fork (e.R.L.fork e.L.R.L)
        have run := ((z.R.fork z.R).use s).keep join
        refine ⟨.split (width (d+1)) c L R,?_,Work.weaken
          (Work.enter (test.nz nz (z.R.R.node run))) ?_⟩
        · change Balanced _ _ all _; rw [eq]; exact .split t q
        · simpa only [Nat.add_zero] using orderCost (h := h) (d := 0) len n
termination_by h

def replyV (K : Keys α) (x : α) (T : Cuts α) : V :=
  .pair (.num (reply K x T).1) (line K.name (reply K x T).2)

def askCutBody (cmp : Code) :=
  let tree := arg.R
  let x := arg.L.R
  let c := tree.R.R
  let compare := fun a b => (arg.L.L.fork (a.fork b)).seq cmp
  let next := fun t => (arg.L.fork t).seq .again
  let add := ((arg.R.R.R.L.plus arg.L.L).fork arg.L.R)
  let center := (tree.R.L.minus (lit 1)).fork (lit 0)
  let big := Code.test (compare c x) ((next tree.L.R).keep add) center
  Code.test tree.L.tag (.test (compare x c) (next tree.L.L) big) tree

def askCut (cmp : Code) := Code.fn (askCutBody cmp)

def seekCutCost (j d : Nat) := (2*j+1)*(d+1)

theorem Balanced.ask (ht : Balanced d h xs T) (ok : CanCompare b cmp v K j)
    (cap : width (d+1) ≤ b.cap) (x : α) (p : Code) :
    Work b p (askCut cmp) (.pair (.pair v (K.name x)) (T.encode K.name)) (replyV K x T)
      (seekCutCost j d) := by
  induction ht with
  | @leaf xs d h =>
    have e := Work.same b (askCutBody cmp) (V.pair (.pair v (K.name x)) ((Cuts.leaf xs).encode K.name))
    exact Work.weaken (Work.enter (e.R.L.atom e.R)) (by
      unfold seekCutCost; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  | @split d h a c z L R l r left right =>
    have wp := width_pos (d+1)
    rw [width_next (d+1)] at cap
    have lc : width (d+1) ≤ b.cap := by omega
    let argV := V.pair (.pair v (K.name x)) ((Cuts.split (width (d+1)) c L R).encode K.name)
    have e := Work.same b (askCutBody cmp) argV
    obtain ⟨i,t,k⟩ := ok x c (askCutBody cmp)
    have lt := (e.L.L.fork (e.L.R.fork e.R.R.R)).use k
    have st : seekCutCost j (d+1) = seekCutCost j d + (2*j+1) := by
      unfold seekCutCost; rw [Nat.mul_succ _ (d+1)]
    rw [st]
    unfold replyV
    rw [reply]
    by_cases u : K.key x < K.key c
    · rw [ite_eq_left u]
      have result := (e.L.fork e.R.L.L).use (left lc).again
      exact Work.weaken (Work.enter (e.R.L.node (lt.yes (t.mpr u) result))) (by omega)
    rw [ite_eq_right u]
    have eq : i = 0 := Classical.byContradiction fun a => u (t.mp a)
    obtain ⟨i',t',k'⟩ := ok c x (askCutBody cmp)
    have gt := (e.L.L.fork (e.R.R.R.fork e.L.R)).use k'
    by_cases g : K.key c < K.key x
    · rw [ite_eq_left g]
      have result := (e.L.fork e.R.L.R).use (right lc).again
      have w := Work.same b (askCutBody cmp) (V.pair (replyV K x R) argV)
      have add := (w.R.R.R.L.plus w.L.L (show width (d+1) + (reply K x R).1 ≤ b.cap by
        have := r.bound K x; omega)).fork w.L.R
      exact Work.weaken (Work.enter (e.R.L.node (lt.no eq (gt.yes (t'.mpr g) (result.keep add)))))
        (by omega)
    rw [ite_eq_right g]
    have eq' : i' = 0 := Classical.byContradiction fun a => g (t'.mp a)
    have mid := (e.R.R.L.minus (Work.lit (show 1 ≤ b.cap by omega))).fork Work.zero
    exact Work.weaken (Work.enter (e.R.L.node (lt.no eq (gt.no eq' mid)))) (by omega)

end RangeLIS.Blocks

/-!
For each coordinate, build one partial rank tree on the same multiset.
The trees are inspected only during preparation.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {α : Type}

/-- The rank comparison routine is shared by all coordinates. -/
structure Features (α : Type) where
  key : Nat → α → List Nat
  name : α → V
  ctx : V
  levels : Nat
  scale : Nat
  depth : Nat

namespace Features

def atKey (F : Features α) (j : Nat) : Keys α := ⟨F.key j,F.name⟩

def count (F : Features α) := width F.levels

def data (F : Features α) : V :=
  .pair (.pair F.ctx (.num F.count)) (.pair (.num (width F.scale)) (.num F.depth))

def slice (F : Features α) (k : Nat) (xs : List α) : V :=
  .pair (.pair F.data (.num k)) (line F.name xs)

def request (F : Features α) (xs : List α) : V := .pair F.data (line F.name xs)

def log (F : Features α) (T : Nat → Cuts α) : Nat → V
  | 0 => .num 0
  | k+1 => .pair ((T k).encode F.name) (F.log T k)

def table (F : Features α) (T : Nat → Cuts α) : V := .pair F.data (F.log T F.count)

def rank (F : Features α) (T : Nat → Cuts α) (x : α) (i : Nat) :=
  reply (F.atKey i) x (T i)

end Features

variable {F : Features α} {xs ys : List α} {T U : Nat → Cuts α} {b : Budget} {cmp : Code}
  {j k i h : Nat}

structure Feasible (b : Budget) (cmp : Code) (F : Features α) (j : Nat) : Prop where
  space : F.count ≤ b.cap
  rank : width (F.scale+1) ≤ b.cap
  pos : 0 < F.scale
  depth : 0 < F.depth
  compare : ∀ i, i < F.count → CanCompare b cmp (.pair F.ctx (.num i)) (F.atKey i) j

theorem Feasible.two (f : Feasible b cmp F j) : 2 ≤ b.cap :=
  Nat.le_trans (show width 1 ≤ width (F.scale+1) by apply width_mono; omega) f.rank

theorem Feasible.one (f : Feasible b cmp F j) : 1 ≤ b.cap := Nat.le_trans (by decide) f.two

theorem Features.log_congr (eq : ∀ i, i < k → T i = U i) : F.log T k = F.log U k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [log,log,eq _ (Nat.lt_succ_self k),ih (fun i l => eq i (by omega))]

def Bank (F : Features α) (h : Nat) (xs : List α) (T : Nat → Cuts α) (k : Nat) :=
  ∀ i, i < k → ∃ ys, Reorder (F.atKey i) xs ys ∧ Balanced F.scale h ys (T i)

theorem Bank.bound (ok : Bank F h xs T k) (x : α) (hi : i < k) :
    (F.rank T x i).1 + 1 < width (F.scale+1) := by
  obtain ⟨ys,a,e⟩ := ok i hi
  exact e.bound _ x

theorem Bank.mono (ok : Bank F h xs T k) {x y : α} (hi : i < k) (lt : F.key i x < F.key i y) :
    (F.rank T x i).1 ≤ (F.rank T y i).1 := by
  obtain ⟨ys,a,e⟩ := ok i hi
  exact e.monotone (K := F.atKey i) lt

theorem Bank.resume (ok : Bank F h xs T k) {x y : α}
    (hx : x ∈ xs) (hy : y ∈ xs) (hi : i < k) (ne : F.key i x ≠ F.key i y)
    (eq : (F.rank T x i).1 = (F.rank T y i).1) :
    Below (F.rank T x i).2 (T i) ∧ x ∈ (F.rank T x i).2 ∧ y ∈ (F.rank T x i).2 := by
  obtain ⟨ys,a,e⟩ := ok i hi
  exact e.result a.sorted (a.covers hx) (a.covers hy) ne eq

def bankBody (cmp : Code) : Code :=
  let pos := arg.L.R.minus (lit 1)
  let make := ((arg.L.L.L.L.fork pos).fork arg.R).seq (arrangeCode cmp)
  let tree := make.keep ((arg.R.L.L.R.L.fork arg.L).seq cutCode)
  let rest := ((arg.L.L.fork pos).fork arg.R).seq .again
  .test arg.L.R (tree.fork rest) (lit 0)

def buildBank (cmp : Code) :=
  arg.L.fork (((arg.L.fork arg.L.L.R).fork arg.R).seq (.fn (bankBody cmp)))

def bankUnits (h j : Nat) := (2*j+8)*(h+1)+8*(h+1)+2

def bankBill (h j n k : Nat) := n*bankUnits h j*k+1

theorem bankCost {n m : Nat} (mn : m ≤ n) (pos : 0 < n) :
    sortSteps j n h + orderSteps 0 m h + bankBill h j n k + 1 ≤ bankBill h j n (k+1) := by
  have le := Nat.mul_le_mul_right (8*(h+1)) mn
  unfold sortSteps orderSteps bankBill
  rw [Nat.mul_succ _ k]
  unfold bankUnits
  rw [Nat.mul_add n ((2*j+8)*(h+1)+8*(h+1)) 2,Nat.mul_add n ((2*j+8)*(h+1)) (8*(h+1)),←Nat.mul_assoc n (2*j+8),Nat.zero_add 8]
  omega

theorem bankRun (f : Feasible b cmp F j) (sz : xs.length ≤ width h) (pos : 0 < xs.length)
    (lim : k ≤ F.count) (p : Code) :
    ∃ T, Bank F h xs T k ∧ Work b p (.fn (bankBody cmp)) (F.slice k xs) (F.log T k)
      (bankBill h j xs.length k) := by
  induction k with
  | zero =>
    have e := Work.same b (bankBody cmp) (F.slice 0 xs)
    exact ⟨fun _ => .leaf [],fun _ h => by contradiction,Work.weaken
      (Work.enter (e.L.R.iszero Work.zero)) (by unfold bankBill; omega)⟩
  | succ k ih =>
    obtain ⟨T,o,w⟩ := ih (by omega)
    obtain ⟨ys,q,sort⟩ := arrangeRun (f.compare k lim) sz (bankBody cmp)
    have m : 0 < ys.length := by
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs (List.ne_nil_of_length_pos pos)
      exact List.length_pos_of_mem (q.covers hx)
    obtain ⟨A,ha,t⟩ := cutWork (F.atKey k) F.scale f.two m (Nat.le_trans q.size sz) (bankBody cmp)
    let U := fun i => if i = k then A else T i
    have eq : ∀ i, i < k → T i = U i := by
      intro i lt; exact (ite_eq_right (Nat.ne_of_lt lt)).symm
    refine ⟨U,?_,?_⟩
    · intro i hi
      by_cases z : i = k
      · subst i; exact ⟨ys,q,by simpa [U] using ha⟩
      · rw [←eq i (by omega)]; exact o i (by omega)
    rw [Features.log,show U k = A by simp [U],←Features.log_congr eq]
    have e := Work.same b (bankBody cmp) (F.slice (k+1) xs)
    have a := Work.same b (bankBody cmp) (V.pair (line F.name ys) (F.slice (k+1) xs))
    have d := e.L.R.minus (Work.lit f.one)
    have step := ((e.L.L.L.L.fork d).fork e.R).use sort
    have tree := step.keep ((a.R.L.L.R.L.fork a.L).use t)
    have rest := ((e.L.L.fork d).fork e.R).use w.again
    exact Work.weaken (Work.enter (e.L.R.nz (Nat.succ_ne_zero _) (tree.fork rest))) (bankCost q.size pos)

theorem buildBankRun (f : Feasible b cmp F j) (sz : xs.length ≤ width h) (pos : 0 < xs.length)
    (p : Code) :
    ∃ T, Bank F h xs T F.count ∧ Work b p (buildBank cmp) (F.request xs) (F.table T)
      (bankBill h j xs.length F.count) := by
  obtain ⟨T,o,w⟩ := bankRun f sz pos (Nat.le_refl _) p
  have e := Work.same b p (F.request xs)
  exact ⟨T,o,by simpa only [Nat.zero_add,buildBank,Features.table,Features.request,V.left] using (e.L.fork (((e.L.fork e.L.L.R).fork e.R).use w))⟩

def itemBody :=
  let next := arg.L.R.minus (lit 1)
  let tail := ((arg.L.L.fork next).fork arg.R.R).seq .again
  Code.test (arg.L.L.less next) tail arg.R.L

def lookupArgs (F : Features α) (T : Nat → Cuts α) (i k : Nat) :=
  V.pair (.pair (.num i) (.num k)) (F.log T k)

theorem itemRun (one : 1 ≤ b.cap) (hi : i < k) (f : Code) :
    Work b f (.fn itemBody) (lookupArgs F T i k) ((T i).encode F.name) k := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    have e := Work.same b itemBody (lookupArgs F T i (k+1))
    have m := e.L.R.minus (Work.lit one)
    by_cases u : i < k
    · have tail := ((e.L.L.fork m).fork e.R.R).use (ih u).again
      exact Work.enter (e.L.L.lt m u tail)
    · have eq : i = k := by omega
      subst i
      exact Work.weaken (Work.enter (e.L.L.ge m (Nat.le_refl k) e.R.L)) (by omega)

def rankArg (F : Features α) (T : Nat → Cuts α) (x : α) (i : Nat) :=
  V.pair (.pair (F.table T) (F.name x)) (.num i)

def readBody (cmp : Code) :=
  let entry := ((arg.R.fork arg.L.L.L.L.R).fork arg.L.L.R).seq (.fn itemBody)
  let value := (arg.L.L.L.L.L.fork arg.R).fork arg.L.R
  (value.fork entry).seq (askCut cmp)

def readCost (F : Features α) (j : Nat) := F.count + seekCutCost j F.scale + 1

theorem readRun (f : Feasible b cmp F j) (ok : Bank F h xs T F.count)
    (x : α) (hi : i < F.count) (p : Code) :
    Work b p (.fn (readBody cmp)) (rankArg F T x i)
      (replyV (F.atKey i) x (T i)) (readCost F j) := by
  obtain ⟨ys,q,t⟩ := ok i hi
  have e := Work.same b (readBody cmp) (rankArg F T x i)
  have item := itemRun (F := F) (T := T) f.one hi (readBody cmp)
  have pick := ((e.R.fork e.L.L.L.L.R).fork e.L.L.R).use item
  have val := (e.L.L.L.L.L.fork e.R).fork e.L.R
  have run := (val.fork pick).seq (t.ask (f.compare i hi) f.rank x (readBody cmp))
  exact Work.weaken (Work.enter run) (by unfold readCost; omega)

end RangeLIS.Blocks
