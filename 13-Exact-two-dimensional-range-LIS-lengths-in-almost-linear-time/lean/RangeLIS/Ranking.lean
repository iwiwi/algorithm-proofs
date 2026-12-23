module

public import RangeLIS.Algorithms

@[expose] public section

/-!
Building tables of lexicographic ranks with deterministic sorting and duplicate removal.
-/

/-! Merge sort with coalescing equal keys. The list keys exist only
in the invariant. The program receives handles and uses a comparison
subroutine on two handles and a common context. -/

namespace RangeLIS.Fast
open Code

variable {α : Type}

def line (e : α → V) : List α → V
  | [] => .num 0
  | x :: xs => .pair (e x) (line e xs)

def splitBody : Code :=
  let next := arg.R.seq .again
  .test arg.tag (next.keep ((arg.R.L.fork arg.L.R).fork arg.L.L)) (arg.fork arg)

def splitCode := Code.fn splitBody

variable {b : Budget} {p q f r t : Code} {v z : V} {e : α → V} {i j d : Nat}

theorem alternating (e : α → V) (xs : List α) (p : Code) :
    ∃ a c : List α, a.length + c.length = xs.length ∧ c.length ≤ a.length ∧
      a.length ≤ c.length+1 ∧ (∀ x, x ∈ xs ↔ x ∈ a ∨ x ∈ c) ∧
      Work b p splitCode (line e xs) (.pair (line e a) (line e c)) (xs.length+1) := by
  induction xs with
  | nil =>
    have z := Work.same b splitBody (.num 0)
    exact ⟨[],[],rfl,Nat.le_refl _,Nat.le_succ _,by simp,Work.enter (z.atom (z.fork z))⟩
  | cons x xs ih =>
    obtain ⟨a,c,sz,l,r,h,run⟩ := ih
    have z := Work.same b splitBody (V.pair (e x) (line e xs))
    have w := Work.same b splitBody (V.pair (.pair (line e a) (line e c)) (.pair (e x) (line e xs)))
    refine ⟨x::c,a,by rw [List.length_cons,List.length_cons]; omega,r,by rw [List.length_cons]; omega,?_,
      Work.enter (z.node ((z.R.use run.again).keep ((w.R.L.fork w.L.R).fork w.L.L)))⟩
    intro y
    simp only [List.mem_cons,h]
    grind

structure Keys (α : Type) where
  key : α → List Nat
  name : α → V

def CanCompare (b : Budget) (cmp : Code) (v : V) (K : Keys α) (j : Nat) :=
  ∀ a c p, ∃ i, (i ≠ 0 ↔ K.key a < K.key c) ∧
    Work b p cmp (.pair v (.pair (K.name a) (K.name c))) (.num i) j

def Strict (K : Keys α) (xs : List α) :=
  xs.Pairwise (fun a c => K.key a < K.key c)

structure Sorted (K : Keys α) (xs ys : List α) : Prop where
  subset : ys ⊆ xs
  size : ys.length ≤ xs.length
  covers : ∀ x ∈ xs, ∃ y ∈ ys, K.key x = K.key y
  sorted : Strict K ys

variable {K : Keys α} {a c : α} {xs ys zs : List α} {cmp : Code}

theorem Sorted.self (ok : Strict K xs) : Sorted K xs xs :=
  ⟨List.Subset.refl _,Nat.le_refl _,fun x h => ⟨x,h,rfl⟩,ok⟩

theorem Strict.head (s : Strict K (a::xs)) (x : α) (hx : x ∈ xs) : K.key a < K.key x :=
  (List.pairwise_cons.mp s).1 x hx

theorem Strict.tail (s : Strict K (a::xs)) : Strict K xs :=
  (List.pairwise_cons.mp s).2

theorem Strict.first (s : Strict K (a::xs)) (x : α) (hx : x ∈ a::xs) : K.key a ≤ K.key x := by
  rcases List.mem_cons.mp hx with rfl|h
  · exact List.le_refl _
  · exact List.le_of_lt (s.head _ h)

theorem Sorted.push (s : Sorted K xs ys) (lt : ∀ x ∈ xs, K.key a < K.key x) :
    Sorted K (a::xs) (a::ys) := by
  refine ⟨List.cons_subset_cons _ s.subset,Nat.succ_le_succ s.size,?_,
    List.pairwise_cons.mpr ⟨fun x h => lt x (s.subset h),s.sorted⟩⟩
  intro x h
  rcases List.mem_cons.mp h with rfl|h
  · exact ⟨_,List.mem_cons_self ..,rfl⟩
  obtain ⟨y,u,v⟩ := s.covers _ h
  exact ⟨y,List.mem_cons_of_mem _ u,v⟩

theorem Sorted.include (s : Sorted K xs zs) (xy : xs ⊆ ys) (size : xs.length ≤ ys.length)
    (cov : ∀ y ∈ ys, ∃ x ∈ xs, K.key y = K.key x) : Sorted K ys zs := by
  refine ⟨s.subset.trans xy,Nat.le_trans s.size size,?_,s.sorted⟩
  intro y hy
  obtain ⟨x,hx,e⟩ := cov _ hy
  obtain ⟨z,hz,d⟩ := s.covers _ hx
  exact ⟨_,hz,e.trans d⟩

theorem Sorted.swap (s : Sorted K (xs++ys) zs) : Sorted K (ys++xs) zs := by
  have perm : (xs++ys).Perm (ys++xs) := List.perm_append_comm
  exact s.include perm.subset (Nat.le_of_eq perm.length_eq) (fun y hy => ⟨y,perm.mem_iff.mpr hy,rfl⟩)

theorem Sorted.smaller (s : Sorted K (xs++c::ys) zs) (l : Strict K (a::xs)) (r : Strict K (c::ys))
    (lt : K.key a < K.key c) : Sorted K (a::xs++c::ys) (a::zs) := by
  rw [List.cons_append]
  apply s.push
  intro x h
  rcases List.mem_append.mp h with u|u
  · exact l.head _ u
  · exact List.not_le.mp fun bad => List.not_le.mpr lt (List.le_trans (r.first _ u) bad)

theorem Sorted.both (s : Sorted K (xs++ys) zs) (l : Strict K (a::xs)) (r : Strict K (c::ys))
    (eq : K.key a = K.key c) : Sorted K (a::xs++c::ys) (a::zs) := by
  have u : Sorted K (a::(xs++ys)) (a::zs) := by
    apply s.push
    intro x h
    rcases List.mem_append.mp h with u|u
    · exact l.head _ u
    · rw [eq]; exact r.head _ u
  refine u.include ?_ (by simp only [List.length_cons,List.length_append]; omega) ?_
  · intro x h
    simp only [List.mem_append,List.mem_cons] at *
    grind
  · intro x h
    simp only [List.mem_cons,List.mem_append] at h
    rcases h with (rfl|h)|(rfl|h)
    · exact ⟨_,List.mem_cons_self ..,rfl⟩
    · exact ⟨_,by simp [h],rfl⟩
    · exact ⟨_,List.mem_cons_self ..,eq.symm⟩
    · exact ⟨_,by simp [h],rfl⟩

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

def mergeBody (cmp : Code) : Code :=
  let x := arg.R.L
  let y := arg.R.R
  let lt := (arg.L.fork (x.L.fork y.L)).seq cmp
  let gt := (arg.L.fork (y.L.fork x.L)).seq cmp
  let step := fun u v => (arg.L.fork (u.fork v)).seq .again
  let left := x.L.fork (step x.R y)
  let right := y.L.fork (step x y.R)
  let both := x.L.fork (step x.R y.R)
  .test x.tag (.test y.tag (.test lt left (.test gt right both)) x) y

def mergeCode (cmp : Code) := Code.fn (mergeBody cmp)

def mergeInput {α : Type} (K : Keys α) (v : V) (xs ys : List α) :=
  V.pair v (.pair (line K.name xs) (line K.name ys))

def mergeSteps (j n : Nat) := n*(2*j+1)+1

variable {α : Type} {b : Budget} {K : Keys α} {v : V} {cmp : Code} {j d : Nat}
  {xs ys : List α}

theorem mergeMore (j n : Nat) : mergeSteps j (n+1) = mergeSteps j n + (2*j+1) := by
  unfold mergeSteps; rw [Nat.succ_mul]; omega

theorem mergeRun {xs ys : List α} (ok : CanCompare b cmp v K j) (l : Strict K xs) (r : Strict K ys) (p : Code) :
    ∃ zs, Sorted K (xs++ys) zs ∧
      Work b p (mergeCode cmp) (mergeInput K v xs ys) (line K.name zs)
        (mergeSteps j (xs.length+ys.length)) := by
  have e := Work.same b (mergeBody cmp) (mergeInput K v xs ys)
  cases xs with
  | nil =>
    rw [List.nil_append]
    exact ⟨_,Sorted.self r,(Work.enter (e.R.L.atom e.R.R)).weaken (by unfold mergeSteps; omega)⟩
  | cons x xs =>
    cases ys with
    | nil =>
      rw [List.append_nil]
      exact ⟨_,Sorted.self l,(Work.enter (e.R.L.node (e.R.R.atom e.R.L))).weaken
        (by unfold mergeSteps; omega)⟩
    | cons y ys =>
      have u := e.R.L
      have w := e.R.R
      obtain ⟨i,lt,a⟩ := ok x y (mergeBody cmp)
      obtain ⟨k,gt,c⟩ := ok y x (mergeBody cmp)
      have g := (e.L.fork (u.L.fork w.L)).use a
      have h := (e.L.fork (w.L.fork u.L)).use c
      simp only [List.length_cons,show xs.length+1+(ys.length+1)=xs.length+ys.length+1+1 by omega]
      rw [mergeMore,mergeMore]
      by_cases q : K.key x < K.key y
      · obtain ⟨zs,s,t⟩ := mergeRun ok l.tail r p
        have z := u.L.fork ((e.L.fork (u.R.fork w)).use t.again)
        refine ⟨_,s.smaller l r q,Work.weaken (Work.enter (u.node (w.node (g.yes (lt.mpr q) z)))) ?_⟩
        rw [List.length_cons,←Nat.add_assoc xs.length,mergeMore]; omega
      · have z : i = 0 := Classical.byContradiction fun nz => q (lt.mp nz)
        by_cases m : K.key y < K.key x
        · obtain ⟨zs,s,t⟩ := mergeRun ok l r.tail p
          have step := w.L.fork ((e.L.fork (u.fork w.R)).use t.again)
          refine ⟨_,(s.swap.smaller r l m).swap,Work.weaken (Work.enter
            (u.node (w.node (g.no z (h.yes (gt.mpr m) step))))) ?_⟩
          rw [List.length_cons,show xs.length+1+ys.length=xs.length+ys.length+1 by omega,mergeMore]
          omega
        · have z' : k = 0 := Classical.byContradiction fun nz => m (gt.mp nz)
          obtain ⟨zs,s,t⟩ := mergeRun ok l.tail r.tail p
          have step := u.L.fork ((e.L.fork (u.R.fork w.R)).use t.again)
          have eq := List.le_antisymm (List.not_lt.mp m) (List.not_lt.mp q)
          exact ⟨_,s.both l r eq,Work.weaken (Work.enter
            (u.node (w.node (g.no z (h.no z' step))))) (by omega)⟩
termination_by xs.length + ys.length
decreasing_by all_goals subst_vars; simp_all only [List.length_cons]; omega

def sortBody (cmp : Code) : Code :=
  let run := fun t => (arg.R.L.fork t).seq .again
  let recs := (run arg.L.L).fork (run arg.L.R)
  let result := (arg.R.L.fork recs).seq (mergeCode cmp)
  .test arg.R.R.tag ((arg.R.seq splitCode).keep result) arg.R

def sortCode (cmp : Code) := Code.fn (sortBody cmp)

def sortSteps (j n d : Nat) := n*(2*j+8)*(d+1)+1

theorem sortAdd {a c l r n : Nat} (sum : a+c = n) (sa : l ≤ a) (sc : r ≤ c) (pos : 0 < n) :
    n+1 + (0+(sortSteps j a d + sortSteps j c d)+mergeSteps j (l+r)) + 1 ≤
      sortSteps j n (d+1) := by
  have p : l+r ≤ n := by omega
  have m := Nat.mul_le_mul_right (2*j+1) p
  unfold sortSteps mergeSteps
  rw [show a*(2*j+8)*(d+1)+1+(c*(2*j+8)*(d+1)+1)=n*(2*j+8)*(d+1)+2 by
    rw [←sum,Nat.add_mul,Nat.add_mul]; omega,Nat.mul_succ (n*(2*j+8)) (d+1)]
  rw [Nat.mul_add n (2*j),Nat.mul_one] at m
  rw [Nat.mul_add n (2*j)]
  omega

theorem sortRun {xs : List α} {d : Nat} (ok : CanCompare b cmp v K j) (lim : xs.length ≤ width d) (p : Code) :
    ∃ ys, Sorted K xs ys ∧
      Work b p (sortCode cmp) (.pair v (line K.name xs)) (line K.name ys) (sortSteps j xs.length d) := by
  have e := Work.same b (sortBody cmp) (.pair v (line K.name xs))
  have m : 1 ≤ sortSteps j xs.length d := by unfold sortSteps; omega
  match xs with
  | [] => exact ⟨[],Sorted.self .nil,(Work.enter (e.R.R.atom e.R)).weaken m⟩
  | [x] => exact ⟨[x],Sorted.self (by simp [Strict]),(Work.enter (e.R.R.atom e.R)).weaken m⟩
  | x::y::xs =>
    cases d with
    | zero => simp at lim
    | succ d =>
      let all := x::y::xs
      obtain ⟨u,w,sz,s1,s2,cov,sp⟩ := alternating (b := b) K.name all (sortBody cmp)
      rw [width_next] at lim
      have size : all.length ≤ width d+width d := lim
      obtain ⟨U,lu,a⟩ := sortRun ok (show u.length ≤ width d by omega) p
      obtain ⟨W,lw,c⟩ := sortRun ok (show w.length ≤ width d by omega) p
      obtain ⟨Z,h,run⟩ := mergeRun ok lu.sorted lw.sorted (sortBody cmp)
      have sub : U++W ⊆ all := by
        intro q hq
        apply (cov q).mpr
        exact (List.mem_append.mp hq).imp (fun h => lu.subset h) (fun h => lw.subset h)
      have su := lu.size
      have sw := lw.size
      have small : (U++W).length ≤ all.length := by rw [List.length_append]; omega
      have key : ∀ z ∈ all, ∃ t ∈ U++W, K.key z = K.key t := by
        intro z hz
        rcases (cov _).mp hz with m|m
        · obtain ⟨_,a,c⟩ := lu.covers _ m
          exact ⟨_,List.mem_append.mpr (.inl a),c⟩
        · obtain ⟨_,a,c⟩ := lw.covers _ m
          exact ⟨_,List.mem_append.mpr (.inr a),c⟩
      have f := Work.same b (sortBody cmp)
        (V.pair (.pair (line K.name u) (line K.name w)) (.pair v (line K.name all)))
      have both := ((f.R.L.fork f.L.L).use a.again).fork ((f.R.L.fork f.L.R).use c.again)
      have step := (e.R.use sp).keep ((f.R.L.fork both).seq run)
      refine ⟨_,h.include sub small key,Work.weaken (Work.enter (e.R.R.node step)) ?_⟩
      exact sortAdd sz su sw (Nat.succ_pos _)
termination_by d

end RangeLIS.Fast

/-! Ranks may exceed one source-language numeral. Use a fixed number
of digits, least significant first. The most significant unequal digit
can be found by equality of the tails. -/

namespace RangeLIS.Fast
open Code

def digits (m : Nat) : Nat → Nat → V
  | 0, _ => .num 0
  | d+1, i => .pair (.num (i%m)) (digits m d (i/m))

def zeroBody : Code :=
  .test arg ((lit 0).fork ((arg.minus (lit 1)).seq .again)) (lit 0)

def incBody : Code :=
  let n := arg.R.L.plus (lit 1)
  .test arg.R.tag
    (.test (n.less arg.L) (n.fork arg.R.R) ((lit 0).fork ((arg.L.fork arg.R.R).seq .again)))
    (lit 0)

def smallerBody : Code :=
  .test (arg.L.R.equal arg.R.R) (arg.L.L.less arg.R.L)
    ((arg.L.R.fork arg.R.R).seq .again)

variable {b : Budget} {d m i j : Nat}

theorem zeroDigits (one : 1 ≤ b.cap) (m : Nat) (cap : d ≤ b.cap) (p : Code) :
    Work b p (.fn zeroBody) (.num d) (digits m d 0) (d+1) := by
  induction d with
  | zero => exact Work.enter ((Work.same b zeroBody _).iszero Work.zero)
  | succ d ih =>
    have z := Work.same b zeroBody (.num (d+1))
    have v := (z.minus (Work.lit one)).use (ih (by omega)).again
    rw [digits,Nat.zero_div,Nat.zero_mod]
    exact Work.weaken (Work.enter (z.nz (Nat.succ_ne_zero _) (Work.zero.fork v))) (by omega)

theorem incDigits (pos : 0 < m) (cap : m ≤ b.cap) (d i : Nat) (p : Code) :
    Work b p (.fn incBody) (.pair (.num m) (digits m d i)) (digits m d (i+1)) (d+1) := by
  induction d generalizing i with
  | zero => exact Work.enter ((Work.same b incBody _).R.atom Work.zero)
  | succ d ih =>
    have z := Work.same b incBody (V.pair (.num m) (digits m (d+1) i))
    have low := Nat.mod_lt i pos
    have step := z.R.L.plus (Work.lit (by omega : 1 ≤ b.cap)) (show i%m+1 ≤ b.cap by omega)
    have a := Nat.mod_add_div i m
    have c := Nat.mod_add_div (i+1) m
    have h := Nat.mod_lt (i+1) pos
    have z₁ : i/m ≤ (i+1)/m := Nat.div_le_div_right (Nat.le_succ i)
    simp only [digits]
    by_cases lt : i%m+1 < m
    · have eq : (i+1)/m = i/m := by
        by_cases u : i/m+1 ≤ (i+1)/m
        · have v := Nat.mul_le_mul_left m u
          rw [Nat.mul_succ] at v
          omega
        omega
      rw [eq] at c ⊢
      rw [show (i+1)%m = i%m+1 by omega]
      exact Work.weaken (Work.enter (z.R.node (step.lt z.L lt (step.fork z.R.R)))) (by omega)
    · have eq : (i+1)/m = i/m+1 := by
        have l : m*(i/m+1) ≤ i+1 := by rw [Nat.mul_succ]; omega
        have u : i/m+1 ≤ (i+1)/m := (Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm]; exact l)
        by_cases r : i/m+1+1 ≤ (i+1)/m
        · have v := Nat.mul_le_mul_left m r
          rw [Nat.mul_succ,Nat.mul_succ] at v
          omega
        omega
      rw [eq,Nat.mul_succ] at c
      rw [eq,show (i+1)%m=0 by omega]
      have v := (z.L.fork z.R.R).use (ih (i/m)).again
      exact Work.weaken (Work.enter (z.R.node (step.ge z.L (by omega) (Work.zero.fork v)))) (by omega)

theorem divSmall (pos : 0 < m) (hi : i < m^(d+1)) : i/m < m^d :=
  (Nat.div_lt_iff_lt_mul pos).mpr (by rwa [Nat.pow_succ] at hi)

theorem digits_unique (pos : 0 < m) (u : i < m^d) (v : j < m^d)
    (eq : digits m d i = digits m d j) : i = j := by
  induction d generalizing i j with
  | zero => simp at u v; omega
  | succ d ih =>
    simp only [digits,V.pair.injEq,V.num.injEq] at eq
    have e := ih (divSmall pos u) (divSmall pos v) eq.2
    have a := Nat.mod_add_div i m
    rw [e,eq.1,Nat.mod_add_div] at a
    exact a.symm

theorem smallerDigits (pos : 0 < m) (u : i < m^d) (v : j < m^d) (p : Code) :
    ∃ z, (z ≠ 0 ↔ i < j) ∧ Work b p (.fn smallerBody) (.pair (digits m d i) (digits m d j))
      (.num z) (d+1) := by
  induction d generalizing i j with
  | zero =>
    have z := Work.same b smallerBody (V.pair (.num 0) (.num 0))
    obtain ⟨k,l,t⟩ := z.L.L.testLT z.R.L
    refine ⟨_,?_,Work.enter (z.L.R.equal z.R.R rfl t)⟩
    simp at u v; omega
  | succ d ih =>
    have z := Work.same b smallerBody (V.pair (digits m (d+1) i) (digits m (d+1) j))
    have a := Nat.mod_add_div i m
    have c := Nat.mod_add_div j m
    by_cases h : i/m = j/m
    · obtain ⟨k,l,t⟩ := z.L.L.testLT z.R.L
      refine ⟨_,?_,Work.weaken (Work.enter (z.L.R.equal z.R.R (congrArg (digits m d) h) t)) (by omega)⟩
      change k ≠ 0 ↔ i%m < j%m at l
      rw [h] at a
      omega
    · have iu := divSmall pos u
      have jv := divSmall pos v
      have ne := mt (digits_unique pos iu jv) h
      obtain ⟨k,l,t⟩ := ih iu jv
      refine ⟨k,?_,Work.enter (z.L.R.different z.R.R ne ((z.L.R.fork z.R.R).use t.again))⟩
      have a₁ : i ≤ j → i/m ≤ j/m := fun le => Nat.div_le_div_right le
      have b₁ : j ≤ i → j/m ≤ i/m := fun le => Nat.div_le_div_right le
      omega

end RangeLIS.Fast

/-! Building a search tree on an ordered list. A fast and a slow
cursor find the midpoint without computing a large length. -/

namespace RangeLIS.Fast
open Code

def halveBody : Code :=
  let step := (arg.L.R.R.fork arg.R.R).seq .again
  .test arg.L.R.tag (step.keep ((arg.R.R.L.fork arg.L.L).fork arg.L.R)) ((lit 0).fork arg.R)

def halveCode := Code.fn halveBody

variable {α : Type} {b : Budget} {xs ys : List α} {v : V} {p : Code}

theorem cursor {xs ys : List α} (e : α → V) (le : xs.length ≤ 2*ys.length+1) (p : Code) :
    ∃ l r : List α, ys = l++r ∧ l.length = xs.length/2 ∧
      Work b p halveCode (.pair (line e xs) (line e ys))
        (.pair (line e l) (line e r)) (xs.length+1) := by
  have a := Work.same b halveBody (.pair (line e xs) (line e ys))
  match xs with
  | [] => exact ⟨[],ys,rfl,by simp,Work.enter (a.L.R.atom (Work.zero.fork a.R))⟩
  | [x] => exact ⟨[],ys,rfl,by simp,Work.weaken (Work.enter (a.L.R.atom (Work.zero.fork a.R))) (by simp)⟩
  | x::y::xs =>
    cases ys with
    | nil => simp at le
    | cons z ys =>
      obtain ⟨l,r,eq,sz,run⟩ := cursor e (show xs.length ≤ 2*ys.length+1 by
        simp only [List.length_cons] at le; omega) p
      have u := Work.same b halveBody (V.pair (.pair (line e l) (line e r))
        (.pair (line e (x::y::xs)) (line e (z::ys))))
      have k := (a.L.R.R.fork a.R.R).use run.again
      have t := k.keep ((u.R.R.L.fork u.L.L).fork u.L.R)
      exact ⟨z::l,r,by rw [List.cons_append,eq],
        by simp only [List.length_cons]; omega,Work.weaken (Work.enter (a.L.R.node t))
        (by simp only [List.length_cons]; omega)⟩
termination_by xs.length

theorem halve (e : α → V) (h : 2 ≤ xs.length) (p : Code) :
    ∃ a c : α, ∃ l r : List α, xs = (a::l)++(c::r) ∧ l.length ≤ r.length ∧
      r.length ≤ l.length+1 ∧ Work b p halveCode (.pair (line e xs) (line e xs))
        (.pair (line e (a::l)) (line e (c::r))) (xs.length+1) := by
  obtain ⟨l,r,eq,sz,w⟩ := cursor (b := b) e (show xs.length ≤ 2*xs.length+1 by omega) p
  have len := congrArg List.length eq
  rw [List.length_append] at len
  cases l with
  | nil => simp only [List.length_nil] at sz; omega
  | cons a l =>
    cases r with
    | nil => simp only [List.length_nil] at len; omega
    | cons c r =>
      simp only [List.length_cons] at sz len
      exact ⟨a,c,l,r,eq,by omega,by omega,w⟩

def rank (K : Keys α) (xs : List α) (a : α) :=
  (xs.filter (fun x => decide (K.key x < K.key a))).length

variable {K : Keys α} {a c : α}

theorem rank_eq (h : K.key a = K.key c) : rank K xs a = rank K xs c := by
  simp only [rank,h]

theorem rank_mono (xs : List α) (h : K.key a ≤ K.key c) : rank K xs a ≤ rank K xs c := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons u xs ih =>
    have imp : K.key u < K.key a → K.key u < K.key c :=
      fun l => List.not_le.mp fun bad => (List.not_le.mpr l) (List.le_trans h bad)
    unfold rank at *
    simp only [List.filter_cons,decide_eq_true_eq]
    split <;> split <;> try simp only [List.length_cons]
    all_goals first | omega | grind

theorem rank_lt (mem : a ∈ xs) (lt : K.key a < K.key c) :
    rank K xs a < rank K xs c := by
  induction xs with
  | nil => contradiction
  | cons u xs ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · have z := rank_mono xs (List.le_of_lt lt)
      unfold rank at *
      simp only [List.filter_cons,decide_eq_true_eq,List.lt_irrefl,ite_false,lt,ite_true,List.length_cons]
      omega
    · have z := ih m
      have imp : K.key u < K.key a → K.key u < K.key c := fun l => List.lt_trans l lt
      unfold rank at *
      simp only [List.filter_cons,decide_eq_true_eq]
      split <;> split <;> try simp only [List.length_cons]
      all_goals first | omega | grind

theorem rank_bound (mem : a ∈ xs) : rank K xs a < xs.length := by
  have s := List.filter_sublist (p := fun x => decide (K.key x < K.key a)) (l := xs)
  rcases Nat.lt_or_eq_of_le s.length_le with lt|eq
  · exact lt
  · have h := (List.filter_eq_self.mp (s.eq_of_length eq)) _ mem
    simp [List.lt_irrefl] at h

theorem rank_join (K : Keys α) (xs ys : List α) (a : α) :
    rank K (xs++ys) a = rank K xs a + rank K ys a := by
  simp [rank]

theorem rank_split (s : Strict K (xs++ys)) (mem : a ∈ xs) :
    rank K (xs++ys) a = rank K xs a := by
  rw [rank_join]
  have z : rank K ys a = 0 := by
    unfold rank
    rw [List.filter_eq_nil_iff.mpr]
    · rfl
    · intro x h
      exact fun u => (List.lt_asymm ((List.pairwise_append.mp s).2.2 _ mem _ h)) (of_decide_eq_true u)
  omega

theorem rank_extend (s : Strict K (xs++ys)) (mem : a ∈ ys) :
    rank K (xs++ys) a = xs.length + rank K ys a := by
  rw [rank_join]
  unfold rank
  rw [List.filter_eq_self.mpr (fun x h => decide_eq_true ((List.pairwise_append.mp s).2.2 x h _ mem))]

end RangeLIS.Fast

/-! The comparison dictionary. The search tree is built by splitting
the sorted list. Leaves receive consecutive ranks. -/

namespace RangeLIS.Fast
open Code

def branch (pivot l r : V) := V.pair (.pair l r) pivot

def orderBody : Code :=
  let small := ((lit 0).fork arg.R.R).fork (arg.R.seq (.fn incBody))
  let split := (arg.L.fork arg.L).seq halveCode
  let a := (arg.L.L.fork arg.R.R).seq .again
  let c := (arg.R.L.R.fork (arg.R.R.R.L.fork arg.L.R)).seq .again
  let pair := ((arg.R.L.L.fork arg.L.L).fork arg.R.R.L.R.L).fork arg.L.R
  .test arg.L.R.tag (split.keep (a.keep (c.keep pair))) small

def orderCode := Code.fn orderBody

inductive Orchard {α : Type} (K : Keys α) (m d : Nat) : Nat → Nat → List α → V → Prop
  | leaf {h i a} : Orchard K m d h i [a] (.pair (.num 0) (digits m d i))
  | split {h i l c r X Y} : Orchard K m d h i l X →
      Orchard K m d h (i+l.length) (c::r) Y →
      Orchard K m d (h+1) i (l++c::r) (branch (K.name c) X Y)

def orderSteps (d n h : Nat) := n*((d+8)*(h+1))

def orderInput {α : Type} (K : Keys α) (m d i : Nat) (xs : List α) :=
  V.pair (line K.name xs) (.pair (.num m) (digits m d i))

variable {α : Type} {K : Keys α} {xs ys : List α} {m d i h j : Nat} {b : Budget}
  {v T : V} {cmp : Code} {a : α}

theorem orderCost {l r n : Nat} (sum : l+r = n) (pos : 1 ≤ n) :
    n+1+(orderSteps d l h+(orderSteps d r h+0))+1 ≤ orderSteps d n (h+1) := by
  unfold orderSteps
  simp only [Nat.add_zero]
  rw [←Nat.add_mul,sum,Nat.mul_succ (d+8) (h+1),Nat.mul_add n]
  have a := Nat.mul_le_mul_left n (show 8 ≤ d+8 by omega)
  omega

theorem orderRun {h i : Nat} {xs : List α} (pos : 0 < m) (cap : m ≤ b.cap)
    (ne : xs ≠ []) (hi : xs.length ≤ width h) (p : Code) :
    ∃ T, Orchard K m d h i xs T ∧ Work b p orderCode (orderInput K m d i xs)
      (.pair T (digits m d (i+xs.length))) (orderSteps d xs.length h) := by
  have z := Work.same b orderBody (orderInput K m d i xs)
  match xs with
  | [] => contradiction
  | [x] =>
    have step := z.R.use (incDigits pos cap d i orderBody)
    refine ⟨_,.leaf,Work.weaken (Work.enter (z.L.R.atom ((Work.zero.fork z.R.R).fork step))) ?_⟩
    unfold orderSteps
    simp only [List.length_cons,List.length_nil,Nat.mul_succ]
    omega
  | x::y::ys =>
    cases h with
    | zero => simp at hi
    | succ h =>
      let all := x::y::ys
      have size : all.length ≤ width h+width h := by rw [←width_next]; exact hi
      obtain ⟨a,c,l,r,eq,le,le',s⟩ := halve (b := b) K.name
        (show 2 ≤ all.length by simp [all]) orderBody
      have len : (a::l).length + (c::r).length = all.length := by rw [eq,List.length_append]
      have lsz : (a::l).length ≤ width h := by simp only [List.length_cons] at *; omega
      have rsz : (c::r).length ≤ width h := by simp only [List.length_cons] at *; omega
      obtain ⟨L,t,u⟩ := orderRun (i := i) pos cap (by simp) lsz p
      obtain ⟨R,q,w⟩ := orderRun (i := i+(a::l).length) pos cap (by simp) rsz p
      let J := V.pair (.pair (line K.name (a::l)) (line K.name (c::r))) (orderInput K m d i all)
      let U := V.pair (.pair L (digits m d (i+(a::l).length))) J
      let W := V.pair (.pair R (digits m d (i+(a::l).length+(c::r).length))) U
      have y₁ := Work.same b orderBody J
      have y₂ := Work.same b orderBody U
      have y₃ := Work.same b orderBody W
      have run1 := (y₁.L.L.fork y₁.R.R).use u.again
      have run2 := (y₂.R.L.R.fork (y₂.R.R.R.L.fork y₂.L.R)).use w.again
      have out := ((y₃.R.L.L.fork y₃.L.L).fork y₃.R.R.L.R.L).fork y₃.L.R
      have v := ((z.L.fork z.L).use s).keep (run1.keep (run2.keep out))
      refine ⟨branch (K.name c) L R,?_,Work.weaken (Work.enter (z.L.R.node
        (v.out ?_))) (orderCost len (by simp [all]))⟩
      · change Orchard _ _ _ _ _ all _
        rw [eq]
        exact .split t q
      · change V.pair _ (digits m d (i+(a::l).length+(c::r).length)) = _
        rw [Nat.add_assoc i,len]
        rfl
termination_by h

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

def seekRankBody (cmp : Code) : Code :=
  let tree := arg.L.R
  let first := (arg.L.L.fork (arg.R.fork tree.R)).seq cmp
  let next := fun sub => ((arg.L.L.fork sub).fork arg.R).seq .again
  .test tree.L.tag (.test first (next tree.L.L) (next tree.L.R)) tree.R

def seekRank (cmp : Code) := Code.fn (seekRankBody cmp)
def seekSteps (j h : Nat) := (j+1)*(h+1)

variable {α : Type} {K : Keys α} {xs ys : List α} {m d i h j : Nat} {b : Budget}
  {v T : V} {cmp : Code} {a : α}

theorem Orchard.seek (s : Orchard K m d h i xs T) (ok : CanCompare b cmp v K j)
    (sorted : Strict K xs) (existsKey : ∃ x ∈ xs, K.key a = K.key x) (p : Code) :
    Work b p (seekRank cmp) (.pair (.pair v T) (K.name a))
      (digits m d (i+rank K xs a)) (seekSteps j h) := by
  induction s with
  | @leaf h i x =>
    obtain ⟨y,mem,eq⟩ := existsKey
    have e : y = x := List.mem_singleton.mp mem
    subst y
    rw [rank_eq eq,show rank K [x] x = 0 by simp [rank,List.lt_irrefl],Nat.add_zero]
    have u := Work.same b (seekRankBody cmp)
      (V.pair (.pair v (.pair (.num 0) (digits m d i))) (K.name a))
    exact Work.weaken (Work.enter (u.L.R.L.atom u.L.R.R))
      (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  | @split h i l c r X Y _ _ left right =>
    obtain ⟨x,mem,eq⟩ := existsKey
    have e := Work.same b (seekRankBody cmp)
      (V.pair (.pair v (branch (K.name c) X Y)) (K.name a))
    have p₁ := (e.L.L.fork e.L.R.L.L).fork e.R
    have p₂ := (e.L.L.fork e.L.R.L.R).fork e.R
    obtain ⟨u,sign,t⟩ := ok a c (seekRankBody cmp)
    have test := (e.L.L.fork (e.R.fork e.L.R.R)).use t
    obtain ⟨ls,rs,rel⟩ := List.pairwise_append.mp sorted
    have st : j+seekSteps j h+1 = seekSteps j (h+1) := by unfold seekSteps; rw [Nat.mul_succ _ (h+1)]; omega
    rw [←st]
    rcases List.mem_append.mp mem with m|m
    · have small : K.key a < K.key c := eq.symm ▸ rel x m c (List.mem_cons_self ..)
      rw [rank_eq eq,rank_split sorted m,rank_eq eq.symm]
      exact Work.enter (e.L.R.L.node
        (test.yes (sign.mpr small) (p₁.use (left ls ⟨_,m,eq⟩).again)))
    · have large : K.key c ≤ K.key a := by rw [eq]; exact Strict.first rs _ m
      have nz : u = 0 := Classical.byContradiction fun nz => List.not_lt.mpr large (sign.mp nz)
      rw [rank_eq eq,rank_extend sorted m,rank_eq eq.symm,←Nat.add_assoc]
      exact Work.enter (e.L.R.L.node
        (test.no nz (p₂.use (right rs ⟨_,m,eq⟩).again)))

/-- The traversal enters each requested call and discards its return value. -/
def warmBody (p : Code) :=
  let front := (arg.L.fork arg.R.L).seq p
  let tail := (arg.L.fork arg.R.R).seq .again
  Code.test arg.R.tag ((front.fork tail).seq (lit 0)) (lit 0)

def warm (p : Code) := Code.fn (warmBody p)

variable {e : α → V} {q p f : Code}

theorem warmRun
    (call : ∀ a ∈ xs, ∃ z, Work b (warmBody p) p (.pair v (e a)) z j) (f : Code) :
    Work b f (warm p) (.pair v (line e xs)) (.num 0) (xs.length*(j+1)+1) := by
  induction xs with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    exact Work.enter ((Work.same b (warmBody p) (.pair v (.num 0))).R.atom Work.zero)
  | cons a xs ih =>
    obtain ⟨z,h⟩ := call a (List.mem_cons_self ..)
    have u := ih fun x hx => call x (List.mem_cons_of_mem _ hx)
    have r := Work.same b (warmBody p) (V.pair v (line e (a::xs)))
    have step := (r.L.fork r.R.L).use h
    have tail := (r.L.fork r.R.R).use u.again
    exact Work.weaken (Work.enter (r.R.node ((step.fork tail).seq Work.zero)))
      (by rw [List.length_cons,Nat.succ_mul]; omega)

theorem warmCached (h : Cached b f (warm p) (.pair v (line e xs))) (mem : a ∈ xs) :
    Cached b (warmBody p) p (.pair v (e a)) := by
  induction xs generalizing f with
  | nil => contradiction
  | cons x xs ih =>
    have r := Work.same b (warmBody p) (V.pair v (line e (x::xs)))
    have z := (h.body.node r.R).before.fork
    rcases List.mem_cons.mp mem with rfl|m
    · exact z.1.after (r.L.fork r.R.L)
    · exact ih (z.2.after (r.L.fork r.R.R)).unroll m

end RangeLIS.Fast

namespace RangeLIS.Fast
open Code

/-! Recover any intermediate call of a completed computation. The
original cost proof supplies the result, even when some arguments
were already cached. -/

variable {b c : Budget} {p q f : Code} {i j d h m : Nat} {x y v T : V}

theorem recover (a : Cached c f (.seq p q) x) (w : Work b f p x y i) (eq : c.cap = b.cap) :
    Cached c f q y := a.after (a.before.result w eq)

def rankData (v : V) (m d : Nat) := V.pair v (.pair (.num m) (.num d))

def rankSort (cmp : Code) := (arg.L.L.fork arg.R).seq (sortCode cmp)

def rankTree : Code :=
  let m := arg.R.L.R.L
  let d := arg.R.L.R.R
  (arg.L.fork (m.fork (d.seq (.fn zeroBody)))).seq orderCode.L

def rankBefore (cmp : Code) :=
  let tree := (rankSort cmp).keep rankTree
  let data := arg.L.L.fork tree
  data.fork arg.R

def rankSetupBody (cmp : Code) :=
  let prep := warm (seekRank cmp)
  (rankBefore cmp).seq ((arg.L.fork prep).seq arg.L)

def rankSetup (cmp : Code) := Code.fn (rankSetupBody cmp)

def rankSteps (n j d h : Nat) :=
  sortSteps j n h + (d+1+orderSteps d n h) + (n*(seekSteps j h+1)+1) + 1

variable {α : Type} {K : Keys α} {xs ys : List α} {cmp : Code}

def rankedArgs (K : Keys α) (v : V) (m d : Nat) (xs : List α) :=
  V.pair (rankData v m d) (line K.name xs)

structure Ranked (b : Budget) (cmp : Code) (K : Keys α) (xs : List α) (m d : Nat) (U : V) : Prop where
  order : ∃ ρ : α → Nat, (∀ a ∈ xs, ρ a < m^d) ∧
    (∀ a ∈ xs, ∀ c ∈ xs, ρ a < ρ c ↔ K.key a < K.key c) ∧
    ∀ a ∈ xs, ∀ p, Wire b p (seekRank cmp) (.pair U (K.name a)) (digits m d (ρ a))

theorem rankSetupRun
    (ok : CanCompare b cmp v K j) (hi : xs.length ≤ width h) (fits : xs.length ≤ m^d)
    (ne : xs ≠ []) (pos : 0 < m) (mc : m ≤ b.cap) (dc : d ≤ b.cap) (p : Code) :
    ∃ U, Work b p (rankSetup cmp) (rankedArgs K v m d xs) U (rankSteps xs.length j d h) ∧
      ∀ c : Budget, c.cap = b.cap → Cached c p (rankSetup cmp) (rankedArgs K v m d xs) →
        Ranked c cmp K xs m d U := by
  let F := rankSetupBody cmp
  obtain ⟨ys,s,run⟩ := sortRun ok hi F
  have nonempty : ys ≠ [] := by
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil xs ne
    obtain ⟨_,mem,_⟩ := s.covers _ ha
    exact List.ne_nil_of_mem mem
  obtain ⟨T,tree,ord⟩ := orderRun (K := K) (i := 0) (d := d) pos mc nonempty
    (Nat.le_trans s.size hi) F
  let ρ := rank K ys
  let U := V.pair v T
  let x := rankedArgs K v m d xs
  have e := Work.same b F x
  have a := Work.same b F (V.pair (line K.name ys) x)
  have z := zeroDigits (by omega : 1 ≤ b.cap) m dc F
  have t := (a.L.fork (a.R.L.R.L.fork (a.R.L.R.R.use z))).seq ord.L
  have make := ((e.L.L.fork e.R).use run).keep t
  have data := (e.L.L.fork make).fork e.R
  have call : ∀ u ∈ xs, ∀ p, Work b p (seekRank cmp) (.pair U (K.name u))
      (digits m d (ρ u)) (seekSteps j h) := by
    intro u hu q
    simpa only [Nat.zero_add] using tree.seek ok s.sorted (s.covers _ hu) q
  have g := warmRun (p := seekRank cmp) (v := U) (xs := xs) (e := K.name)
    (fun u hu => ⟨_,call _ hu _⟩) F
  have k := Work.same b F (V.pair U (line K.name xs))
  have out := (k.L.fork g).seq (Work.same b F (.pair U (.num 0))).L
  refine ⟨U,Work.weaken (Work.enter (data.seq out)) ?_,?_⟩
  · have v : orderSteps d ys.length h ≤ orderSteps d xs.length h := Nat.mul_le_mul_right _ s.size
    unfold rankSteps
    omega
  intro c eq hot
  have saved := (recover hot.body data eq).before.fork.2
  refine ⟨ρ,?_,?_,?_⟩
  · intro a mem
    obtain ⟨u,hu,e⟩ := s.covers _ mem
    rw [show ρ a = rank K ys u from rank_eq e]
    exact Nat.lt_of_lt_of_le (rank_bound hu) (Nat.le_trans s.size fits)
  · intro a ha r hr
    constructor
    · exact fun lt => List.not_le.mp fun le => Nat.not_le.mpr lt (rank_mono ys le)
    · intro lt
      obtain ⟨u,hu,e⟩ := s.covers _ ha
      unfold ρ
      rw [rank_eq e]
      exact rank_lt hu (by rwa [←e])
  · intro u hu q
    exact ((warmCached saved hu).result (call u hu _) eq).reframe

end RangeLIS.Fast
