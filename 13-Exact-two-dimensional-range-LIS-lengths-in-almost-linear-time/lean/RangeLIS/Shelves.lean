module

public import RangeLIS.Assembly

@[expose] public section

/-!
Preparing both histories at a cut and querying the relevant groups.
-/

/-! A traversal of all versions of the outer tree. The configuration
is fixed while sweeping one side of a cut. Empty trees of the same
depth share their call, and prepending changes only one path. -/

namespace RangeLIS
open Code

def outerBody (worker : Code) : Code :=
  let run := worker
  let l := (arg.L.fork arg.R.R.L).seq .again
  let r := (arg.L.fork arg.R.R.R).seq .again
  (run.fork (.test arg.R.R.tag (l.fork r) (lit 0))).seq (lit 0)

def outerCode (worker : Code) := Code.fn (outerBody worker)

def OuterKeys (K : List Key) (worker : Code) (cfg : V) (H : Nat) (w : List Nat) :
    Nat → Nat → Prop
  | s, 0 => (outerBody worker,.pair cfg (index H w s 0)) ∈ K
  | s, d+1 =>
    (outerBody worker,.pair cfg (index H w s (d+1))) ∈ K ∧
    OuterKeys K worker cfg H w s d ∧ OuterKeys K worker cfg H w (s+width d) d

variable {K L : List Key} {worker : Code} {cfg : V} {H s d x l r : Nat} {w : List Nat}

theorem OuterKeys.root (h : OuterKeys K worker cfg H w s d) :
    (outerBody worker,.pair cfg (index H w s d)) ∈ K := by
  cases d with
  | zero => exact h
  | succ => exact h.1

theorem OuterKeys.more (h : OuterKeys K worker cfg H w s d) (inc : K ⊆ L) :
    OuterKeys L worker cfg H w s d := by
  induction d generalizing s with
  | zero => exact inc h
  | succ d ih => exact ⟨inc h.1,ih h.2.1,ih h.2.2⟩

theorem OuterKeys.skip (h : OuterKeys K worker cfg H w s d) (out : ¬(s < x ∧ x ≤ s+width d)) :
    OuterKeys K worker cfg H (x::w) s d := by
  induction d generalizing s with
  | zero => rw [OuterKeys,index_skip H w out]; exact h
  | succ d ih =>
    have := width_next d
    rw [OuterKeys,index_skip H w out]
    exact ⟨h.1,ih h.2.1 (by omega),ih h.2.2 (by omega)⟩

theorem outer_start (worker : Code) (cfg : V) (H d : Nat) :
    ∃ K : List Key, K.length ≤ d+1 ∧ ∀ s, OuterKeys K worker cfg H [] s d := by
  induction d with
  | zero =>
    refine ⟨[(outerBody worker,.pair cfg (index H [] 0 0))],Nat.le_refl _,?_⟩
    intro s
    rw [OuterKeys,base_same H s 0]
    exact List.mem_cons_self ..
  | succ d ih =>
    obtain ⟨K,le,h⟩ := ih
    refine ⟨(outerBody worker,.pair cfg (index H [] 0 (d+1)))::K,Nat.succ_le_succ le,?_⟩
    intro s
    rw [OuterKeys,base_same H s 0]
    exact ⟨List.mem_cons_self ..,(h _).more (List.subset_cons_of_subset _ (List.Subset.refl _)),
      (h _).more (List.subset_cons_of_subset _ (List.Subset.refl _))⟩

theorem outer_step (h : OuterKeys K worker cfg H w s d) (x : Nat) :
    ∃ L : List Key, L.length ≤ d+1 ∧ OuterKeys (L++K) worker cfg H (x::w) s d := by
  induction d generalizing s with
  | zero =>
    exact ⟨[(outerBody worker,.pair cfg (index H (x::w) s 0))],Nat.le_refl _,List.mem_cons_self ..⟩
  | succ d ih =>
    let k : Key := (outerBody worker,.pair cfg (index H (x::w) s (d+1)))
    by_cases y : x ≤ s+width d
    · obtain ⟨L,len,a⟩ := ih h.2.1
      have b := h.2.2.skip (x := x) (by omega)
      refine ⟨k::L,Nat.succ_le_succ len,List.mem_cons_self ..,?_,?_⟩
      · exact a.more (List.subset_cons_of_subset _ (List.Subset.refl _))
      · exact b.more (List.subset_append_right ..)
    · obtain ⟨L,len,a⟩ := ih h.2.2
      have b := h.2.1.skip (x := x) (by omega)
      refine ⟨k::L,Nat.succ_le_succ len,List.mem_cons_self ..,?_,?_⟩
      · exact b.more (List.subset_append_right ..)
      · exact a.more (List.subset_cons_of_subset _ (List.Subset.refl _))

theorem outer_keys (worker : Code) (cfg : V) (H : Nat) (lr : l ≤ r) (hi : r ≤ w.length) :
    ∃ K : List Key, K.length ≤ (r-l+1)*(H+1) ∧
      ∀ i, l ≤ i → i ≤ r → OuterKeys K worker cfg H (part w i r) 0 H := by
  generalize e : r-l = n
  induction n generalizing l with
  | zero =>
    obtain ⟨K,len,h⟩ := outer_start worker cfg H H
    refine ⟨K,by simpa using len,?_⟩
    intro i lo up
    rw [show i = r by omega,part_self]
    exact h _
  | succ n ih =>
    obtain ⟨K,len,h⟩ := ih (l := l+1) (by omega) (by omega)
    have good := h (l+1) (Nat.le_refl _) (by omega)
    have le : l < w.length := by omega
    obtain ⟨L,size,b⟩ := outer_step good w[l]
    refine ⟨L++K,?_,?_⟩
    · rw [List.length_append,Nat.succ_mul]; omega
    intro i lo up
    rcases Nat.lt_or_eq_of_le lo with lt|rfl
    · exact (h i lt up).more (List.subset_append_right ..)
    rw [part_cons (List.getElem?_eq_getElem le) (by omega)]
    exact b

end RangeLIS

/-! Every distinct outer input pays at most once for its worker. -/

namespace RangeLIS
open Code

variable {worker p : Code} {b : Budget} {cfg : V} {H d s : Nat}
  {U : Pool} {w : List Nat} {J : List Key}

theorem pay_once (b : Budget) (worker : Code) (K : List Key) (t : Nat) :
    ∃ L : List Key, L.length ≤ K.length * t ∧
      ∀ x, (outerBody worker,x) ∈ K →
        Work b (outerBody worker) worker x (.num 0) t →
        Wire ⟨b.cap,L++b.shared⟩ (outerBody worker) worker x (.num 0) := by
  induction K with
  | nil => exact ⟨[],Nat.zero_le _,fun _ e => False.elim (List.not_mem_nil e)⟩
  | cons k K ih =>
    obtain ⟨L,len,all⟩ := ih
    by_cases yes : Work b (outerBody worker) worker k.2 (.num 0) t
    · obtain ⟨J,j,run⟩ := yes.share
      refine ⟨J++L,by rw [List.length_append,List.length_cons,Nat.succ_mul]; omega,?_⟩
      intro x mark act
      rcases List.mem_cons.mp mark with e|e
      · subst k
        exact run.change rfl (by simp only [List.mem_append]; grind)
      · exact (all x e act).change rfl (by simp only [List.mem_append]; grind)
    · refine ⟨L,by rw [List.length_cons,Nat.succ_mul]; omega,?_⟩
      intro x mark act
      rcases List.mem_cons.mp mark with e|e
      · subst k; exact False.elim (yes act)
      · exact all _ e act

theorem outer_work (fund : OuterKeys J worker cfg H w s d) (inc : J ⊆ b.shared)
    (src : Ready H U w s d)
    (visit : ∀ i j, Ready H U w i j →
      (outerBody worker,.pair cfg (index H w i j)) ∈ J →
      Wire b (outerBody worker) worker (.pair cfg (index H w i j)) (.num 0)) (p : Code) :
    Wire b p (outerCode worker) (.pair cfg (index H w s d)) (.num 0) := by
  induction d generalizing s with
  | zero =>
    have run := visit _ _ src fund.root
    have a := Work.same b (outerBody worker) (.pair cfg (index H w s 0))
    apply Work.free _ (inc fund.root)
    exact (run.fork (a.R.R.atom Work.zero)).seq Work.zero
  | succ d ih =>
    have run := visit _ _ src fund.root
    have a := Work.same b (outerBody worker) (.pair cfg (index H w s (d+1)))
    have l := (a.L.fork a.R.R.L).use (ih fund.2.1 src.2.1).again
    have r := (a.L.fork a.R.R.R).use (ih fund.2.2 src.2.2).again
    apply Work.free _ (inc fund.root)
    exact (run.fork (a.R.R.node (l.fork r))).seq Work.zero

theorem cached_children (run : Cached b arg (outerCode worker) (.pair cfg (index H w s (d+1)))) :
    Cached b arg (outerCode worker) (.pair cfg (index H w s d)) ∧
    Cached b arg (outerCode worker) (.pair cfg (index H w (s+width d) d)) := by
  have e := Work.same b (outerBody worker) (.pair cfg (index H w s (d+1)))
  have t := (run.body.before.fork.2.node e.R.R).fork
  exact ⟨(t.1.after (e.L.fork e.R.R.L)).unroll,(t.2.after (e.L.fork e.R.R.R)).unroll⟩

end RangeLIS

/-! Loop i from m−1 to zero with a fixed environment. -/

namespace RangeLIS
open Code

def eachBody (worker : Code) : Code :=
  let prev := arg.L.fork (arg.R.minus (lit 1))
  .test arg.R (prev.seq ((worker.fork .again).seq (lit 0))) (lit 0)

def eachCode (worker : Code) : Code := .fn (eachBody worker)

variable {b : Budget} {worker p : Code} {m d : Nat} {cfg : V}

theorem each_work (hp : 1 ≤ b.cap)
    (run : ∀ i, i < m → ∃ y, Work b (eachBody worker) worker (.pair cfg (.num i)) y d)
    (p : Code) :
    Work b p (eachCode worker) (.pair cfg (.num m)) (.num 0) (m*(d+1)+1) := by
  induction m with
  | zero =>
    have a := Work.same b (eachBody worker) (.pair cfg (.num 0))
    rw [Nat.zero_mul]
    exact Work.enter (a.R.iszero Work.zero)
  | succ m ih =>
    have a := Work.same b (eachBody worker) (.pair cfg (.num (m+1)))
    have prev := a.L.fork (a.R.minus (Work.lit hp))
    obtain ⟨y,w⟩ := run m (Nat.lt_succ_self _)
    have t := (ih fun i hi => run i (by omega)).again
    apply Work.enter
    apply a.R.nz (by omega)
    exact (prev.use ((w.fork t).seq Work.zero)).weaken (by rw [Nat.succ_mul]; omega)

theorem cached_each (hp : 1 ≤ b.cap)
    (run : Cached b p (eachCode worker) (.pair cfg (.num m))) :
    ∀ i, i < m → Cached b (eachBody worker) worker (.pair cfg (.num i)) := by
  induction m generalizing p with
  | zero => intro i hi; omega
  | succ m ih =>
    have a := Work.same b (eachBody worker) (.pair cfg (.num (m+1)))
    have prev := a.L.fork (a.R.minus (Work.lit hp))
    have t := ((run.body.yes a.R (Nat.succ_ne_zero _)).after prev).before.fork
    intro i hi
    by_cases eq : i = m
    · subst i; exact t.1
    · exact ih t.2.unroll i (by omega)

end RangeLIS

/-! A complete sweep over all suffixes ending at one cut. -/

namespace RangeLIS
open Code

def scanStep (worker : Code) : Code :=
  let w := arg.L.R
  let l := w.R.L.plus arg.R
  let x := (w.L.fork (l.fork w.R.R)).seq windowCode
  (arg.L.L.fork x).seq (outerCode worker)

def scanCode (worker : Code) : Code :=
  let n := (arg.R.R.R.minus arg.R.R.L).plus (lit 1)
  (arg.fork n).seq (eachCode (scanStep worker))

def suffixVisitCost (H d t : Nat) := (d+1)*((H+1)*t+(H+2))+1

variable {H l r t : Nat} {A : List Nat} {cfg v : V} {worker p : Code}
  {b c : Budget} {U W : Pool}

theorem scan_work (hp : r+1 ≤ b.cap) (lr : l ≤ r) (rr : r ≤ A.length)
    (src : History b H A v l r U)
    (visit : ∀ i, l ≤ i → i ≤ r → ∀ s d, Ready H U (part A i r) s d →
      Work b (outerBody worker) worker (.pair cfg (index H (part A i r) s d)) (.num 0) t) (p : Code) :
    Work b p (scanCode worker) (.pair cfg (windowArgs H v l r)) (.num 0) (suffixVisitCost H (r-l) t) := by
  obtain ⟨J,size,keys⟩ := outer_keys worker cfg H lr rr
  obtain ⟨K,k,paid⟩ := pay_once b worker J t
  let c : Budget := ⟨b.cap,J++(K++b.shared)⟩
  have sub : b.shared ⊆ c.shared :=
    List.Subset.trans (List.subset_append_right ..) (List.subset_append_right ..)
  have hr := src.more (b' := c) rfl sub
  let x := V.pair cfg (windowArgs H v l r)
  have a := Work.same c p x
  have one : 1 ≤ c.cap := by change 1 ≤ b.cap; omega
  have n := (a.R.R.R.minus a.R.R.L).plus (Work.lit one)
    (show r-l+1 ≤ c.cap by change r-l+1 ≤ b.cap; omega)
  have loop : Work c p (eachCode (scanStep worker)) (.pair x (.num (r-l+1))) (.num 0)
      ((r-l+1)*(0+1)+1) := by
    apply each_work one
    intro i hi
    have z := Work.same c (eachBody (scanStep worker)) (.pair x (.num i))
    obtain ⟨ready,w⟩ := hr (l+i) (by omega) (by omega)
    have fund := keys (l+i) (by omega) (by omega)
    have call := outer_work (b := c) fund (List.subset_append_left ..) ready (fun s d h mark =>
      (paid _ mark (visit _ (by omega) (by omega) s d h)).change rfl
        (fun _ u => List.subset_append_right _ _ u)) (eachBody (scanStep worker))
    have add := z.L.R.R.L.plus z.R (show l+i ≤ c.cap by change l+i ≤ b.cap; omega)
    have node := (z.L.R.L.fork (add.fork z.L.R.R.R)).use w.reframe
    exact ⟨_,(z.L.L.fork node).use call⟩
  apply (Work.pay (b := b) K (Work.pay (b := ⟨b.cap,K++b.shared⟩) J ((a.fork n).use loop))).weaken
  have := Nat.mul_le_mul_right t size
  rw [suffixVisitCost,Nat.mul_add (r-l+1) _ (H+2),Nat.mul_succ (r-l+1) (H+1),←Nat.mul_assoc]
  omega

theorem cached_scan (hp : r+1 ≤ b.cap) (eq : b.cap = c.cap)
    (src : History c H A v l r U)
    (run : Cached b p (scanCode worker) (.pair cfg (windowArgs H v l r)))
    (i : Nat) (lo : l ≤ i) (up : i ≤ r) :
    Wire b arg windowCode (windowArgs H v i r) (index H (part A i r) 0 H) ∧
    Cached b arg (outerCode worker) (.pair cfg (index H (part A i r) 0 H)) := by
  let x := V.pair cfg (windowArgs H v l r)
  have a := Work.same b p x
  have one : 1 ≤ b.cap := by omega
  have n := (a.R.R.R.minus a.R.R.L).plus (Work.lit one) (show r-l+1 ≤ b.cap by omega)
  obtain ⟨_,w⟩ := src i lo up
  have e := cached_each one (run.after (a.fork n)) (i-l) (by omega)
  have z := Work.same b (eachBody (scanStep worker)) (.pair x (.num (i-l)))
  have add := (z.L.R.R.L.plus z.R (show l+(i-l) ≤ b.cap by omega)).out
    (congrArg V.num (show l+(i-l) = i by omega))
  have pred := z.L.R.L.fork (add.fork z.L.R.R.R)
  have cached := (e.before.fork.2.after pred).result w.reframe eq
  obtain ⟨y,c⟩ := e.after (z.L.L.fork (pred.use cached))
  exact ⟨cached.reframe,y,c.reframe⟩

end RangeLIS

/-! Retaining the suffix roots actually reached by the longest sweep. -/

namespace RangeLIS
open Code

variable {H d i t l r : Nat} {b c : Budget} {g : Curve} {A : List Nat}
  {v : V} {p q f : Code} {U : Pool}

theorem Cached.frame (h : Cached b p (.fn f) v) (q : Code) : Cached b q (.fn f) v := by
  obtain ⟨y,r⟩ := h
  exact ⟨y,r.reframe⟩

theorem Cached.ge {x y : Nat} {r t : Code} (h : Cached b f (.test (p.less q) r t) v)
    (a : Wire b f p v (.num x)) (c : Wire b f q v (.num y)) (le : y ≤ x) :
    Cached b f t v := by
  apply h.no ((a.fork c).seq (Work.op .lt))
  change (if x < y then 1 else 0) = 0
  rw [ite_eq_right (by omega)]

theorem Cached.lt {x : V} {t u : Code} (h : Cached b f (.test (p.less q) t u) x)
    (a : Wire b f p x (.num l)) (d : Wire b f q x (.num r)) (le : l < r) :
    Cached b f t x := by
  apply h.yes ((a.fork d).seq (Work.op .lt))
  change (if l < r then 1 else 0) ≠ 0
  rw [ite_eq_left le]
  decide

theorem primed_history (hp : r ≤ b.cap) (eq : b.cap = c.cap)
    (src : History c H A v l r U) (run : Cached b p windowCode (windowArgs H v l r)) :
    History b H A v l r U := by
  intro i lo hi
  refine ⟨(src _ lo hi).1,?_⟩
  suffices Cached b arg windowCode (windowArgs H v i r) from this.result (src _ lo hi).2 eq
  clear src
  induction lo with
  | refl => exact run.frame _
  | @step i lo ih =>
    have a := Work.same b windowBody (windowArgs H v i r)
    have t := ((ih (by omega)).body.lt a.R.L a.R.R hi).before.fork.1
    have add := a.R.L.plus (Work.lit (by omega : 1 ≤ b.cap)) (show i+1 ≤ b.cap by omega)
    exact (t.after (a.L.fork (add.fork a.R.R))).unroll

end RangeLIS

/-! Charge each group construction to the distinct outer inputs of
a cut. Recover the calls reached from any given suffix version. -/

namespace RangeLIS
open Code

variable {H t d s r l : Nat} {k : Gear} {v a : V} {S : Strip} {w A : List Nat}
  {base b : Budget} {p q f : Code} {U : Pool}

def Loaded (b : Budget) (H : Nat) (k : Gear) (S : Strip) (v : V)
    (w : List Nat) (s d : Nat) :=
  Cached b arg (outerCode workerCode) (.pair (settings H k S v) (index H w s d))

def Explored (b : Budget) (H : Nat) (k : Gear) (S : Strip) (v : V)
    (w : List Nat) (s d r t : Nat) :=
  Cached b arg fanCode (fanArgs (shelf H k.inner S v) H w s d r t)

theorem env_plain (w : List Nat) (s : Nat) : env w s s = fun _ => 0 :=
  funext (env_empty w (Nat.le_refl _))

theorem start_fan (H : Nat) (k : Gear) (S : Strip) (v : V) (w : List Nat) (s d : Nat)
    (b : Budget) (p : Code) :
    Wire b p ((arg.L.R.fork arg.L.L).fork (arg.R.fork arg.L.R.R.R.L.L.R.R))
      (.pair (settings H k S v) (index H w s d))
      (fanArgs (shelf H k.inner S v) H w s d (s+width d) k.span) := by
  have e := Work.same b p (.pair (settings H k S v) (index H w s d))
  rw [fanArgs,env_plain]
  exact (e.L.R.fork e.L.L).fork (e.R.fork e.L.R.R.R.L.L.R.R)

theorem Loaded.start (cfg : Loaded b H k S v w s d) :
    Explored b H k S v w s d (s+width d) k.span :=
  (cfg.body.before.fork.1.after (start_fan ..)).frame _

theorem Loaded.parts (cfg : Loaded b H k S v w s (d+1)) :
    Loaded b H k S v w s d ∧ Loaded b H k S v w (s+width d) d :=
  cached_children cfg

theorem stock_work (data : Supplied base H S v) (size : A.length ≤ width H)
    (gear : GroupSize H k.inner) (eq : base.cap = b.cap) (avail : base.shared ⊆ b.shared)
    (all : Provisioned base b H k.inner S v U)
    (lr : l ≤ r) (rr : r ≤ A.length) (src : History b H A a l r U) (p : Code) :
    Work b p (scanCode workerCode) (.pair (settings H k S v) (windowArgs H a l r))
      (.num 0) (suffixVisitCost H (r-l) (fanCost H k.inner k.span)) := by
  have := data.capacity
  apply scan_work (by omega) lr rr src _ p
  intro i _ _ s d tree
  have old : Held U H 0 (env (part A i r) (s+width d) (s+width d)) := by
    rw [env_plain]
    exact Held.constant ..
  exact (start_fan ..).use (fan_work data gear eq all avail
    (Nat.le_trans (part_sub A i r).length_le size) (Nat.le_refl _) old tree k.span _)

theorem Held.finite (H s : Nat) (f : Curve) : ∃ U : Pool, Held U H s f := by
  induction H generalizing s with
  | zero => exact ⟨[lab 0 s f],.leaf (fun _ => List.mem_cons_self ..)⟩
  | succ H ih =>
    obtain ⟨U,a⟩ := ih s
    obtain ⟨V,b⟩ := ih (s+width H)
    exact ⟨_,(a.mono (List.subset_append_left U V)).linked
      (b.mono (List.subset_append_right ..))⟩

theorem append_summary (len : w.length ≤ b.cap) (lo : s ≤ t) (hi : t ≤ r) (p : Code) :
    Work b p combineCode (.pair (tab H 0 (env w s t)) (tab H 0 (env w t r)))
      (tab H 0 (env w s r)) (H+1) := by
  obtain ⟨U,a⟩ := Held.finite H 0 (env w s t)
  obtain ⟨V,c⟩ := Held.finite H 0 (env w t r)
  exact (combine_work len lo hi (a.mono (List.subset_append_left U V))
    (c.mono (List.subset_append_right ..)) p).1

theorem Cached.atom {x : V} {i : Nat} {u : Code}
    (h : Cached b f (.test p.tag q u) x) (z : Wire b f p x (.num i)) :
    Cached b f u x :=
  h.no (z.seq (Work.op .isPair)) rfl

def Shelved (b : Budget) (H : Nat) (k : Gear) (S : Strip) (v : V) (f : Curve) :=
  Cached b fanBody shelve (.pair (shelf H k.inner S v) (tab H 0 f))

theorem Shelved.read {g : Curve} (hot : Shelved b H k S v g) (data : Supplied b H S v)
    (gear : GroupSize H k.inner) (hf : Up g) (ok : g (width H) ≤ width H) (p : Code) :
    ∃ T, Compiled S H k.inner g H 0 T ∧ Wire b p compileCode
      (compileArgs H k.inner S v H 0 g) T := by
  obtain ⟨U,u⟩ := Held.finite H 0 g
  obtain ⟨T,ready,run⟩ := compile_unpaid data gear u hf ok (Nat.le_refl _) (by omega) fanBody
  have e := Work.same b fanBody (.pair (shelf H k.inner S v) (tab H 0 g))
  have call := hot.after (((e.L.L.fork Work.zero).fork e.R).fork e.L.R)
  have q := call.result run rfl
  by_cases z : mass H 0 g = 0
  · exact ⟨T,ready,(compile_empty b p (.fn compileBody) z).out
      ((compile_empty b fanBody (.fn compileBody) z).unique q)⟩
  cases H with
  | zero => exact ⟨T,ready,(compile_unit b p _ _ _ _ _ _ _).out
      ((compile_unit b fanBody _ _ _ _ _ _ _).unique q)⟩
  | succ d =>
    have a := Work.same b fanBody (compileArgs (d+1) k.inner S v (d+1) 0 g)
    have c := ((call.yes a.L.R.L z).node a.L.R.R)
    obtain ⟨x,cx⟩ := c
    have eq := (use_compile cx z).unique q
    exact ⟨T,ready,use_compile (cx.reframe.out eq) z⟩

end RangeLIS

namespace RangeLIS
open Code

variable {H t d s r : Nat} {k : Gear} {v : V} {S : Strip} {w : List Nat} {b : Budget}

theorem Explored.leaf (hot : Explored b H k S v w s 0 r t)
    (len : w.length ≤ b.cap) (hi : s+width 0 ≤ r) :
    Shelved b H k S v (env w s r) := by
  have e := Work.same b fanBody (fanArgs (shelf H k.inner S v) H w s 0 r t)
  have z := (e.R.L.L.fork e.R.R).use (append_summary (H := H) len (Nat.le_add_right ..) hi fanBody)
  exact (hot.body.before.atom e.R.L.R).after (e.L.L.fork z)

theorem Explored.stop (hot : Explored b H k S v w s (d+1) r 0) :
    Shelved b H k S v (env w (s+width (d+1)) r) := by
  have e := Work.same b fanBody (fanArgs (shelf H k.inner S v) H w s (d+1) r 0)
  exact ((hot.body.before.node e.R.L.R).no e.L.R rfl).after (e.L.L.fork e.R.R)

theorem Explored.more (hot : Explored b H k S v w s (d+1) r (t+1))
    (len : w.length ≤ b.cap) (hi : s+width (d+1) ≤ r) (one : 1 ≤ b.cap) :
    Explored b H k S v w s d r t ∧ Explored b H k S v w (s+width d) d r t := by
  have e := Work.same b fanBody (fanArgs (shelf H k.inner S v) H w s (d+1) r (t+1))
  have pair := ((hot.body.before.node e.R.L.R).yes e.L.R (Nat.succ_ne_zero _)).fork
  have next := e.L.L.fork (e.L.R.minus (Work.lit one))
  have center : s+width d+width d=s+width (d+1) := by rw [width_next]; omega
  have acc := e.R.R.out (show (fanArgs (shelf H k.inner S v) H w s (d+1) r (t+1)).right.right =
      tab H 0 (env w (s+width d+width d) r) by rw [center]; rfl)
  have fresh := ((e.R.L.R.R.L.out (index_summary H w (s+width d) d)).fork acc).use
    (append_summary (H := H) len (Nat.le_add_right ..) (by omega) fanBody)
  exact ⟨(pair.1.after (next.fork (e.R.L.R.L.fork fresh))).unroll,
    (pair.2.after (next.fork (e.R.L.R.R.fork acc))).unroll⟩

end RangeLIS

/-! One vertical cut with its two histories and its table calls. -/

namespace RangeLIS
open Code

def fromRight (H : Nat) (A : List Nat) (X R : Nat) : Strip :=
  ⟨reflect (width H) A,A.length-R,A.length-X⟩

def cutData (H : Nat) (k : Gear) (A : List Nat) (F : V) (L X R : Nat) :=
  V.pair (settings H k (fromRight H A X R) (view H A.length F))
    (windowArgs H (view H 0 F) L X)

def primeCode := (Code.fork (scanCode workerCode) (arg.L.R.R.R.seq windowCode)).seq (lit 0)

def primeCost (H : Nat) (k : Gear) (D : Nat) :=
  histCost H D + histCost H D +
    (histCost H D * (tableSteps H k.inner + 1) + suffixVisitCost H D (fanCost H k.inner k.span))

structure Source (cap H : Nat) (k : Gear) (A : List Nat) (F : V) : Prop where
  capacity : width H + width H + width H + 1 ≤ cap
  valid : Bounded (width H) A
  order : A.length ≤ width H
  groups : GroupSize H k.inner
  jump : 0 < k.span
  array : Indexed H F A

def Primed (b : Budget) (H : Nat) (k : Gear) (A : List Nat) (F : V) (L X R : Nat) : Prop :=
  Supplied b H (fromRight H A X R) (view H A.length F) ∧
    ∀ i, L ≤ i → i ≤ X →
      Wire b arg windowCode (windowArgs H (view H 0 F) i X) (index H (part A i X) 0 H) ∧
      Loaded b H k (fromRight H A X R) (view H A.length F) (part A i X) 0 H

variable {b : Budget} {H D L X R : Nat} {k : Gear} {A : List Nat} {F : V} {p : Code}

theorem Source.prep_sides {E : Nat} (src : Source b.cap H k A F)
    (lx : L ≤ X) (xr : X ≤ R) (rr : R ≤ A.length)
    (ls : X-L ≤ D) (rs : R-X ≤ E) (p : Code) :
    Work b p primeCode (cutData H k A F L X R) (.num 0) (histCost H D + histCost H E +
      (histCost H D * (tableSteps H k.inner + 1) + suffixVisitCost H D (fanCost H k.inner k.span))) := by
  have cap : width H+1 ≤ b.cap := by have := src.capacity; omega
  obtain ⟨I,U,ic,uc,left⟩ := history cap src.array.forward src.valid src.order lx
    (Nat.le_trans xr rr)
  obtain ⟨J,W,jc,_,right⟩ := history cap src.array.backward src.valid.reflect
    (by simpa using src.order) (show A.length-R ≤ A.length-X by omega) (by simp)
  let Z := fromRight H A X R
  let v := view H A.length F
  let a : Budget := ⟨b.cap,(I++J)++b.shared⟩
  have lsub : I ⊆ a.shared := List.Subset.trans (List.subset_append_left _ _) (List.subset_append_left ..)
  have rsub : J ⊆ a.shared := List.Subset.trans (List.subset_append_right _ _) (List.subset_append_left ..)
  have ready : Supplied a H Z v :=
    ⟨src.capacity,show A.length-R ≤ A.length-X by omega,by
      change (reflect (width H) A).length ≤ width H; simpa using src.order,
      src.valid.reflect, W, right.more rfl rsub⟩
  obtain ⟨K,len,paid⟩ := reserve_labels a H k.inner Z v U
  let c : Budget := ⟨b.cap,K++a.shared⟩
  have extra : a.shared ⊆ c.shared := List.subset_append_right ..
  have shelved := stock_work (b := c) (k := k) ready src.order src.groups rfl extra paid lx
    (Nat.le_trans xr rr) (left.more rfl (List.Subset.trans lsub extra)) p
  have rightCall := ((right.more (b' := c) rfl (List.Subset.trans rsub extra))
    (A.length-R) (Nat.le_refl _) (Nat.sub_le_sub_left xr _)).2
  have q := Work.same c p (cutData H k A F L X R)
  have run : Work c p primeCode (cutData H k A F L X R) (.num 0) (suffixVisitCost H (X-L) (fanCost H k.inner k.span)) :=
    (shelved.fork (q.L.R.R.R.use rightCall.reframe)).seq Work.zero
  apply (Work.pay (b := b) (I++J) (Work.pay (b := a) K run)).weaken
  have i := histCost.mono H ls
  have j := histCost.mono H (show A.length-X-(A.length-R) ≤ E by omega)
  have u := Nat.mul_le_mul_right (tableSteps H k.inner+1) (Nat.le_trans uc i)
  have m := Nat.mul_le_mul_right ((H+1)*fanCost H k.inner k.span + (H+2)) (Nat.add_le_add_right ls 1)
  rw [List.length_append]
  unfold suffixVisitCost
  omega

theorem Source.prep (src : Source b.cap H k A F)
    (lx : L ≤ X) (xr : X ≤ R) (rr : R ≤ A.length)
    (ls : X-L ≤ D) (rs : R-X ≤ D) (p : Code) :
    Work b p primeCode (cutData H k A F L X R) (.num 0) (primeCost H k D) :=
  src.prep_sides lx xr rr ls rs p

theorem Source.primed (src : Source b.cap H k A F)
    (lx : L ≤ X) (xr : X ≤ R) (rr : R ≤ A.length)
    (run : Cached b p primeCode (cutData H k A F L X R)) : Primed b H k A F L X R := by
  have cap : width H+1 ≤ b.cap := by have := src.capacity; omega
  have size := src.order
  obtain ⟨I,U,_,_,left⟩ := history cap src.array.forward src.valid size lx
    (Nat.le_trans xr rr)
  obtain ⟨J,W,_,_,right⟩ := history cap src.array.backward src.valid.reflect
    (by simpa using size) (show A.length-R ≤ A.length-X by omega) (by simp)
  have both := run.before.fork
  have q := Work.same b p (cutData H k A F L X R)
  have hot := cached_scan (b := b) (c := ⟨b.cap,I⟩) (by omega) rfl left both.1
  have cold := both.2.after q.L.R.R.R
  have rev := primed_history (b := b) (c := ⟨b.cap,J⟩) (by omega) rfl right cold
  refine ⟨⟨src.capacity,show A.length-R ≤ A.length-X by omega,?_,src.valid.reflect,W,rev⟩,hot⟩
  change (reflect (width H) A).length ≤ width H
  simpa using size

end RangeLIS

/-!
Avoid constructing any fresh table at query time. Split the allowed
first values at the original floor into whole, already indexed groups.
Take the maximum of their individual answers. Every group also permits
the empty left chain. One full-band lookup per group suffices by decode_best.
-/

namespace RangeLIS
open Code

def contextV (H : Nat) (k : Gear) (S : Strip) (v : V) (x a c : Nat) :=
  V.pair (settings H k S v)
    (.pair (.pair (.num a) (.num c)) (.pair (.num x) (tab H 0 (S.right x (width H-c)))))

def evaluate : Code :=
  let f := arg.L
  let N := arg.R.L.R.L
  let span := N.fork (lit 0)
  let data := span.fork (f.fork (N.fork arg.R.R.R.R))
  let build := ((span.fork f).fork arg.R.L.R.R).seq compileCode
  let pos := (build.L.fork (arg.R.R.R.L.fork data)).seq consultCode
  let candidate := (data.fork pos).seq weightCode
  let base := (arg.R.R.R.R.fork ((N.minus arg.R.R.L.L).fork N)).seq readCode
  let y := N.minus arg.R.R.L.R
  (base.minus y).larger (candidate.minus (N.plus y))

def evaluateCost (H k : Nat) := price H k H + 4*(H+1)

def groupArgs (H : Nat) (w : List Nat) (s d a r t : Nat) (ctx : V) :=
  V.pair (index H w s d) (.pair (.pair (.num (a-s)) (.num (width d)))
    (.pair (.pair (.num t) (tab H 0 (env w (s+width d) r))) ctx))

def groupBody : Code :=
  let root := arg.L
  let u := arg.R.L.L
  let m := arg.R.L.R.quot (lit 2)
  let t := arg.R.R.L.L
  let old := arg.R.R.L.R
  let ctx := arg.R.R.R
  let zeros := ctx.L.R.R.R.L.L.R.R
  let grow := fun z : Code => (z.L.fork old).seq combineCode
  let walk := fun node h acc =>
    (Code.fork node ((Code.fork h m).fork (((t.minus (lit 1)).fork acc).fork ctx))).seq .again
  let left := walk root.R.L u (grow root.R.R)
  let right := walk root.R.R (u.minus m) old
  let reset := (root.fork (arg.R.L.fork ((ctx.L.L.fork zeros).fork ctx))).seq .again
  let answer := fun z : Code => (z.fork ctx).seq evaluate
  .test root.R.tag
    (.test t (.test (u.less m) left right) (reset.larger (answer old)))
    (answer (grow root))

def groupCode := Code.fn groupBody

def groupCost (H : Nat) (k : Gear) (d t : Nat) :=
  (d+1)*(H+2) + ((d+k.span-t)/k.span+1)*(evaluateCost H k.inner+1)

structure Prepared (b : Budget) (H : Nat) (k : Gear) (S : Strip) (v : V)
    (w : List Nat) (g : Curve) (x a c : Nat) : Prop where
  ready : Supplied b H S v
  group : GroupSize H k.inner
  jump : 0 < k.span
  size : w.length ≤ width H
  row : x < width H
  rhs : g = score (S.row x) (width H-c)
  segment : a < c
  top : c ≤ width H

variable {k : Gear} {H s d a c i j m r x : Nat} {S : Strip} {v : V}
  {g : Curve} {b : Budget} {w : List Nat}

theorem Best.unionEnv (u : Best a c (reward (width H) (env w a m) g) i)
    (z : Best a c (reward (width H) (env w m r) g) j) (am : a ≤ m) (mr : m ≤ r) :
    Best a c (reward (width H) (env w a r) g) (max i j) := by
  obtain ⟨⟨p,ap,pc,hp⟩,hi⟩ := u
  obtain ⟨⟨q,aq,qc,hq⟩,hj⟩ := z
  unfold reward at *
  constructor
  · rcases Nat.le_total i j with le|le
    · refine ⟨q,aq,qc,?_⟩
      have := hi q aq qc
      simp only [env_split w am mr]; omega
    · refine ⟨p,ap,pc,?_⟩
      have := hj p ap pc
      simp only [env_split w am mr]; omega
  · intro p lo up
    have := hi p lo up
    have := hj p lo up
    simp only [env_split w am mr]; omega

namespace Prepared
variable (h : Prepared b H k S v w g x a c)
include h

theorem one (floor : a ≤ s) (hot : Shelved b H k S v (env w s r)) (p : Code) :
    ∃ z, Best a c (reward (width H) (env w s r) g) z ∧
      Work b p evaluate (.pair (tab H 0 (env w s r)) (contextV H k S v x a c))
        (.num z) (evaluateCost H k.inner) := by
  let f := env w s r
  let y := width H-c
  let G := S.right x y
  have hf : Up f := env_up _ _ _
  have hg : Up G := padded_up _ _
  have short : f (width H) ≤ width H :=
    Nat.le_trans (env_le_score ..) (Nat.le_trans (score_length ..) h.size)
  have small : G (width H) ≤ width H := padded_le _ _ _
  have cap := h.ready.capacity
  have hp := h.ready.hp
  have fit : f (width H) + width H + G (width H) ≤ b.cap := by omega
  have endp : 0+width H ≤ width H := by omega
  obtain ⟨T,ok,run⟩ := hot.read h.ready h.group hf short p
  have J := judges hp hf hg fit (Nat.le_refl _) endp
  have call := ok.localSolver b x y _ h.row (Nat.sub_le ..) J ⟨rfl,hp⟩ p
  let i := leader (S.field (width H) f) 0 (0+width H) x y
  have best : Wins (priority (width H) f G) 0 (width H) i := by
    have a : Wins (priority (width H) f G) 0 (0+width H) i :=
      victor_ok _ (by have := width_pos H; omega)
    rwa [Nat.zero_add] at a
  have full := decode_best floor (Nat.le_of_lt h.segment) h.top best
  rw [←h.rhs] at full
  have eq : G 0 = 0 := padded_low _ (Nat.zero_le _)
  have z : f 0 = 0 := env_zero _ _ _
  have weight := weight_work hp hf hg fit (Nat.le_refl _) endp best.mem.1
    (by have := best.mem.2; omega) p
  rw [z,eq,Nat.add_zero,Nat.sub_zero] at weight
  have e := Work.same b p (.pair (tab H 0 (env w s r)) (contextV H k S v x a c))
  have span := e.R.L.R.L.fork Work.zero
  have data := span.fork (e.L.fork (e.R.L.R.L.fork e.R.R.R.R))
  have build := ((span.fork e.L).fork e.R.L.R.R).use run
  have pos := (build.L.fork (e.R.R.R.L.fork data)).use call
  have scoreAt := (data.fork pos).seq weight
  have base := (e.R.R.R.R.fork ((e.R.L.R.L.minus e.R.R.L.L).fork e.R.L.R.L)).use
    (read_work hp hg (by rw [Nat.zero_add]; omega : G (0+width H) ≤ b.cap) (Nat.sub_le (width H) a) p)
  rw [Nat.zero_add,eq,Nat.sub_zero] at base
  have yval := e.R.L.R.L.minus e.R.R.L.R
  have delta := e.R.L.R.L.plus yval (by omega)
  exact ⟨_,full,((base.subtract yval).best (scoreAt.subtract delta)).weaken
    (by unfold evaluateCost; omega)⟩

theorem groups {s d r t : Nat} (sa : s ≤ a) (hi : a < s+width d)
    (endp : s+width d ≤ r) (tree : Loaded b H k S v w s d)
    (hot : Explored b H k S v w s d r t) (p : Code) :
    ∃ z, Best a c (reward (width H) (env w a r) g) z ∧
      Work b p groupCode (groupArgs H w s d a r t (contextV H k S v x a c))
        (.num z) (groupCost H k d t) := by
  have len : w.length ≤ b.cap := by have := h.size; have := h.ready.capacity; omega
  have hp : 1 ≤ b.cap := by have := h.ready.hp; omega
  have jump := h.jump
  cases d with
  | zero =>
    have same : s = a := by rw [width_zero] at hi; omega
    subst s
    obtain ⟨z,best,run⟩ := h.one (Nat.le_refl _) (hot.leaf len endp) groupBody
    have e := Work.same b groupBody (groupArgs H w a 0 a r t (contextV H k S v x a c))
    have g' := ((e.L.L.out (index_summary H w a 0)).fork e.R.R.L.R).use
      (append_summary (H := H) len (Nat.le_add_right ..) endp groupBody)
    refine ⟨z,best,Work.weaken (Work.enter (t := H+1+evaluateCost H k.inner) ?_) ?_⟩
    · exact e.L.R.atom ((g'.fork e.R.R.R).seq run)
    · rw [groupCost,Nat.succ_mul (0:Nat),Nat.succ_mul, Nat.zero_mul]; omega
  | succ d =>
    cases t with
    | zero =>
      obtain ⟨z,best,run⟩ := groups sa hi (Nat.le_refl _) tree tree.start groupBody
      obtain ⟨j,other,query⟩ := h.one (Nat.le_of_lt hi) hot.stop groupBody
      have e := Work.same b groupBody (groupArgs H w s (d+1) a r 0 (contextV H k S v x a c))
      have ctx := e.R.R.R
      rw [groupArgs,env_plain] at run
      have reset := (e.L.fork (e.R.L.fork ((ctx.L.L.fork ctx.L.R.R.R.L.L.R.R).fork ctx))).use run.again
      have ans := (e.R.R.L.R.fork ctx).use query
      refine ⟨_,best.unionEnv other (Nat.le_of_lt hi) endp,Work.weaken (Work.enter
        (t := groupCost H k (d+1) k.span + evaluateCost H k.inner) ?_) ?_⟩
      · exact e.L.R.node (e.R.R.L.L.iszero (reset.best ans))
      · rw [groupCost,groupCost,Nat.add_sub_cancel,Nat.sub_zero,Nat.add_div_right _ jump,
          Nat.succ_mul ( (d+1)/k.span+1)]
        omega
    | succ t =>
      have e := Work.same b groupBody (groupArgs H w s (d+1) a r (t+1) (contextV H k S v x a c))
      have m := (e.R.L.R.quot (Work.lit h.ready.hp)).out (congrArg V.num (width_half d))
      have next := e.R.R.L.L.minus (Work.lit hp)
      have children := hot.more len endp hp
      have wh := width_next d
      have stop : s+width d+width d = s+width (d+1) := by omega
      have acc := e.R.R.L.R.out (show
          (groupArgs H w s (d+1) a r (t+1) (contextV H k S v x a c)).right.right.left.right =
          tab H 0 (env w (s+width d+width d) r) by rw [stop]; rfl)
      have price : groupCost H k (d+1) (t+1) = groupCost H k d t + (H+2) := by
        rw [groupCost,groupCost,Nat.succ_mul (d+1),show d+1+k.span-(t+1)=d+k.span-t by omega]
        omega
      by_cases before : a-s < width d
      · obtain ⟨z,best,run⟩ := groups sa (by omega) (by omega) tree.parts.1 children.1 groupBody
        have fresh := ((e.L.R.R.L.out (index_summary H w (s+width d) d)).fork acc).use
          (append_summary (H := H) len (Nat.le_add_right ..) (by omega) groupBody)
        have left := (e.L.R.L.fork ((e.R.L.L.fork m).fork ((next.fork fresh).fork e.R.R.R))).seq run.again
        refine ⟨_,best,Work.weaken (Work.enter (t := 0+(0+((0+(H+1))+0))+groupCost H k d t) ?_) ?_⟩
        · exact e.L.R.node (e.R.R.L.L.nz (Nat.succ_ne_zero _) (e.R.L.L.lt m before left))
        · omega
      · obtain ⟨z,best,run⟩ := groups (s := s+width d) (by omega) (by omega)
          (by omega) tree.parts.2 children.2 groupBody
        have rem := (e.R.L.L.minus m).out (congrArg V.num (show a-s-width d = a-(s+width d) by omega))
        have right := (e.L.R.R.fork ((rem.fork m).fork ((next.fork acc).fork e.R.R.R))).use run.again
        refine ⟨_,best,Work.weaken (Work.enter (t := groupCost H k d t) ?_) ?_⟩
        · exact e.L.R.node (e.R.R.L.L.nz (Nat.succ_ne_zero _) (e.R.L.L.ge m (by omega) right))
        · omega
termination_by 2*d + (if t=0 then 1 else 0)
decreasing_by all_goals split <;> omega

end Prepared
end RangeLIS

/-! A prepared cut handles arbitrary legal rectangles by reading one
right profile and testing whole groups in one left index version. -/

namespace RangeLIS
open Code

def boxPrep : Code :=
  let left := arg.L.R
  let strip := arg.L.L.R.R.R
  let N := arg.L.L.R.L
  let seed := arg.L.L.L.fork strip.L.L.R.R
  let n := strip.L.R.R.L
  let X := left.R.R
  let l := arg.R.L.L
  let r := arg.R.L.R
  let a := arg.R.R.L
  let c := arg.R.R.R
  let groups := (left.L.fork (l.fork X)).seq windowCode
  let g := ((strip.L.fork ((n.minus r).fork strip.R.R)).fork (N.minus c)).seq profileCode
  let ext := (g.fork (strip.L.L.L.fork (N.minus c))).seq extendFloorCode
  let data := arg.L.L.fork (arg.R.R.fork ((r.minus X).fork ext))
  groups.fork ((a.fork N).fork (seed.fork data))

def boxCode := boxPrep.seq groupCode

def boxCost (H : Nat) (k : Gear) := padCost H + groupCost H k H k.span

variable {k : Gear} {H l r a c L X R : Nat} {F : V} {b : Budget} {A : List Nat}

theorem at_cut_bound (src : Source b.cap H k A F) (ready : Primed b H k A F L X R)
    (lo : L ≤ l) (lx : l < X) (xr : X ≤ r) (hi : r ≤ R) (endp : R ≤ A.length)
    (ac : a < c) (top : c ≤ width H) (p : Code) :
    Work b p boxCode (.pair (cutData H k A F L X R) (bounds l r a c))
      (.num (box A l r a c)) (boxCost H k) := by
  obtain ⟨w,h⟩ := ready
  let S := fromRight H A X R
  let v := view H A.length F
  let f := score (part A l X) a
  let g := score (part (reflect (width H) A) (A.length-r) (A.length-X)) (width H-c)
  have size := src.order
  have cap : width H+1 ≤ b.cap := by have := src.capacity; omega
  obtain ⟨first,held⟩ := h l lo (Nat.le_of_lt lx)
  obtain ⟨W,h'⟩ := w.paid
  have hist : History b H (reflect (width H) A) v (A.length-R) (A.length-X) W := h'
  obtain ⟨last,_⟩ := hist.profile cap (by simpa using size) src.valid.reflect
    (Nat.sub_le_sub_left hi _) (Nat.sub_le_sub_left xr _) (Nat.sub_le (width H) c) p
  have eq : S.row (r-X) = part (reflect (width H) A) (A.length-r) (A.length-X) := by
    change part _ (max (A.length-R) (A.length-X-(r-X))) _ = _
    rw [show max (A.length-R) (A.length-X-(r-X)) = A.length-r by omega]
    rfl
  have groups : Prepared b H k S v (part A l X) g (r-X) a c :=
    ⟨w,src.groups,src.jump,Nat.le_trans (part_sub ..).length_le size,
      by omega,by rw [eq],ac,top⟩
  obtain ⟨z,best,run⟩ := groups.groups (Nat.zero_le a) (by omega) (Nat.le_refl _) held held.start p
  have joined : env (part A l X) a (width H) = f :=
    funext (env_score (fun i hi => (src.valid.part l X i hi).2) a)
  rw [Nat.zero_add,joined] at best
  have peak : Peak f g H 0 0 a c z := by
    have f0 : f 0 = 0 := cap_zero _ (Nat.zero_le _)
    have g0 : g 0 = 0 := cap_zero _ (Nat.zero_le _)
    unfold reward at best
    simpa only [Peak,Nat.zero_add,f0,g0,Nat.add_zero] using best
  have output := (peak.toSide rfl src.valid xr (by omega) (Nat.le_refl _) top).full
    (Nat.le_of_lt lx) xr (Nat.le_of_lt ac)
  rw [output,groupArgs,env_plain] at run
  have e := Work.same b p (.pair (cutData H k A F L X R) (bounds l r a c))
  have left := e.L.R
  have strip := e.L.L.R.R.R
  have n := strip.L.R.R.L
  have N := e.L.L.R.L
  have seed := e.L.L.L.fork strip.L.L.R.R
  have u := (left.L.fork (e.R.L.L.fork left.R.R)).use first.reframe
  have v' := ((strip.L.fork ((n.minus e.R.L.R).fork strip.R.R)).fork
    (N.minus e.R.R.R)).use last
  have paddedRight := build_padded (b := b) (part (reflect (width H) A) (A.length-r) (A.length-X))
    (Nat.sub_le (width H) c) (by omega) p
  have ext := (v'.fork (strip.L.L.L.fork (N.minus e.R.R.R))).seq paddedRight
  rw [←eq] at ext
  have data := e.L.L.fork (e.R.R.fork ((e.R.L.R.minus left.R.R).fork ext))
  have prep := u.fork ((e.R.R.L.fork N).fork (seed.fork data))
  exact (prep.seq run).weaken (by unfold boxCost padCost; omega)

end RangeLIS
