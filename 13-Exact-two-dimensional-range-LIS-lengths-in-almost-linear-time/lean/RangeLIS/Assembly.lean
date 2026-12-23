module

public import RangeLIS.Contests
public import RangeLIS.Shared

@[expose] public section

/-!
Compiling, paying for, and decoding all absolute labels and grouped profiles.
-/

/-! Traverse at most k levels of the already available record links.
Compute each interval in the contest of the entire parent node. -/

namespace RangeLIS
open Code

def weaveArgs (ctx : V) (N u d s : Nat) (C : V) :=
  V.pair (.pair ctx (.num N))
    (.pair (.num u) (.pair (.pair (.num (width d)) (.num s)) C))

def weaveBody : Code :=
  let w := arg.R.R.L.L
  let s := arg.R.R.L.R
  let m := w.quot (lit 2)
  let u := arg.R.L
  let c := arg.R.R.R
  let config := arg.L.fork (s.fork (s.plus w))
  let when := config.seq (epochCode pollCode)
  let tag := (when.fork config).seq stampCode
  let run := fun a r => (arg.L.fork ((u.minus (lit 1)).fork ((m.fork a).fork r))).seq .again
  let children := (run s c.R.L).fork (run (s.plus m) c.R.R)
  let finish := (lit 0).fork (tag.fork c.L)
  when.fork (.test u (.test c.R.tag (children.fork (lit 0)) finish) finish)

def weaveCode := Code.fn weaveBody

def branches (u : Nat) := 2*width u - 1

def recordCost (H r : Nat) := epochCost H r + (epochCost H r + stampCost H r)

def weaveCost (H r u : Nat) := branches u * (recordCost H r + 1)

theorem branches_next (u : Nat) : branches (u+1) = (branches u + branches u)+1 := by
  unfold branches
  rw [width_next]
  have := width_pos u
  omega

theorem weave_next (H r u : Nat) :
    weaveCost H r (u+1) = recordCost H r + (weaveCost H r u + weaveCost H r u) + 1 := by
  unfold weaveCost
  rw [branches_next,Nat.succ_mul,Nat.add_mul]
  omega

theorem weave_min (H r u : Nat) : recordCost H r + 1 ≤ weaveCost H r u := by
  apply Nat.le_mul_of_pos_left
  unfold branches
  have := width_pos u
  omega

variable {H r l e s d u t : Nat} {ctx C : V} {P : FieldOfScores} {G : RightField} {b : Budget}

theorem node_epoch (hp : 2 ≤ b.cap) (cap : width H ≤ b.cap)
    (h : Contest P l r) (pr : Probes b pollCode ctx P l r (width H) e)
    (limit : s+width d ≤ width H) (u : Nat) (C : V) :
    ∃ i j, Epoch P l r (width H) s (s+width d) i j ∧ j ≤ width H ∧
      Work b weaveBody ((arg.L.fork (arg.R.R.L.R.fork
        (arg.R.R.L.R.plus arg.R.R.L.L))).seq (epochCode pollCode))
        (weaveArgs ctx (width H) u d s C) (.pair (.num i) (.num j)) (epochCost H e) := by
  obtain ⟨i,j,m,bd,run⟩ := epoch_work hp cap h pr s (s+width d) weaveBody
  have a := Work.same b weaveBody (weaveArgs ctx (width H) u d s C)
  have w := a.R.R.L.R.plus a.R.R.L.L (Nat.le_trans limit cap)
  exact ⟨i,j,m,bd,(a.L.fork (a.R.R.L.R.fork w)).use run⟩

theorem weave_work (hp : 2 ≤ b.cap) (cap : width H ≤ b.cap)
    (h : Contest P l r) (pr : Probes b pollCode ctx P l r (width H) e)
    (stored : Produces b ctx P G l r H e)
    (data : Linked P G H t u d s C) (limit : s+width d ≤ width H) (p : Code) :
    ∃ T, Guide P G l r H t u s (s+width d) T ∧ Stitched P G l r H u d s C T ∧
      Work b p weaveCode (weaveArgs ctx (width H) u d s C) T (weaveCost H e u) := by
  induction data with
  | @tip u d s T data Sol stop =>
    obtain ⟨i,j,w,bd,act⟩ := node_epoch hp cap h pr limit u (.pair T data)
    have z := Work.same b weaveBody (weaveArgs ctx (width H) u d s (.pair T data))
    obtain ⟨W,win,captured,capture⟩ := stamp_work hp cap h pr stored w bd weaveBody
    have config := z.L.fork (z.R.R.L.R.fork (z.R.R.L.R.plus z.R.R.L.L (Nat.le_trans limit cap)))
    have tag := (act.fork config).seq capture
    have finish := Work.zero.fork (tag.fork z.R.R.R.L)
    have ac : s < s+width d := by have := width_pos d; omega
    refine ⟨_,.tip ac w win Sol,.tip stop w win captured,Work.weaken (Work.enter (act.fork (u := epochCost H e + stampCost H e) ?_))
      (weave_min ..)⟩
    by_cases pos : u = 0
    · exact (z.R.L.out (congrArg V.num pos)).iszero (finish.weaken (by omega))
    · have endp := z.R.R.R.R.out (stop.resolve_left pos)
      exact z.R.L.nz pos (endp.atom (finish.weaken (by omega)))
  | @pair u d s T A B _ _ il ir =>
    let C := V.pair T (.pair A B)
    obtain ⟨i,j,w,_,act⟩ := node_epoch hp cap h pr limit (u+1) C
    have z := Work.same b weaveBody (weaveArgs ctx (width H) (u+1) (d+1) s C)
    have wh := width_next d
    have := width_pos d
    obtain ⟨U,gu,su,lu⟩ := il (by omega)
    obtain ⟨V',gv,sv,rv⟩ := ir (by omega)
    have m := (z.R.R.L.L.quot (Work.lit hp)).out (congrArg V.num (width_half d))
    have dec := z.R.L.minus (Work.lit (by omega : 1 ≤ b.cap))
    have left := (z.L.fork (dec.fork ((m.fork z.R.R.L.R).fork z.R.R.R.R.L))).use lu.again
    have mid := z.R.R.L.R.plus m (by omega : s+width d ≤ b.cap)
    have right := (z.L.fork (dec.fork ((m.fork mid).fork z.R.R.R.R.R))).use rv.again
    rw [show s+width d+width d = s+width (d+1) by omega] at gv
    refine ⟨_,.fork (by omega) (by omega) w gu gv,.fork w su sv,?_⟩
    rw [weave_next]
    have paid := act.weaken (Nat.le_add_right (epochCost H e) (epochCost H e + stampCost H e))
    exact Work.enter (paid.fork (z.R.L.nz (Nat.succ_ne_zero _)
      (z.R.R.R.R.node ((left.fork right).fork Work.zero))))

end RangeLIS

/-! Code for compiling one left profile. Positive internal nodes use
both children and one group construction. Empty and singleton nodes
need no recursive call. -/

namespace RangeLIS
open Code

def simpleCode := arg.L.L.R.fork (lit 0)

def unlessSimple (u : Code) :=
  Code.test arg.L.R.L (.test arg.L.R.R.tag u simpleCode) simpleCode

def compilePrefix : Code :=
  let s := arg.L.L.R
  let m := arg.L.L.L.quot (lit 2)
  let t := arg.L.R
  let call := fun a v => (((m.fork a).fork v).fork arg.R).seq (unlessSimple .again)
  ((call s t.R.L).fork (call (s.plus m) t.R.R)).fork arg

def compileSuffix : Code :=
  let cfg := arg.R
  let ctx := cfg.fork (arg.L.L.L.fork arg.L.R.L)
  let N := cfg.R.R.L.L.R.L
  let shell := (lit 0).fork arg.L
  let length := (cfg.R.L.fork cfg.L.L.L).seq strideCode
  let tree := ((ctx.fork N).fork (length.fork (cfg.L.L.fork shell))).seq weaveCode
  (cfg.L.L.R.fork tree).fork arg.L

def compileBody := compilePrefix.seq compileSuffix
def compileCode := unlessSimple (.fn compileBody)

def tableAt (H k d : Nat) := weaveCost H (pollCost H (price H k d)) (stride k d)

def tableMax (H k : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => max (tableMax H k d) (tableAt H k (d+1))

def tableSteps (H k : Nat) := 2*(H+2) + tableMax H k H

theorem table_max {d h : Nat} (H k : Nat) (le : d+1 ≤ h) : tableAt H k (d+1) ≤ tableMax H k h := by
  induction h with
  | zero => omega
  | succ h ih =>
    rw [tableMax]
    rcases Nat.lt_or_eq_of_le le with lt|eq
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left ..)
    · rw [eq]; exact Nat.le_max_right ..

variable {H k d s : Nat} {S : Strip} {v A B : V} {f : Curve} {b : Budget} {p q : Code}

theorem compile_merge (w : Supplied b H S v) (g : GroupSize H k)
    (hf : Up f) (bound : f (width H) ≤ width H)
    (dim : d+1 ≤ H) (top : s+width (d+1) ≤ width H)
    (left : Compiled S H k f d s A) (right : Compiled S H k f d (s+width d) B) :
    ∃ T, Compiled S H k f (d+1) s T ∧
      Work b compileBody compileSuffix
        (.pair (.pair A B) (compileArgs H k S v (d+1) s f)) T (tableSteps H k) := by
  have hc := w.capacity
  have wh := width_pos (d+1)
  have h := S.contest (width H) f (by omega : s < s+width (d+1))
  have step := price_mono H k (by omega : d ≤ d+1)
  have pr := poll_work w hf bound dim top (left.localSolver.raise step) (right.localSolver.raise step) k
  have fits := Nat.le_trans (Nat.mul_le_mul_left 2 dim) g.covers
  obtain ⟨T,tree,stitch,run⟩ := weave_work w.hp (by omega) h pr
    (produces w pr) (linked_root g.pos fits left right) top compileBody
  have ok := (tree.solves h (S.oriented f (by omega) top) (lower_pos ..)).raise (price_limit g.bound (d+1))
  have e := Work.same b compileBody (.pair (.pair A B) (compileArgs H k S v (d+1) s f))
  have ctx := e.R.fork (e.L.L.L.fork e.L.R.L)
  have size := (e.R.R.L.fork e.R.L.L.L).use (stride_work w.hp (by omega) dim g.bound compileBody)
  have args := (ctx.fork e.R.R.R.L.L.R.L).fork (size.fork (e.R.L.L.fork (Work.zero.fork e.L)))
  have bill := table_max H k dim
  unfold tableAt at bill
  exact ⟨_,.pair ok stitch left right,((e.R.L.L.R.fork (args.seq run)).fork e.L).weaken (by unfold tableSteps; omega)⟩

theorem compile_children (two : 2 ≤ b.cap) (cap : width H ≤ b.cap) (top : s+width (d+1) ≤ width H)
    (left : Wire b compileBody (unlessSimple .again) (compileArgs H k S v d s f) A)
    (right : Wire b compileBody (unlessSimple .again) (compileArgs H k S v d (s+width d) f) B) :
    Wire b compileBody compilePrefix (compileArgs H k S v (d+1) s f)
      (.pair (.pair A B) (compileArgs H k S v (d+1) s f)) := by
  have a := Work.same b compileBody (compileArgs H k S v (d+1) s f)
  have tree : Wire _ _ arg.L.R (compileArgs H k S v (d+1) s f) (tab (d+1) s f) := a.L.R
  have m := (a.L.L.L.quot (Work.lit two)).out (congrArg V.num (width_half d))
  have mid := a.L.L.R.plus m (by rw [width_next] at top; omega : s+width d ≤ b.cap)
  have x := (((m.fork a.L.L.R).fork tree.tabFirst).fork a.R).use left
  have y := (((m.fork mid).fork tree.tabSecond).fork a.R).use right
  exact (x.fork y).fork a

theorem use_compile (w : Wire b p q (compileArgs H k S v (d+1) s f) A)
    (pos : mass (d+1) s f ≠ 0) :
    Wire b p (unlessSimple q) (compileArgs H k S v (d+1) s f) A := by
  have a := Work.same b p (compileArgs H k S v (d+1) s f)
  exact a.L.R.L.nz pos (a.L.R.R.node w)

theorem compile_empty (b : Budget) (p q : Code) (z : mass d s f = 0) :
    Wire b p (unlessSimple q) (compileArgs H k S v d s f) (trivialV s) := by
  have a := Work.same b p (compileArgs H k S v d s f)
  have val := (a.L.R.L.out (tab_mass ..)).out (congrArg V.num z)
  exact val.iszero (a.L.L.R.fork Work.zero)

theorem compile_unit (b : Budget) (p q : Code) (H k : Nat) (S : Strip)
    (v : V) (s : Nat) (f : Curve) :
    Wire b p (unlessSimple q) (compileArgs H k S v 0 s f) (trivialV s) := by
  by_cases z : mass 0 s f = 0
  · exact compile_empty b p q z
  have a := Work.same b p (compileArgs H k S v 0 s f)
  exact a.L.R.L.nz z (a.L.R.R.atom (a.L.L.R.fork Work.zero))

end RangeLIS

/-!
Pay for all table constructions in a pool. For one positive label, the
first stage incurs only recursive calls. It has a unique result even when
different traces use different sets of keys. The second stage therefore
has a single input, and can charge the right history to a base budget.
-/

namespace RangeLIS
open Code

def Reserved (base b : Budget) (x : V) (t : Nat) : Prop :=
  ∀ c : Budget, b.cap = c.cap → b.shared ⊆ c.shared → ∀ y z,
    Wire c compileBody compilePrefix x y →
    Work base compileBody compileSuffix y z t →
    ∀ p, Wire c p (.fn compileBody) x z

def labelArgs (H k : Nat) (S : Strip) (v : V) (u : Label) :=
  V.pair (.pair (.pair (.num (width u.height)) (.num u.pos)) u.value)
    (.pair (.num k) (stripV H S v))

def Provisioned (base b : Budget) (H k : Nat) (S : Strip) (v : V) (U : Pool) :=
  ∀ u ∈ U, 0 < u.height → Reserved base b (labelArgs H k S v u) (tableSteps H k)

variable {a b c : Budget} {v x y z : V} {H k t : Nat} {U W : Pool} {S : Strip}

theorem Reserved.more (h : Reserved a b x t)
    (eq : b.cap = c.cap) (sub : b.shared ⊆ c.shared) : Reserved a c x t :=
  fun _ e s => h _ (eq.trans e) (List.Subset.trans sub s)

theorem Provisioned.more (h : Provisioned a b H k S v U)
    (eq : b.cap = c.cap) (sub : b.shared ⊆ c.shared) : Provisioned a c H k S v U :=
  fun u hu p => (h u hu p).more eq sub

theorem Provisioned.join (h : Provisioned a b H k S v U) (j : Provisioned a b H k S v W) :
    Provisioned a b H k S v (U++W) := by
  intro u hu
  exact (List.mem_append.mp hu).elim (h u) (j u)

theorem reserve_one (a : Budget) (x : V) (t : Nat) :
    ∃ K : List Key, K.length ≤ t+1 ∧ Reserved a ⟨a.cap,K++a.shared⟩ x t := by
  by_cases h : ∃ (b : Budget) (y z : V), a.cap = b.cap ∧
      Wire b compileBody compilePrefix x y ∧ Work a compileBody compileSuffix y z t
  · obtain ⟨b,y,z,eq,fst,last⟩ := h
    obtain ⟨K,len,w⟩ := last.share
    refine ⟨(compileBody,x)::K,Nat.succ_le_succ len,?_⟩
    intro c e sub u d one two p
    have same : y = u :=
      fst.unique (one.change (c := ⟨b.cap,c.shared⟩) (e.symm.trans eq) (fun _ m => m))
    subst u
    have same := last.unique two
    subst d
    have z : Wire c compileBody compileSuffix y z :=
      w.change e (fun _ m => sub (List.mem_cons_of_mem _ m))
    exact (one.seq z).free (sub (List.mem_cons_self ..))
  · refine ⟨[],Nat.zero_le _,?_⟩
    intro c e _ u d one two
    exact False.elim (h ⟨c,u,d,e,one,two⟩)

theorem reserve_labels (a : Budget) (H k : Nat) (S : Strip) (v : V) (U : Pool) :
    ∃ K : List Key, K.length ≤ U.length * (tableSteps H k + 1) ∧
      Provisioned a ⟨a.cap,K++a.shared⟩ H k S v U := by
  induction U with
  | nil => exact ⟨[],Nat.zero_le _,by simp [Provisioned]⟩
  | cons u U ih =>
    obtain ⟨K,len,h⟩ := ih
    obtain ⟨J,j,ok⟩ := reserve_one a (labelArgs H k S v u) (tableSteps H k)
    refine ⟨J++K,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul]; omega
    intro x hx pos
    rcases List.mem_cons.mp hx with rfl|m
    · exact ok.more rfl (by intro j m; simp only [List.mem_append] at *; grind)
    · exact (h x m pos).more rfl (by intro j m; simp only [List.mem_append] at *; grind)

end RangeLIS

namespace RangeLIS
open Code

variable {a b : Budget} {H k s d : Nat} {S : Strip} {v : V} {f : Curve} {U : Pool}

theorem compile_work (w : Supplied a H S v) (g : GroupSize H k) (eq : a.cap = b.cap)
    (all : Provisioned a b H k S v U) (pool : Held U d s f)
    (hf : Up f) (bound : f (width H) ≤ width H)
    (dim : d ≤ H) (top : s+width d ≤ width H) (p q : Code) (calls : Calls p q compileBody) :
    ∃ T, Compiled S H k f d s T ∧
      Wire b p (unlessSimple q) (compileArgs H k S v d s f) T := by
  induction d generalizing s p q with
  | zero =>
    exact ⟨_,.direct (S.single f (Nat.le_refl _)),compile_unit ..⟩
  | succ d ih =>
    by_cases z : mass (d+1) s f = 0
    · exact ⟨_,.direct (S.zero hf z (Nat.le_refl _)),compile_empty _ _ _ z⟩
    have wh := width_next d
    obtain ⟨A,left,l⟩ := ih pool.left (by omega) (by omega) _ _ .repeat
    obtain ⟨B,right,r⟩ := ih pool.right (by omega) (by omega) _ _ .repeat
    have both := compile_children (b := b) (by rw [←eq]; exact w.hp)
      (by rw [←eq]; have := w.capacity; omega) top l r
    obtain ⟨T,valid,run⟩ := compile_merge w g hf bound dim top left right
    have paid := all _ (pool.root z) (Nat.succ_pos d) b rfl (List.Subset.refl _) _ _ both run arg
    refine ⟨T,valid,use_compile ?_ z⟩
    cases calls with
    | enter => exact paid.reframe
    | «repeat» => exact paid.again

theorem compile_unpaid (w : Supplied a H S v) (g : GroupSize H k) (pool : Held U d s f)
    (hf : Up f) (bound : f (width H) ≤ width H)
    (dim : d ≤ H) (top : s+width d ≤ width H) (p : Code) :
    ∃ T, Compiled S H k f d s T ∧
      Work a p compileCode (compileArgs H k S v d s f) T (U.length * (tableSteps H k + 1)) := by
  obtain ⟨K,len,paid⟩ := reserve_labels a H k S v U
  obtain ⟨T,valid,run⟩ := compile_work (b := ⟨a.cap,K++a.shared⟩) w g rfl paid pool hf bound dim top p _ (.enter _)
  exact ⟨T,valid,(Work.pay (b := a) K run).weaken (by omega)⟩

end RangeLIS

/-!
Decode a full-band answer. Position i represents the split after
value i+1. Every nonempty left score is attained at an earlier or
equal positive jump. The right-only chain uses a separate baseline.
-/

namespace RangeLIS
open Code

variable {N H k d s x a c r i j : Nat} {f : Curve}
  {u w : List Nat} {S : Strip} {v : V} {U : Pool} {b : Budget}

theorem env_flat (w : List Nat) (le : a ≤ s) (r : Nat) : env w s r a = 0 := by
  have := env_le_score w s r a
  rw [cap_zero w le] at this
  omega

theorem env_one (w : List Nat) (s r i : Nat) :
    env w s r (i+1) ≤ env w s r i + 1 := by
  induction w with
  | nil => simp only [env]; omega
  | cons x w ih =>
    have h : start x w (i+1) ≤ start x w i + 1 := by
      have := cap_one w x i
      unfold start
      by_cases xg : i+1 ≤ x
      · rw [cap_zero w xg]
        split <;> omega
      · split <;> split <;> omega
    simp only [env]
    split <;> omega

theorem env_slope (w : List Nat) (s r : Nat) (le : i ≤ j) :
    env w s r j + i ≤ env w s r i + j := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    change env w s r (j+1) + i ≤ _
    have := env_one w s r j
    omega

theorem earlier_jump (hf : Up f) (z : f 0 = 0) (p : 0 < f i) :
    ∃ j, j < i ∧ f j < f (j+1) ∧ f (j+1) = f i := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.lt_or_eq_of_le (hf i (i+1) (by omega)) with lt|eq
    · exact ⟨i,by omega,lt,rfl⟩
    · change 0 < f (i+1) at p
      obtain ⟨j,h,q,e⟩ := ih (by omega)
      exact ⟨j,by omega,q,e.trans eq⟩

/-- A score outside the legal split range is dominated by a boundary.
In particular, beyond c one lost unit on the right pays for each
possible unit gained on the left. -/
theorem decode_upper (floor : a ≤ s) (ac : a ≤ c) (top : c ≤ N)
    (u w : List Nat) (r : Nat) (ix : i < N) :
    ∃ t, a ≤ t ∧ t ≤ c ∧
      priority N (env w s r) (padded u (N-c)) i - (N+(N-c)) ≤
      reward N (env w s r) (score u (N-c)) t := by
  simp only [priority,ranked,reward]
  rw [show N-1-i=N-(i+1) by omega]
  by_cases low : i+1 ≤ a
  · refine ⟨a,Nat.le_refl _,ac,?_⟩
    rw [env_flat w (by omega : i+1 ≤ s)]
    have := padded_le u (N-c) (N-(i+1))
    rw [ite_eq_right (by omega : ¬env w s r i < 0)]
    omega
  by_cases hi : c ≤ i+1
  · refine ⟨c,ac,Nat.le_refl _,?_⟩
    have := padded_le u (N-c) (N-(i+1))
    have := env_slope w s r hi
    split <;> omega
  · refine ⟨i+1,by omega,by omega,?_⟩
    rw [padded_high u (by omega : N-c ≤ N-(i+1))]
    split <;> omega

def decodeBest (N a c z : Nat) (g : Curve) :=
  max (g (N-a) - (N-c)) (z - (N+(N-c)))

theorem decode_best (floor : a ≤ s) (ac : a ≤ c) (top : c ≤ N)
    (win : Wins (priority N (env w s r) (padded u (N-c))) 0 N x) :
    Best a c (reward N (env w s r) (score u (N-c)))
      (decodeBest N a c (priority N (env w s r) (padded u (N-c)) x) (padded u (N-c))) := by
  unfold decodeBest
  rw [padded_high u (by omega : N-c ≤ N-a),Nat.add_sub_cancel_left]
  let bound := priority N (env w s r) (padded u (N-c)) x - (N+(N-c))
  let value := max (score u (N-c) (N-a)) bound
  have below : ∀ t, a ≤ t → t ≤ c → reward N (env w s r) (score u (N-c)) t ≤ value := by
    intro t _ tc
    unfold reward value
    by_cases pos : 0 < env w s r t
    · obtain ⟨j,jt,step,eq⟩ := earlier_jump (env_up w s r) (env_zero w s r) pos
      have h := win.best _ ⟨Nat.zero_le j,by omega⟩
      have := cap_mono u (N-c) (by omega : N-t ≤ N-(j+1))
      change priority N _ _ j ≤ _ at h
      apply Nat.le_trans _ (Nat.le_max_right _ _)
      unfold bound
      have e : priority N (env w s r) (padded u (N-c)) j =
          env w s r t + N + ((N-c) + score u (N-c) (N-(j+1))) := by
        rw [priority,reward,ranked,ite_eq_left step,eq,show N-1-j=N-(j+1) by omega]
        rw [padded_high u (by omega : N-c ≤ N-(j+1))]
      omega
    · have := cap_mono u (N-c) (by omega : N-t ≤ N-a)
      omega
  refine ⟨?_,below⟩
  rcases Nat.le_total bound (score u (N-c) (N-a)) with le|le
  · refine ⟨a,Nat.le_refl _,ac,?_⟩
    change _ = value
    unfold value reward
    rw [env_flat w floor,Nat.zero_add,Nat.max_eq_left le]
  · obtain ⟨t,lo,hi,h⟩ := decode_upper floor ac top u w r win.mem.2
    refine ⟨t,lo,hi,Nat.le_antisymm (below t lo hi) ?_⟩
    change value ≤ _
    rw [show value = bound from Nat.max_eq_right le]
    exact h

end RangeLIS

/-!
Look ahead u levels in the tree of first values. A left turn adds
the entire right sibling to an accumulator. At the end of the path
build a table for this suffix, including the leaf if one was reached.
-/

namespace RangeLIS
open Code

structure Gear where
  inner : Nat
  span : Nat

def shelf (H k : Nat) (S : Strip) (v : V) :=
  V.pair (.num (width H)) (.pair (.num k) (stripV H S v))

def settings (H : Nat) (k : Gear) (S : Strip) (v : V) :=
  V.pair (.num k.span) (shelf H k.inner S v)

def shelve : Code := (((arg.L.L.fork (lit 0)).fork arg.R).fork arg.L.R).seq compileCode

def fanArgs (cfg : V) (H : Nat) (w : List Nat) (s d r t : Nat) :=
  V.pair (.pair cfg (.num t)) (.pair (index H w s d) (tab H 0 (env w (s+width d) r)))

def fanBody : Code :=
  let t := arg.L.R
  let seed := arg.L.L
  let node := arg.R.L
  let old := arg.R.R
  let grow := fun a : Code => (a.L.fork old).seq combineCode
  let step := seed.fork (t.minus (lit 1))
  let first := (step.fork (node.R.L.fork (grow node.R.R))).seq .again
  let last := (step.fork (node.R.R.fork old)).seq .again
  let finish := fun g => (seed.fork g).seq shelve
  let choose : Code := .test node.R.tag
    (.test t (first.fork last) (finish old)) (finish (grow node))
  choose.seq (lit 0)

def fanCode := Code.fn fanBody

def workerCode : Code :=
  let zeros := arg.L.R.R.R.L.L.R.R
  ((arg.L.R.fork arg.L.L).fork (arg.R.fork zeros)).seq fanCode

def fanFee (H k : Nat) := (H+2)*(tableSteps H k + 2)
def fanCost (H k t : Nat) := branches t * fanFee H k

variable {H k d t s r : Nat} {v : V} {S : Strip} {w : List Nat} {base b : Budget}
  {p : Code} {U : Pool} {f : Curve}

theorem fan_step (H k t : Nat) :
    fanCost H k (t+1) = fanCost H k t + fanCost H k t + fanFee H k := by
  unfold fanCost
  rw [branches_next,Nat.succ_mul,Nat.add_mul]

theorem fan_min (H k t : Nat) :
    (H+1) + (H+1)*(tableSteps H k+1) + 1 ≤ fanFee H k ∧ fanFee H k ≤ fanCost H k t := by
  constructor
  · rw [fanFee,Nat.succ_mul (H+1),Nat.mul_succ (H+1) (tableSteps H k+1)]
    omega
  · apply Nat.le_mul_of_pos_left
    have := width_pos t
    unfold branches
    omega

theorem shelve_work (data : Supplied base H S v) (mode : GroupSize H k)
    (eq : base.cap = b.cap) (all : Provisioned base b H k S v U)
    (held : Held U H 0 f) (inc : Up f) (size : f (width H) ≤ width H) (p : Code) :
    Cached b p shelve (.pair (shelf H k S v) (tab H 0 f)) := by
  obtain ⟨T,_,run⟩ := compile_work data mode eq all held inc size (Nat.le_refl _)
    (by omega) p _ (.enter _)
  have e := Work.same b p (.pair (shelf H k S v) (tab H 0 f))
  exact (((e.L.L.fork Work.zero).fork e.R).fork e.L.R).use run |>.cached

theorem env_size (h : w.length ≤ width H) (s r : Nat) : env w s r (width H) ≤ width H :=
  Nat.le_trans (env_le_score ..) (Nat.le_trans (score_length ..) h)

theorem fan_work (data : Supplied base H S v) (mode : GroupSize H k)
    (eq : base.cap = b.cap) (all : Provisioned base b H k S v U)
    (avail : base.shared ⊆ b.shared) (size : w.length ≤ width H) (endp : s+width d ≤ r) (old : Held U H 0 (env w (s+width d) r))
    (tree : Ready H U w s d) (t : Nat) (p : Code) :
    Work b p fanCode (fanArgs (shelf H k S v) H w s d r t) (.num 0) (fanCost H k t) := by
  have room := data.capacity
  have one : 1 ≤ b.cap := by have := data.hp; omega
  have len : w.length ≤ b.cap := by omega
  induction d generalizing U b s t with
  | zero =>
    have e := Work.same b fanBody (fanArgs (shelf H k S v) H w s 0 r t)
    obtain ⟨add,L,lc,joined⟩ := combine_work len (Nat.le_add_right ..) endp tree.root old fanBody
    obtain ⟨J,j,paid⟩ := reserve_labels base H k S v L
    let c : Budget := ⟨b.cap,J++b.shared⟩
    have pay : Provisioned base c H k S v (L++U) :=
      (paid.more (c := c) eq (List.append_subset.mpr ⟨List.subset_append_left ..,
          List.Subset.trans avail (List.subset_append_right ..)⟩)).join
          (all.more (c := c) rfl (List.subset_append_right ..))
    obtain ⟨T,step⟩ := shelve_work (b := c) data mode eq pay joined (env_up _ _ _) (env_size size ..) fanBody
    have fresh := (e.R.L.L.fork e.R.R).use add
    have go := (e.L.L.fork fresh).seq (Work.pay (b := b) J step)
    have fees := fan_min H k t
    have := Nat.mul_le_mul_right (tableSteps H k+1) lc
    exact (Work.enter ((e.R.L.R.atom go).seq Work.zero)).weaken (by omega)
  | succ d ih =>
    have e := Work.same b fanBody (fanArgs (shelf H k S v) H w s (d+1) r t)
    cases t with
    | zero =>
      obtain ⟨T,stop⟩ := shelve_work data mode eq all old (env_up _ _ _) (env_size size ..) fanBody
      have go := (e.L.L.fork e.R.R).use stop
      have fees := fan_min H k 0
      exact (Work.enter ((e.R.L.R.node (e.L.R.iszero go)).seq Work.zero)).weaken (by omega)
    | succ t =>
      have center : s+width d+width d=s+width (d+1) := by rw [width_next]; omega
      have next := e.L.L.fork (e.L.R.minus (Work.lit one))
      have prev : Held U H 0 (env w (s+width d+width d) r) := by rwa [center]
      obtain ⟨add,L,lc,joined⟩ := combine_work len (Nat.le_add_right ..) (by omega)
        tree.2.2.root prev fanBody
      obtain ⟨J,j,paid⟩ := reserve_labels base H k S v L
      let c : Budget := ⟨b.cap,J++b.shared⟩
      have pay : Provisioned base c H k S v (L++U) :=
        (paid.more (c := c) eq (List.append_subset.mpr ⟨List.subset_append_left ..,
          List.Subset.trans avail (List.subset_append_right ..)⟩)).join
          (all.more (c := c) rfl (List.subset_append_right ..))
      have low := ih (b := c) eq pay (List.Subset.trans avail (List.subset_append_right ..)) (s := s) (by omega) joined (tree.2.1.extend L) t one len
      have high := ih eq all avail (s := s+width d) (by omega) prev tree.2.2 t one len
      unfold fanArgs at high
      rw [center] at high
      have acc := e.R.R.out (show (fanArgs (shelf H k S v) H w s (d+1) r (t+1)).right.right =
          tab H 0 (env w (s+width d+width d) r) by rw [center]; rfl)
      have right := (next.fork (e.R.L.R.R.fork e.R.R)).use high.again
      have fresh := ((e.R.L.R.R.L.out (index_summary H w (s+width d) d)).fork acc).use add
      have left := (next.fork (e.R.L.R.L.fork fresh)).seq (Work.pay (b := b) J low.again)
      have fees := fan_min H k t
      have := Nat.mul_le_mul_right (tableSteps H k+1) lc
      exact (Work.enter ((e.R.L.R.node (e.L.R.nz (Nat.succ_ne_zero _) (left.fork right))).seq Work.zero)).weaken (by rw [fan_step]; omega)

end RangeLIS
