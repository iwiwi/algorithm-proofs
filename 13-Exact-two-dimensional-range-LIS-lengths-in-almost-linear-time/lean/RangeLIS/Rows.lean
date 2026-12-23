module

public import RangeLIS.Panels

@[expose] public section

/-!
List one guide panel per internal node between the root and its terminals.
The search may use only a subset. The full enumeration also covers short tails.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {H a h e D X j d i : Nat} {b c : Budget} {C : Game} {v : V} {p : Code}
  {xs ys : List (Sheet C.H)}

def localArgs (C : Game) (v : V) (D X e a h : Nat) :=
  windowArgs (.pair (.num (width D)) (rowContext v C.N X)) e a h

def makeRoot :=
  let size := arg.R.R.R
  let step := (size.quot arg.L.L).larger arg.R.L
  let src := arg.L.R.fork arg.R.R.L
  ((size.fork step).fork src).fork arg.L.L

def localStep (right : Bool) :=
  let part := arg.R.R.R.quot (lit 2)
  let start := if right then arg.R.R.L.plus part else arg.R.R.L
  arg.L.fork (arg.R.L.fork (start.fork part))

def localBody :=
  let root := makeRoot.seq makeHint
  let left := (localStep false).seq .again
  let right := (localStep true).seq .again
  let join := (left.fork right).seq joinCode
  Code.test (arg.R.L.less arg.R.R.R) (root.fork join) (lit 0)

def localCode := Code.fn localBody

def localBill (H D j n : Nat) :=
  width n * ((n+1)*(enumCost (width D) (guideUnit H j)+4))

theorem localPlus {n m : Nat} (sz : m < width n) :
    enumCost (width D) (guideUnit H j) +
      (localBill H D j n+localBill H D j n+(m+1))+1 ≤ localBill H D j (n+1) := by
  unfold localBill
  let cost := enumCost (width D) (guideUnit H j)
  have m1 : cost+4 ≤ width n*(cost+4) := Nat.le_mul_of_pos_left _ (width_pos _)
  have m2 := Nat.mul_le_mul_left (width n) (show 1 ≤ cost+4 by omega)
  rw [Nat.mul_one] at m2
  rw [width_next,Nat.succ_mul (n+1),Nat.add_mul (width n) (width n),Nat.mul_add (width n)]
  unfold cost at *
  omega

theorem makeRootRun (C : Game) (v : V) (D X e a h : Nat) (p : Code) :
    Wire b p makeRoot (localArgs C v D X e a h) (panelG C v D a h (branchHeight h e D) X) := by
  have w := Work.same b p (localArgs C v D X e a h)
  have size := w.R.R.R
  have step := ((size.quot w.L.L).larger w.R.L).out (congrArg V.num (branch_width h e D))
  exact ((size.fork step).fork (w.L.R.fork w.R.R.L)).fork w.L.L

theorem whenLeft (s : Window C e a (h+1)) (le : e ≤ h) :
    Window C e a h ∧ Window C e (a+width h) h := by
  have m := onSmaller s.align (Nat.le_succ _)
  have l := s.base
  have r := s.stop
  rw [width_next] at r
  exact ⟨⟨l,by omega,m,le⟩,⟨by omega,by omega,m.add,le⟩⟩

theorem splitLocal (hp : 2 ≤ b.cap) (cap : C.N ≤ b.cap) (s : Window C e a (h+1))
    (v : V) (D X : Nat) (p : Code) :
    Wire b p (localStep false) (localArgs C v D X e a (h+1)) (localArgs C v D X e a h) ∧
    Wire b p (localStep true) (localArgs C v D X e a (h+1))
      (localArgs C v D X e (a+width h) h) := by
  have w := Work.same b p (localArgs C v D X e a (h+1))
  have k := (w.R.R.R.quot (Work.lit hp)).out (congrArg V.num (width_half h))
  have stop := s.top
  rw [width_next] at stop
  have high := w.R.R.L.plus k (show a+width h ≤ b.cap by omega)
  exact ⟨w.L.fork (w.R.L.fork (w.R.R.L.fork k)),w.L.fork (w.R.L.fork (high.fork k))⟩

def Subguide (b : Budget) (C : Game) (v : V) (D e X a h : Nat) (xs : List (Sheet C.H)) :=
  ∀ i d, ∀ t : Window C e i d, e < d → a ≤ i → i+width d ≤ a+width h →
    let w := branchHeight d e D
    let G := hint C t.height i (stepBound d e D t.floor) X
    G ∈ xs ∧ ∀ p, Wire b p makeHint (panelG C v D i d w X) (guideName (width D) G)

theorem emptySub (b : Budget) (C : Game) (v : V) (D e X a : Nat) :
    Subguide b C v D e X a e [] := by
  intro i d _ lt lo hi
  have := width_lt lt; omega

theorem joinSub {G : Sheet C.H}
    (s : Window C e a (h+1))
    (same : G = hint C s.height a (stepBound (h+1) e D s.floor) X)
    (root : ∀ p, Wire b p makeHint (panelG C v D a (h+1) (branchHeight (h+1) e D) X)
      (guideName (width D) G))
    (low : Subguide b C v D e X a h xs) (high : Subguide b C v D e X (a+width h) h ys) :
    Subguide b C v D e X a (h+1) (G::(xs++ys)) := by
  intro i d t pos lo hi
  have bound : d ≤ h+1 := heightOf (by omega)
  by_cases eq : d = h+1
  · subst d
    have z : i = a := by omega
    subst i; subst G
    exact ⟨List.mem_cons_self ..,root⟩
  rw [width_next] at hi
  by_cases sm : i < a+width h
  · have m : aligned (width d) (a+width h) :=
      (onSmaller s.align (Nat.le_succ _)).add |> fun r => onSmaller r (by omega)
    obtain ⟨hx,w⟩ := low _ _ t pos lo (t.align.next m sm)
    exact ⟨List.mem_cons_of_mem _ (List.mem_append.mpr (.inl hx)),w⟩
  obtain ⟨hy,w⟩ := high _ _ t pos (by omega) (by omega)
  exact ⟨List.mem_cons_of_mem _ (List.mem_append.mpr (.inr hy)),w⟩

theorem localRun (ok : Inspect b C v j) (row : X < C.N) (D : Nat)
    (s : Window C e a h) :
    ∃ xs : List (Sheet C.H), xs.length < width (h-e) ∧
      Work b arg localCode (localArgs C v D X e a h) (line (guideName (width D)) xs)
        (localBill C.H D j (h-e)) ∧
      ∀ c : Budget, c.cap = b.cap → Cached c arg localCode (localArgs C v D X e a h) →
        Subguide c C v D e X a h xs := by
  induction h generalizing a with
  | zero =>
    have m := s.floor
    have eq : e = 0 := by omega
    subst e
    have r := Work.same b localBody (localArgs C v D X 0 a 0)
    exact ⟨[],width_pos _,Work.weaken (Work.enter (r.R.L.ge r.R.R.R (Nat.le_refl _) Work.zero))
      (by simp [localBill]),fun _ _ _ => emptySub _ _ _ _ _ _ _⟩
  | succ h ih =>
    by_cases done : h+1 = e
    · subst e
      have r := Work.same b localBody (localArgs C v D X (h+1) a (h+1))
      exact ⟨[],width_pos _,Work.weaken (Work.enter (r.R.L.ge r.R.R.R (Nat.le_refl _) Work.zero))
        (by simp [localBill]),fun _ _ _ => emptySub _ _ _ _ _ _ _⟩
    have l : e ≤ h := by have := s.floor; omega
    obtain ⟨low,high⟩ := whenLeft s l
    obtain ⟨xs,sx,ox,hx⟩ := ih low
    obtain ⟨ys,sy,oy,hy⟩ := ih high
    let w := branchHeight (h+1) e D
    let G := hint C s.height a (stepBound (h+1) e D s.floor) X
    have run := hintRun ok row s (show w ≤ h+1 by unfold w branchHeight; omega) D localBody
    have r := Work.same b localBody (localArgs C v D X e a (h+1))
    have cap := Nat.le_trans (Nat.le_succ _) ok.cap
    obtain ⟨left,right⟩ := splitLocal ok.two cap s v D X localBody
    have first := makeRootRun (b := b) C v D X e a (h+1) localBody
    have root := first.use run
    have rest := ((left.use ox.again).fork (right.use oy.again)).seq
      (joinRun (guideName (width D)) xs ys localBody)
    have lt := width_lt (show e < h+1 by omega)
    have step := Work.enter (f := arg) (g := localBody) (r.R.L.lt r.R.R.R lt (root.fork rest))
    rw [show h+1-e = h-e+1 by omega]
    refine ⟨G::(xs++ys),?_,step.weaken (localPlus sx),?_⟩
    · rw [List.length_cons,List.length_append,width_next]; omega
    intro c eq hot
    have k := Work.same c localBody (localArgs C v D X e a (h+1))
    obtain ⟨a0,more⟩ := (hot.body.lt k.R.L k.R.R.R lt).fork
    have ready := recover a0 first eq
    have left' := (recover more.before.fork.1 left eq).unroll
    have right' := (recover more.before.fork.2 right eq).unroll
    refine joinSub s rfl (fun p => ?_) (hx c eq left') (hy c eq right')
    have wire := ready.fork.2.fork.2.fork.2.fork.2
    have query := (wire.result (guidePanelRun ok row s (stepBound (h+1) e D s.floor) D _) eq).reframe
      (r := p)
    have z := Work.same c p (panelG C v D a (h+1) w X)
    have sum := z.L.R.R.plus z.L.L.L (Nat.le_trans s.top (by rw [eq]; exact cap))
    exact Work.zero.fork ((z.L.R.L.L.R.minus sum).fork (z.L.L.L.fork (z.L.L.R.fork query)))

end RangeLIS.Blocks

/-!
One candidate row per atomic terminal suffices. For a query row choose
the first candidate no earlier than it, using the active intervals.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {C : Game} {b : Budget} {v : V} {p : Code}
  {x y X e a d h i j t : Nat} {xs : List Nat}

theorem Layout.locate (layout : Layout C e d) (site : InBand C.l C.r t) :
    ∃ i, i < choices d e ∧ InBand (C.l+i*width e) (C.l+i*width e+width e) t := by
  let a := baseAt (width e) t
  obtain ⟨al,lo,hi⟩ := at_bounds (width_pos e) t
  have l := site.1
  have r := site.2
  have ul : C.l ≤ a := Nat.le_of_not_lt fun k => by
    have := al.next layout.whole.edges.1 k
    unfold a at *
    omega
  obtain ⟨i,u,k⟩ := layout.sub ul (by unfold a; omega) al
  have lt : i < choices d e := by
    apply Nat.lt_of_le_of_ne u
    intro eq
    rw [eq,choices,width_join layout.floor,layout.stop] at k
    unfold a at k
    omega
  exact ⟨i,lt,by rw [←k]; exact ⟨lo,hi⟩⟩

def Timetable (C : Game) (e : Nat) (xs : List Nat) :=
  (∀ i ∈ xs, i < C.N) ∧
    ∀ x y, x < C.N → y ≤ C.N →
      ∃ t ∈ xs, x ≤ t ∧ ∀ X, x ≤ X → X ≤ t → Common C (width e) x y X

def Due (xs : List Nat) (x X : Nat) :=
  X ∈ xs ∧ x ≤ X ∧ ∀ t ∈ xs, x ≤ t → X ≤ t

theorem dueCommon (ready : Timetable C e xs) (hx : x < C.N) (hy : y ≤ C.N) (hit : Due xs x X) :
    Common C (width e) x y X := by
  obtain ⟨t,m,l,q⟩ := ready.2 x y hx hy
  exact q X hit.2.1 (hit.2.2 t m l)

def LastRow (C : Game) (e a X : Nat) :=
  ∃ i j, Epoch C.P C.l C.r C.N a (a+width e) i j ∧ j ≤ C.N ∧ X = j-1

theorem timetable (layout : Layout C e d) (f : Nat → Nat)
    (ok : ∀ i, i < choices d e → LastRow C e (C.l+i*width e) (f i)) :
    Timetable C e (items f (choices d e)) := by
  constructor
  · intro z hz
    obtain ⟨i,lt,rfl⟩ := itemsMem.mp hz
    obtain ⟨_,_,_,b,eq⟩ := ok _ lt
    have n : 0 < C.N := width_pos _
    omega
  intro x y row limit
  obtain ⟨i,lt,inside⟩ := layout.locate (C.mem x y)
  obtain ⟨m,j,ep,b,eq⟩ := ok _ lt
  have active := (ep x row).mpr ⟨y,limit,inside⟩
  obtain ⟨l,r⟩ := active
  refine ⟨f i,itemsMem.mpr ⟨i,lt,rfl⟩,by omega,?_⟩
  intro X ge hi
  have a := (ep X (by omega)).mp ⟨by omega,by omega⟩
  obtain ⟨Y,le,win⟩ := a
  have pos := alignOffset layout.whole.edges.1 i
  exact ⟨ge,Y,le,(Twin.interval pos inside).trans (Twin.interval pos win).symm⟩

def region (C : Game) (v : V) (e d : Nat) :=
  V.pair (.pair v (.num C.N)) (.pair (.num C.l) (.pair (.num (width e)) (.num (width d))))

def lastVisit :=
  let span := arg.L.R.R.L
  let a := arg.L.R.L.plus (arg.R.times span)
  let job := arg.L.L.fork (a.fork (a.plus span))
  ((job.seq (epochCode pollCode)).R).minus (lit 1)

def rowList :=
  let count := arg.R.R.R.quot arg.R.R.L
  (arg.fork count).seq (enumCode lastVisit)

def rowListCost (H j e d : Nat) := enumCost (choices d e) (epochCost H j)

theorem lastRun (ok : Inspect b C v j) (layout : Layout C e d) (lt : i < choices d e) (p : Code) :
    ∃ X, LastRow C e (C.l+i*width e) X ∧
      Work b p lastVisit (.pair (region C v e d) (.num i)) (.num X) (epochCost C.H j) := by
  let a := C.l+i*width e
  have cap := Nat.le_trans (Nat.le_succ _) ok.cap
  have top := layout.atMost (i := i+1) lt
  rw [Nat.succ_mul,←Nat.add_assoc] at top
  obtain ⟨l,r,ep,hi,run⟩ := epoch_work ok.two cap C.contest ok.poll a (a+width e) p
  have s := Work.same b p (V.pair (region C v e d) (.num i))
  have span := s.L.R.R.L
  have use := s.R.times span (show i*width e ≤ b.cap by omega)
  have low := s.L.R.L.plus use (show C.l+i*width e ≤ b.cap by omega)
  have high := low.plus span (Nat.le_trans top cap)
  have pair := (s.L.L.fork (low.fork high)).use run
  exact ⟨r-1,⟨l,r,ep,hi,rfl⟩,pair.R.subtract (Work.lit (Nat.le_trans (by decide) ok.two))⟩

theorem rowListRun (ok : Inspect b C v j) (layout : Layout C e d) (p : Code) :
    ∃ xs, Timetable C e xs ∧ xs.length = choices d e ∧
      Work b p rowList (region C v e d) (line V.num xs) (rowListCost C.H j e d) := by
  have get : ∀ i, ∃ X, i < choices d e →
      LastRow C e (C.l+i*width e) X ∧
      Work b (enumBody lastVisit) lastVisit (.pair (region C v e d) (.num i)) (.num X)
        (epochCost C.H j) := by
    intro i
    by_cases lt : i < choices d e
    · obtain ⟨X,h⟩ := lastRun ok layout lt (enumBody lastVisit)
      exact ⟨X,fun _ => h⟩
    exact ⟨0,fun h => False.elim (lt h)⟩
  obtain ⟨f,h⟩ := Classical.axiomOfChoice get
  have r := Work.same b p (region C v e d)
  have num := (r.R.R.R.quot r.R.R.L).out (congrArg V.num (width_div layout.floor))
  have one : 1 ≤ b.cap := Nat.le_trans (by decide) ok.two
  exact ⟨_,timetable layout f (fun i lt => (h i lt).1),itemsLength ..,
    (r.fork num).use (enumRun (g := f) one (fun i lt => (h i lt).2) p)⟩

end RangeLIS.Blocks

/-!
Sparse successor tables. A scan is run at preparation time for each
child boundary of an occupied digit prefix. At a query the scan is cached.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {a x y z n N H h u k i : Nat} {xs : List Nat}
  {b c : Budget} {p q : Code} {v : V}

def successor (N x : Nat) : List Nat → Nat
  | [] => N
  | y::ys => if y < x then successor N x ys else min y (successor N x ys)

theorem succ_le (N x : Nat) (m : y ∈ xs) (ge : x ≤ y) : successor N x xs ≤ y := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    rw [successor]
    rcases List.mem_cons.mp m with rfl|t
    · rw [ite_eq_right (Nat.not_lt.mpr ge)]; exact Nat.min_le_left _ _
    have := ih t
    split <;> omega

theorem succ_ok (cap : x ≤ N) (xs : List Nat) :
    x ≤ successor N x xs ∧ (successor N x xs = N ∨ successor N x xs ∈ xs) := by
  induction xs with
  | nil => exact ⟨cap,.inl rfl⟩
  | cons y ys ih =>
    rw [successor]
    simp only [List.mem_cons]
    split
    · exact ⟨ih.1,ih.2.imp_right Or.inr⟩
    next h =>
      by_cases le : y ≤ successor N x ys
      · rw [Nat.min_eq_left le]; exact ⟨by omega,.inr (.inl rfl)⟩
      rw [Nat.min_eq_right (by omega)]
      exact ⟨ih.1,ih.2.imp_right Or.inr⟩

theorem succ_mem (low : a ≤ x) (m : y ∈ xs) (ge : x ≤ y) (top : y < N) :
    successor N a xs ∈ xs := by
  have l := succ_le N a m (Nat.le_trans low ge)
  exact (succ_ok (by omega : a ≤ N) xs).2.resolve_left (by omega)

theorem succ_due (low : a ≤ x) (m : y ∈ xs) (ge : x ≤ y) (top : y < N)
    (stop : x ≤ successor N a xs) : Due xs x (successor N a xs) :=
  ⟨succ_mem low m ge top,stop,fun _ mt gt => succ_le _ _ mt (Nat.le_trans low gt)⟩

def prefixCode (x w : Code) := (x.quot w).times w

theorem prefixRun {r : Code} (t : Wire b p q v (.num x)) (w : Wire b p r v (.num k))
    (cap : x ≤ b.cap) : Wire b p (prefixCode q r) v (.num (baseAt k x)) :=
  (t.quot w).times w (Nat.le_trans (Nat.div_mul_le_self x k) cap)

def scanArgs (N x : Nat) (xs : List Nat) :=
  V.pair (.pair (.num N) (line V.num xs)) (.num x)

def scanBody :=
  let tail := ((arg.L.L.fork arg.L.R.R).fork arg.R).seq .again
  let y := arg.R.L.R.L
  let pick := Code.test (y.less arg.R.R) arg.L (y.minimum arg.L)
  Code.test arg.L.R.tag (tail.keep pick) arg.L.L

theorem scanRun (N x : Nat) (xs : List Nat) (p : Code) :
    Work b p (.fn scanBody) (scanArgs N x xs) (.num (successor N x xs)) (xs.length+1) := by
  induction xs with
  | nil =>
    have s := Work.same b scanBody (scanArgs N x [])
    exact Work.enter (s.L.R.atom s.L.L)
  | cons y ys ih =>
    have s := Work.same b scanBody (scanArgs N x (y::ys))
    have run := ((s.L.L.fork s.L.R.R).fork s.R).use ih.again
    have u := Work.same b scanBody (V.pair (.num (successor N x ys)) (scanArgs N x (y::ys)))
    rw [successor]
    split
    next lt => exact Work.enter (s.L.R.node (run.keep (u.R.L.R.L.lt u.R.R lt u.L)))
    next ge => exact Work.enter (s.L.R.node (run.keep
      (u.R.L.R.L.ge u.R.R (Nat.le_of_not_lt ge) (u.R.L.R.L.minimum u.L))))

theorem aligned_base (aw : aligned k a) (span : InBand a (a+k) x) (pos : 0 < k) :
    baseAt k x = a := by
  obtain ⟨al,le,lt⟩ := at_bounds pos x
  obtain ⟨l,r⟩ := span
  by_cases u : a < baseAt k x
  · have := aw.next al u; omega
  by_cases v : baseAt k x < a
  · have := al.next aw v; omega
  omega

theorem innerIndex (aw : aligned (width h) a) (span : InBand a (a+width h) x) (u : Nat) :
    ∃ i, i < arity h u ∧ baseAt (step h u) x = a+pos h u i := by
  let z := baseAt (step h u) x
  have low : aligned (step h u) a := onSmaller aw (Nat.sub_le _ _)
  have high : aligned (step h u) (a+width h) := onSmaller aw.add (Nat.sub_le _ _)
  obtain ⟨al,l,r⟩ := at_bounds (step_pos h u) x
  obtain ⟨ls,rs⟩ := span
  have le : a ≤ z := Nat.le_of_not_lt (fun bad => by
    have := al.next low bad
    unfold z at *; omega)
  have cap := al.next high (Nat.lt_of_le_of_lt l rs)
  have xyz : z-a+step h u ≤ width h := by unfold z at *; omega
  obtain ⟨i,lt,eq⟩ := toIndex (low.minus al) xyz
  exact ⟨i,lt,by rw [eq]; exact (Nat.add_sub_of_le le).symm⟩

def digitStep (s d : Code) := (s.quot d).larger (lit 1)

theorem digitRun {r : Code} (one : 1 ≤ b.cap) (s : Wire b p q v (.num (width h)))
    (d : Wire b p r v (.num (width u))) : Wire b p (digitStep q r) v (.num (step h u)) :=
  ((s.quot d).larger (Work.lit one)).out (congrArg V.num (stepDiv h u))

def scanKey (H u : Nat) (xs : List Nat) :=
  V.pair (.pair (.num (width H)) (line V.num xs)) (.num (width u))

def digitKey (H u : Nat) (xs : List Nat) (x h : Nat) :=
  V.pair (.pair (scanKey H u xs) (.num x)) (.num (width h))

def elementKey (H u : Nat) (xs : List Nat) (x h i : Nat) :=
  V.pair (digitKey H u xs x h) (.num i)

def lowerKey (u x h i : Nat) := baseAt (width h) x + pos h u i

def childKey :=
  let h := arg.L.R
  let a := prefixCode arg.L.L.R h
  let stride := digitStep h arg.L.L.L.R
  arg.L.L.L.L.fork (a.plus (arg.R.times stride))

def digitWorker := childKey.seq (.fn scanBody)

def allDigits :=
  let w := digitStep arg.R arg.L.L.R
  arg.fork (arg.R.quot w)

theorem baseFits (low : h ≤ H) (row : x < width H) :
    baseAt (width h) x + width h ≤ width H := by
  obtain ⟨v,l,_⟩ := at_bounds (width_pos h) x
  exact v.next (alignedRoot low) (Nat.lt_of_le_of_lt l row)

theorem childKeyRun (one : 1 ≤ b.cap) (cap : width H ≤ b.cap) (low : h ≤ H)
    (row : x < width H) (hi : i < arity h u) (xs : List Nat) (p : Code) :
    Wire b p childKey (elementKey H u xs x h i)
      (scanArgs (width H) (lowerKey u x h i) xs) := by
  have s := Work.same b p (elementKey H u xs x h i)
  have f := prefixRun s.L.L.R s.L.R (Nat.le_trans (Nat.le_of_lt row) cap)
  have g := digitRun one s.L.R s.L.L.L.R
  have l := arityTop hi
  have r := baseFits low row
  have part := s.R.times g (show pos h u i ≤ b.cap by omega)
  exact s.L.L.L.L.fork (f.plus part (show lowerKey u x h i ≤ b.cap by unfold lowerKey; omega))

theorem allDigitsRun (one : 1 ≤ b.cap) (H u : Nat) (xs : List Nat) (x h : Nat) (p : Code) :
    Wire b p allDigits (digitKey H u xs x h) (.pair (digitKey H u xs x h) (.num (arity h u))) := by
  have s := Work.same b p (digitKey H u xs x h)
  have div := s.R.quot (digitRun one s.R s.L.L.R)
  have scale : width h / step h u = arity h u := by
    unfold step; rw [width_div (Nat.sub_le _ _)]
    have : h-(h-u) = min h u := by omega
    rw [this]; rfl
  exact s.fork (div.out (congrArg V.num scale))

def digitBody :=
  let next := (arg.L.fork (arg.R.quot (lit 2))).seq .again
  let tail := Code.test (arg.R.minus (lit 1)) next (lit 0)
  ((allDigits.seq (eachCode digitWorker)).fork tail).seq (lit 0)

def digitCost (u n : Nat) := width u*(n+1+1)+2

theorem digitWarm (two : 2 ≤ b.cap) (cap : width H ≤ b.cap) (low : h ≤ H) (row : x < width H)
    (u : Nat) (xs : List Nat) (p : Code) :
    Work b p (.fn digitBody) (digitKey H u xs x h) (.num 0) ((h+1)*digitCost u xs.length) := by
  have one : 1 ≤ b.cap := by omega
  induction h with
  | zero =>
    have s := Work.same b digitBody (digitKey H u xs x 0)
    have k := each_work (cfg := digitKey H u xs x 0) (m := arity 0 u)
      (worker := digitWorker) one (fun i hi => ⟨_,
        (childKeyRun one cap low row hi xs _).use (scanRun _ _ xs _)⟩) digitBody
    have run := (allDigitsRun one _ _ xs _ _ digitBody).use k
    apply Work.weaken (Work.enter ((run.fork ((s.R.minus (Work.lit one)).iszero Work.zero)).seq Work.zero))
    rw [Nat.one_mul]
    have p := Nat.mul_le_mul_right (xs.length+1+1) (width_pos u)
    change (1*(xs.length+1+1)+1 + 0 + 0 + 1 ≤ _)
    unfold digitCost; omega
  | succ h ih =>
    have s := Work.same b digitBody (digitKey H u xs x (h+1))
    have k := each_work (cfg := digitKey H u xs x (h+1)) (m := arity (h+1) u)
      (worker := digitWorker) one (fun i hi => ⟨_,
        (childKeyRun one cap low row hi xs _).use (scanRun _ _ xs _)⟩) digitBody
    have run := (allDigitsRun one _ _ xs _ _ digitBody).use k
    have prev := (s.R.quot (Work.lit two)).out (congrArg V.num (width_half h))
    have next := (s.L.fork prev).use (ih (by omega)).again
    have nz : width (h+1)-1 ≠ 0 := by rw [width_next]; have := width_pos h; omega
    apply Work.weaken (Work.enter ((run.fork ((s.R.minus (Work.lit one)).nz nz next)).seq Work.zero))
    have le := Nat.mul_le_mul_right (xs.length+1+1)
      (show arity (h+1) u ≤ width u from width_mono (Nat.min_le_right _ _))
    rw [Nat.succ_mul (h+1)]
    unfold digitCost; omega

theorem digitCached (two : 2 ≤ b.cap) (cap : width H ≤ b.cap) (low : h ≤ H)
    (row : x < width H) (hot : Cached b p (.fn digitBody) (digitKey H u xs x h))
    (hk : k ≤ h) (lt : i < arity k u) (q : Code) :
    Wire b q (.fn scanBody) (scanArgs (width H) (lowerKey u x k i) xs)
      (.num (successor (width H) (lowerKey u x k i) xs)) := by
  have one : 1 ≤ b.cap := by omega
  induction h generalizing p with
  | zero =>
    have eq : k = 0 := by omega
    subst k
    have w := hot.body.before.fork.1.after (allDigitsRun one _ _ xs _ _ digitBody)
    have v := (cached_each one w _ lt).after (childKeyRun one cap low row lt xs _)
    exact (v.result (scanRun _ _ _ _) rfl).reframe
  | succ h ih =>
    obtain ⟨now,more⟩ := hot.body.before.fork
    by_cases done : k = h+1
    · subst k
      have w := now.after (allDigitsRun one _ _ xs _ _ digitBody)
      have v := (cached_each one w _ lt).after (childKeyRun one cap low row lt xs _)
      exact (v.result (scanRun _ _ _ _) rfl).reframe
    have s := Work.same b digitBody (digitKey H u xs x (h+1))
    have nz : width (h+1)-1 ≠ 0 := by rw [width_next]; have := width_pos h; omega
    have prev := (s.R.quot (Work.lit two)).out (congrArg V.num (width_half h))
    have rest := (more.yes (s.R.minus (Work.lit one)) nz).after (s.L.fork prev)
    exact ih (by omega) rest.unroll (by omega)

def doDigits := (arg.fork arg.L.L.L).seq (.fn digitBody)
def prepareRows := (arg.fork arg.L.R).seq (warm doDigits)
def prepareRowsBill (H u n : Nat) := n*((H+1)*digitCost u n + 1)+1

def WarmRows (b : Budget) (H u : Nat) (xs : List Nat) :=
  ∀ y ∈ xs, ∀ h, h ≤ H → ∀ i, i < arity h u → ∀ p,
    Wire b p (.fn scanBody) (scanArgs (width H) (lowerKey u y h i) xs)
      (.num (successor (width H) (lowerKey u y h i) xs))

theorem rowsPrepared (two : 2 ≤ b.cap) (cap : width H ≤ b.cap) (rows : ∀ x ∈ xs, x < width H)
    (u : Nat) (p : Code) :
    Work b p prepareRows (scanKey H u xs) (.num 0) (prepareRowsBill H u xs.length) ∧
    ∀ c : Budget, c.cap = b.cap → Cached c p prepareRows (scanKey H u xs) → WarmRows c H u xs := by
  constructor
  · have x := Work.same b p (scanKey H u xs)
    apply (x.fork x.L.R).use
    apply warmRun (e := V.num) (xs := xs)
    intro i hi
    have s := Work.same b (warmBody doDigits) (V.pair (scanKey H u xs) (.num i))
    exact ⟨_,(s.fork s.L.L.L).use (digitWarm two cap (Nat.le_refl H) (rows i hi) u xs _)⟩
  intro c eq hot y hy h le i lt q
  have g := Work.same c p (scanKey H u xs)
  have r := warmCached (e := V.num) (hot.after (g.fork g.L.R)) hy
  have s := Work.same c (warmBody doDigits) (V.pair (scanKey H u xs) (.num y))
  exact digitCached (eq.symm ▸ two) (eq.symm ▸ cap) (Nat.le_refl H)
    (rows y hy) (r.after (s.fork s.L.L.L)) le lt q

theorem WarmRows.pick (hot : WarmRows b H u xs) (m : y ∈ xs) (le : h ≤ H)
    (inside : InBand (baseAt (width h) y) (baseAt (width h) y+width h) x) (p : Code) :
    Wire b p (.fn scanBody) (scanArgs (width H) (baseAt (step h u) x) xs)
      (.num (successor (width H) (baseAt (step h u) x) xs)) := by
  obtain ⟨i,lt,eq⟩ := innerIndex (at_bounds (width_pos h) y).1 inside u
  rw [eq]
  exact hot _ m _ le _ lt p

def dueBody :=
  let size := digitStep arg.R arg.L.L.R
  let low := prefixCode arg.L.R size
  let call := (arg.L.L.L.fork low).seq (.fn scanBody)
  let next := (arg.L.fork size).seq .again
  Code.test (call.less arg.L.R) next call

theorem dueRun (one : 1 ≤ b.cap) (cap : width H ≤ b.cap) (hot : WarmRows b H u xs)
    (pos : 0 < u) (row : x < width H)
    (existsRow : ∃ z ∈ xs, x ≤ z ∧ z < width H)
    (h : Nat) (le : h ≤ H) (m : ∃ y ∈ xs,
      InBand (baseAt (width h) y) (baseAt (width h) y+width h) x) (p : Code) :
    ∃ X, Due xs x X ∧ Work b p (.fn dueBody) (digitKey H u xs x h)
      (.num X) (levelCount h u) := by
  obtain ⟨y,mem,inside⟩ := m
  have s := Work.same b dueBody (digitKey H u xs x h)
  have size := digitRun one s.R s.L.L.R
  have low := prefixRun s.L.R size (Nat.le_trans (Nat.le_of_lt row) cap)
  have run := (s.L.L.L.fork low).use (hot.pick mem le inside dueBody)
  obtain ⟨z,mz,xz,zn⟩ := existsRow
  obtain ⟨al,l,r⟩ := at_bounds (step_pos h u) x
  let X := successor (width H) (baseAt (step h u) x) xs
  by_cases hit : x ≤ X
  · exact ⟨X,succ_due l mz xz zn hit,Work.weaken
      (Work.enter (run.ge s.L.R hit run)) (Nat.succ_le_succ (Nat.zero_le _))⟩
  have l' : baseAt (step h u) x ≤ X := (succ_ok (Nat.le_trans l (Nat.le_of_lt row)) xs).1
  have gt : u < h := by
    by_cases h' : h ≤ u
    · have w : step h u = 1 := by unfold step; rw [Nat.sub_eq_zero_of_le h']; rfl
      have t : x < baseAt (step h u) x+1 := by simpa only [w] using r
      omega
    omega
  have ok : InBand (baseAt (step h u) x) (baseAt (step h u) x + step h u) X :=
    ⟨l',by omega⟩
  have sub : InBand (baseAt (width (h-u)) X) (baseAt (width (h-u)) X + width (h-u)) x := by
    change InBand (baseAt (step h u) X) (baseAt (step h u) X+step h u) x
    rw [aligned_base al ok (step_pos h u)]
    exact ⟨l,r⟩
  obtain ⟨f,d,w⟩ := dueRun one cap hot pos row ⟨z,mz,xz,zn⟩ (h-u) (by omega)
    ⟨X,succ_mem l mz xz zn,sub⟩ p
  rw [←count_fewer pos gt]
  exact ⟨_,d,Work.enter (run.lt s.L.R (Nat.lt_of_not_le hit) ((s.L.fork size).use w.again))⟩
termination_by h
decreasing_by omega

theorem dueQuery {C : Game} {e : Nat} (one : 1 ≤ b.cap) (cap : C.N ≤ b.cap)
    (hot : WarmRows b C.H u xs) (pos : 0 < u) (table : Timetable C e xs)
    (hx : x < C.N) (hy : y ≤ C.N) (p : Code) :
    ∃ X ∈ xs, Common C (width e) x y X ∧
      Work b p (.fn dueBody) (digitKey C.H u xs x C.H) (.num X) (levelCount C.H u) := by
  obtain ⟨t,m,lo,_⟩ := table.2 x y hx hy
  have hi := table.1 _ m
  have whole : InBand 0 (0+width C.H) t := ⟨Nat.zero_le _,by rw [Nat.zero_add]; exact hi⟩
  have eq := aligned_base (zero_aligned _) whole (width_pos _)
  have span : InBand (baseAt (width C.H) t) (baseAt (width C.H) t+width C.H) x := by
    rw [eq,Nat.zero_add]; exact ⟨Nat.zero_le _,hx⟩
  obtain ⟨X,h,r⟩ := dueRun one cap hot pos hx ⟨t,m,lo,hi⟩ C.H (Nat.le_refl _) ⟨t,m,span⟩ p
  exact ⟨X,h.1,dueCommon table hx hy h,r⟩

end RangeLIS.Blocks
