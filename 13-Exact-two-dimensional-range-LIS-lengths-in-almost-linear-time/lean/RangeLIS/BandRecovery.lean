module

public import RangeLIS.Routes

@[expose] public section

/-!
An envelope for a band of first letters is a score on a shorter suffix.
The first jump and the total mass identify one suitable suffix row and floor.
This permits both sides of a cut to supply single preprocessed profiles.
-/

namespace RangeLIS.Blocks
open Code

variable {w v : List Nat} {S : Strip} {p q x y z H N r g : Nat}

/-- Splitting the allowed starts leaves the unrestricted upper band. -/
theorem all_starts (w : List Nat) (pq : p ≤ q) (i : Nat) :
    score w p i = max (env w p q i) (score w q i) := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    by_cases pz : p < z
    · rw [start_here pz,ih,env]
      by_cases zq : z ≤ q
      · rw [ite_eq_left ⟨pz,zq⟩,score,ite_eq_right (by omega)]
        omega
      · rw [ite_eq_right (by omega),start_here (by omega : q < z)]
        omega
    · rw [score,ite_eq_right (by omega),env,ite_eq_right (by omega),ih,score,ite_eq_right (by omega)]
      omega

theorem earliest_start (w : List Nat) (a : p < z) (b : z ≤ q) :
    env (z::w) p q = score (z::w) p := by
  funext i
  rw [start_here a,all_starts w (Nat.le_trans (Nat.le_of_lt a) b),env,ite_eq_left ⟨a,b⟩]
  have le : score w q i ≤ start z w i := by
    by_cases ok : z ≤ i
    · have h := score_mono (List.Sublist.refl w) b (Nat.le_refl i)
      rw [start,ite_eq_left ok]
      omega
    rw [cap_zero w (by omega : i ≤ q)]
    exact Nat.zero_le _
  omega

theorem shorter (w : List Nat) (p q : Nat) :
    ∃ u v, w = u ++ v ∧ env w p q = score v p := by
  induction w with
  | nil => exact ⟨[],[],rfl,rfl⟩
  | cons z w ih =>
    by_cases ok : p < z ∧ z ≤ q
    · exact ⟨[],z::w,rfl,earliest_start w ok.1 ok.2⟩
    obtain ⟨u,v,h,e⟩ := ih
    refine ⟨z::u,v,by rw [h,List.cons_append],?_⟩
    funext i
    rw [env,ite_eq_right ok,e]

theorem tight_floor (le : p ≤ y) (empty : score w p y = 0) :
    score w p = score w y := by
  funext i
  induction w with
  | nil => rfl
  | cons z w ih =>
    rw [score] at empty
    have gap : ¬(p < z ∧ z ≤ y) := by
      intro hz
      rw [ite_eq_left hz] at empty
      omega
    have eq : (p < z ∧ z ≤ i) ↔ (y < z ∧ z ≤ i) := by omega
    rw [score,score,ih (by omega)]
    simp only [eq]

theorem suffix_row (size : S.last ≤ S.word.length) (h : S.row x = w ++ v) :
    v.length ≤ x ∧ S.row v.length = v := by
  let s := max S.first (S.last-x)
  have len := congrArg List.length h
  rw [Strip.row,part_length size,List.length_append] at len
  change S.last-s = _ at len
  refine ⟨by unfold s at *; omega,?_⟩
  rw [Strip.row,part]
  have same : (S.word.take S.last).drop (s+w.length) = v := by
    rw [←List.drop_drop]
    change (S.row x).drop _ = _
    rw [h,List.drop_left]
  by_cases fit : s ≤ S.last
  · have hi : S.first ≤ s := Nat.le_max_left ..
    rw [show max S.first (S.last-v.length) = s+w.length by omega,same]
  have hi : S.last < S.first := by unfold s at *; omega
  have nil : v = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [nil,List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]

theorem score_older (S : Strip) (h : x ≤ z) (y t : Nat) :
    score (S.row x) y t ≤ score (S.row z) y t := by
  obtain ⟨u,e⟩ := S.append h
  rw [e]
  exact score_mono (List.sublist_append_right ..) (Nat.le_refl _) (Nat.le_refl _)

/-- With a fixed floor, equal totals on nested suffixes force agreement
at every earlier cap. -/
theorem pin_row (h : x ≤ z) (le : score (S.row z) y N ≤ score (S.row x) y N)
    (i : Nat) (hi : i ≤ N) : score (S.row x) y i = score (S.row z) y i := by
  have a := score_older S h y i
  obtain ⟨u,e⟩ := S.append h
  by_cases yi : y ≤ i
  · have b := score_rising u (S.row x) (Nat.le_refl y) i N yi hi
    rw [←e] at b
    omega
  rw [cap_zero _ (by omega : i ≤ y),cap_zero _ (by omega : i ≤ y)]

theorem restore_band (size : S.last ≤ S.word.length)
    (row : x < N) (positive : 0 < env (S.row x) p q N)
    (first : First (fun i => 0 < env (S.row x) p q (i+1)) 0 N y)
    (atRow : First (fun j => env (S.row x) p q N ≤ score (S.row j) y N) 0 N r) :
    p ≤ y ∧ y < N ∧ r ≤ x ∧ ∀ i, i ≤ N → env (S.row x) p q i = score (S.row r) y i := by
  obtain ⟨u,v,h,eq⟩ := shorter (S.row x) p q
  obtain ⟨lim,hv⟩ := suffix_row size h
  rw [eq] at positive first atRow ⊢
  have below : y < N := by
    by_cases no : N ≤ y
    · have a := first.skip (N-1) (Nat.zero_le _) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at a
      omega
    omega
  have left : p ≤ y := by
    have b := first.hit below
    by_cases no : y < p
    · rw [cap_zero v no] at b
      omega
    omega
  have e : score v p y = 0 := by
    cases y with
    | zero => exact cap_zero v (by omega)
    | succ y =>
      have := first.skip y (Nat.zero_le _) (Nat.lt_succ_self _)
      omega
  rw [tight_floor left e] at atRow ⊢
  have rle : r ≤ v.length := by
    by_cases no : v.length < r
    · have := atRow.skip _ (Nat.zero_le _) no
      rw [hv] at this
      omega
    omega
  have hit := atRow.hit (by omega)
  refine ⟨left,below,by omega,fun i hi => ?_⟩
  have ans := pin_row (S := S) (y := y) (N := N) rle (by rw [hv]; exact hit) i hi
  rw [hv] at ans
  exact ans.symm

def recoverArgs (H : Nat) (S : Strip) (v : V) (f : Curve) :=
  V.pair (stripV H S v) (tab H 0 f)

def recovered (H : Nat) (S : Strip) (r y : Nat) :=
  V.pair (.num r) (.pair (.num y) (tab H 0 (S.right r y)))

def capTest := (lit 0).less
  ((arg.L.R.fork ((arg.R.plus (lit 1)).fork arg.L.L.L.L.R.L)).seq readCode)

def rowSum :=
  let st := arg.L.R.L
  let i := st.R.L.larger (st.R.R.minus arg.R)
  (((st.L.fork (i.fork st.R.R)).fork arg.L.L).seq profileCode).L

def rowTest := arg.L.R.R.L.less (rowSum.keep (arg.L.plus (lit 1)))

def firstCap := (arg.fork ((lit 0).fork arg.L.L.L.R.L)).seq (bisectCode capTest)
def firstRow := (arg.fork ((lit 0).fork arg.R.L.L.L.R.L)).seq (bisectCode rowTest)

def recoverEnd :=
  let strip := arg.R.R.L
  let row := arg.L.minimum (strip.L.L.R.L.minus (lit 1))
  let start := strip.R.L.larger (strip.R.R.minus row)
  let data := (strip.L.fork (start.fork strip.R.R)).fork arg.R.L
  let word := data.seq profileCode
  let ext := (word.fork (strip.L.L.L.fork arg.R.L)).seq extendFloorCode
  row.fork (arg.R.L.fork ext)

def recoverBody := firstCap.keep (firstRow.keep recoverEnd)
def recover := Code.fn recoverBody

def recoverSteps (H : Nat) :=
  bisectCost (H+1) (H+1) + (bisectCost (H+1) (searchCost H H) + padCost H) + 1

variable {b : Budget} {ctx : V} {f : Curve}

theorem tabZero (w : List Nat) (p q : Nat) : env w p q 0 = 0 := by
  have h := env_le_score w p q 0
  rw [cap_zero _ (Nat.zero_le p)] at h
  omega

theorem locateFloor (s : Supplied b H S ctx) (up : Up f) (zero : f 0 = 0)
    (small : f (width H) ≤ b.cap) (c : Code) :
    ∃ y, First (fun i => 0 < f (i+1)) 0 (width H) y ∧
      Work b c firstCap (recoverArgs H S ctx f) (.num y) (bisectCost (H+1) (H+1)) := by
  let v := recoverArgs H S ctx f
  have cap := s.capacity
  have t := width_pos H
  have trial : ∀ i, 0 ≤ i → i < width H →
      Tests b (bisectBody capTest) capTest (.pair v (.num i)) (0 < f (i+1)) (H+1) := by
    intro i _ hi
    have a := Work.same b (bisectBody capTest) (.pair v (.num i))
    have inc := a.R.plus (Work.lit (by omega : 1 ≤ b.cap)) (by omega : i+1 ≤ b.cap)
    have rd := read_work (s := 0) (d := H) s.hp up (by rw [Nat.zero_add]; exact small) hi (bisectBody capTest)
    rw [Nat.zero_add,zero,Nat.sub_zero] at rd
    exact (Work.zero.testLT ((a.L.R.fork (inc.fork a.L.L.L.L.R.L)).use rd)).weaken (by omega)
  obtain ⟨y,w,z⟩ := bisect_work (H := H+1) s.hp (Nat.zero_le _) (by omega)
    (by rw [width_next]; omega)
    (fun i j _ le _ h => Nat.lt_of_lt_of_le h (up _ _ (Nat.succ_le_succ le))) capTest c trial
  have a := Work.same b c v
  exact ⟨y,w,(a.fork (Work.zero.fork a.L.L.L.R.L)).use z⟩

def restoreArgs (H : Nat) (S : Strip) (ctx : V) (f : Curve) (y : Nat) :=
  V.pair (.num y) (recoverArgs H S ctx f)

theorem locateRow (s : Supplied b H S ctx) (hi : y ≤ width H) (zero : f 0 = 0) (c : Code) :
    ∃ r, First (fun i => f (width H) ≤ score (S.row i) y (width H)) 0 (width H) r ∧
      Work b c firstRow (restoreArgs H S ctx f y) (.num r) (bisectCost (H+1) (searchCost H H)) := by
  let v := restoreArgs H S ctx f y
  have cap := s.capacity
  have t := width_pos H
  have trial : ∀ i, 0 ≤ i → i < width H →
      Tests b (bisectBody rowTest) rowTest (.pair v (.num i))
        (f (width H) ≤ score (S.row i) y (width H)) (searchCost H H) := by
    intro i _ _
    let p := bisectBody rowTest
    have a := Work.same b p (.pair v (.num i))
    have st := a.L.R.L
    have j := st.R.L.larger (st.R.R.minus a.R)
    have u := ((st.L.fork (j.fork st.R.R)).fork a.L.L).use (s.profile i hi p)
    have e1 : (tab H 0 f).left = V.num (f (width H)) := by simp [mass,zero]
    have e2 : (tab H 0 (score (S.row i) y)).left = V.num (score (S.row i) y (width H)) := by
      simp [mass,cap_zero (S.row i) (Nat.zero_le y)]
    have le := score_lipschitz (S.row i) y (Nat.zero_le (width H))
    rw [cap_zero _ (Nat.zero_le y)] at le
    have bnd := Work.same b p (.pair (.num (score (S.row i) y (width H))) (.pair v (.num i)))
    have plus := bnd.L.plus (Work.lit (by omega : 1 ≤ b.cap)) (by omega)
    have test := (a.L.R.R.L.out e1).testLT ((u.L.out e2).keep plus)
    rw [Nat.lt_succ_iff] at test
    exact test.weaken (by omega)
  obtain ⟨r,w,z⟩ := bisect_work (H := H+1) s.hp (Nat.zero_le _) (by omega)
    (by rw [width_next]; omega)
    (fun i j _ le _ h => Nat.le_trans h (score_older S le y _)) rowTest c trial
  have a := Work.same b c v
  exact ⟨r,w,(a.fork (Work.zero.fork a.R.L.L.L.R.L)).use z⟩

theorem recoverGeneral (s : Supplied b H S ctx) (hf : Up f) (zero : f 0 = 0)
    (small : f (width H) ≤ b.cap) (c : Code) :
    ∃ r y, First (fun i => 0 < f (i+1)) 0 (width H) y ∧
      First (fun i => f (width H) ≤ score (S.row i) y (width H)) 0 (width H) r ∧
      Work b c recover (recoverArgs H S ctx f)
        (recovered H S (min r (width H-1)) y) (recoverSteps H) := by
  obtain ⟨y,floor,run⟩ := locateFloor s hf zero small recoverBody
  obtain ⟨r,first,atRow⟩ := locateRow s floor.stop zero recoverBody
  have cap := s.capacity
  have e := Work.same b recoverBody (V.pair (.num r) (restoreArgs H S ctx f y))
  have st := e.R.R.L
  have m := e.L.minimum (st.L.L.R.L.minus (Work.lit (Nat.le_trans (by decide : 1 ≤ 2) s.hp)))
  let a := min r (width H-1)
  have start := st.R.L.larger (st.R.R.minus m)
  have word := ((st.L.fork (start.fork st.R.R)).fork e.R.L).use (s.profile a floor.stop recoverBody)
  have ext := (word.fork (st.L.L.L.fork e.R.L)).seq
    (build_padded (S.row a) floor.stop (by omega) recoverBody)
  have stage := (m.fork (e.R.L.fork ext)).weaken (show _ ≤ padCost H by unfold padCost; omega)
  exact ⟨r,y,floor,first,Work.enter (run.keep (atRow.keep stage))⟩

theorem recoverRun (s : Supplied b H S ctx) (size : S.last ≤ S.word.length)
    (row : x < width H) (positive : 0 < env (S.row x) p q (width H)) (c : Code) :
    ∃ r y, p ≤ y ∧ y < width H ∧ r ≤ x ∧
      (∀ i, i ≤ width H → env (S.row x) p q i = score (S.row r) y i) ∧
      Work b c recover (recoverArgs H S ctx (env (S.row x) p q)) (recovered H S r y) (recoverSteps H) := by
  let f := env (S.row x) p q
  have cap := s.capacity
  have lim := env_le_score (S.row x) p q (width H)
  have a := score_lipschitz (S.row x) p (Nat.zero_le (width H))
  rw [cap_zero _ (Nat.zero_le p)] at a
  have zero : f 0 = 0 := tabZero _ _ _
  obtain ⟨r,y,floor,found,run⟩ := recoverGeneral s (env_up _ _ _) zero (by omega) c
  obtain ⟨low,high,le,aligned⟩ := restore_band size row positive floor found
  rw [Nat.min_eq_left (by omega : r ≤ width H-1)] at run
  exact ⟨r,y,low,high,le,aligned,run⟩

end RangeLIS.Blocks

/-!
Recover the complete right profile of each band. A handle shared by two
bands can use the same resulting suffix row and floor.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {H x y r p q : Nat} {S : Strip} {b : Budget} {ctx : V} {g : Curve}
  {rs gs : List Curve}

theorem anyBand (data : Supplied b H S ctx) (hg : Up g) (bound : g (width H) ≤ width H)
    (f : Code) :
    ∃ r y, r < width H ∧ y ≤ width H ∧
      Work b f recover (recoverArgs H S ctx g) (recovered H S r y) (recoverSteps H) := by
  let v := fun i => g i-g 0
  have up : Up v := fun a w le => Nat.sub_le_sub_right (hg _ _ le) _
  have eq : tab H 0 g = tab H 0 v := by
    apply (same_tab hg up).mpr
    apply (jumps_eq ..).mpr
    intro j l hi
    have a := hg 0 j (Nat.zero_le _)
    have z := hg j (j+1) (Nat.le_succ _)
    unfold jump v; omega
  have cap := data.capacity
  obtain ⟨i,j,floor,_,run⟩ := recoverGeneral data up (by simp [v]) (by unfold v; omega) f
  unfold recoverArgs
  rw [eq]
  exact ⟨_,j,by have := width_pos H; omega,floor.stop,run⟩

def restoredBody :=
  let head := ((arg.L.fork arg.R.L).seq recover).R.R
  let tail := (arg.L.fork arg.R.R).seq .again
  Code.test arg.R.tag (head.fork tail) (lit 0)

def restored := Code.fn restoredBody

def restoredCost (H n : Nat) := n*(recoverSteps H+1)+1

def SavedBand (b : Budget) (H : Nat) (S : Strip) (ctx : V) (gs : List Curve) (f : Curve) :=
  ∃ r y, Holds H gs (S.right r y) ∧
    ∀ p, Wire b p recover (recoverArgs H S ctx f) (recovered H S r y)

def SavedBands (b : Budget) (H : Nat) (S : Strip) (ctx : V) (rs gs : List Curve) :=
  ∀ f, Holds H rs f → SavedBand b H S ctx gs f

theorem SavedBand.grow {ys : List Curve} (h : SavedBand b H S ctx gs g)
    (le : gs ⊆ ys) : SavedBand b H S ctx ys g := by
  obtain ⟨r,y,v,w⟩ := h
  exact ⟨r,y,growCurves le _ v,w⟩

theorem restoredRun (data : Supplied b H S ctx) (ok : ∀ g ∈ rs, Up g ∧ g (width H) ≤ width H) :
    ∃ gs, gs.length = rs.length ∧ (∀ g ∈ gs, FromStamp S.right H g) ∧
      Work b arg restored (.pair (stripV H S ctx) (line (surface H) rs))
        (line (surface H) gs) (restoredCost H rs.length) ∧
      ∀ c : Budget, c.cap = b.cap →
        Cached c arg restored (.pair (stripV H S ctx) (line (surface H) rs)) →
        SavedBands c H S ctx rs gs := by
  induction rs with
  | nil =>
    have e := Work.same b restoredBody (V.pair (stripV H S ctx) (.num 0))
    exact ⟨[],rfl,by simp,(Work.enter (e.R.atom Work.zero)).weaken (by unfold restoredCost; omega),
      (by intro c ec hot f m; obtain ⟨_,h,_⟩ := m; contradiction)⟩
  | cons x rs ih =>
    obtain ⟨g,h⟩ := ok x (List.mem_cons_self ..)
    obtain ⟨r,y,hr,hy,first⟩ := anyBand data g h restoredBody
    obtain ⟨gs,n,legit,rest,ready⟩ := ih (fun a m => ok a (List.mem_cons_of_mem _ m))
    let V0 := V.pair (stripV H S ctx) (line (surface H) (x::rs))
    have e := Work.same b restoredBody V0
    have a := ((e.L.fork e.R.L).use first).R.R
    have t := (e.L.fork e.R.R).use rest.again
    refine ⟨S.right r y::gs,by simp [n],?_,Work.weaken (Work.enter (e.R.node (a.fork t))) ?_,?_⟩
    · intro z m
      rcases List.mem_cons.mp m with rfl|v
      · exact ⟨_,_,hr,hy,rfl⟩
      exact legit _ v
    · unfold restoredCost
      rw [List.length_cons,Nat.succ_mul]; omega
    intro c eq hot f m
    have w := Work.same c restoredBody V0
    obtain ⟨l,r'⟩ := (hot.body.node w.R).fork
    obtain ⟨z,hz,he⟩ := m
    rcases List.mem_cons.mp hz with rfl|t
    · have step := (l.before.before.after (w.L.fork w.R.L)).result first eq
      refine ⟨r,y,⟨_,List.mem_cons_self ..,rfl⟩,?_⟩
      intro p
      unfold surface at he
      unfold recoverArgs; rw [←he]
      exact step.reframe
    exact (ready c eq (r'.after (w.L.fork w.R.R)).unroll f ⟨z,t,he⟩).grow
      (List.subset_cons_of_subset _ (List.Subset.refl _))

theorem SavedBands.realize (m : SavedBands b H S ctx rs gs)
    (data : Supplied b H S ctx) (size : S.last ≤ S.word.length)
    (row : x < width H) (positive : 0 < env (S.row x) p q (width H))
    (inList : Holds H rs (env (S.row x) p q)) :
    ∃ r y, p ≤ y ∧ y < width H ∧ r ≤ x ∧
      (∀ i, i ≤ width H → env (S.row x) p q i = score (S.row r) y i) ∧
      Holds H gs (S.right r y) ∧
      ∀ f, Wire b f recover (recoverArgs H S ctx (env (S.row x) p q)) (recovered H S r y) := by
  obtain ⟨r,y,holds,wire⟩ := m _ inList
  obtain ⟨a,z,lo,hi,le,e,run⟩ := recoverRun data size row positive arg
  have eq := (wire arg).unique run
  have : r = a := V.num.inj (V.pair.inj eq).1
  have : y = z := V.num.inj (V.pair.inj (V.pair.inj eq).2).1
  subst a z
  exact ⟨_,_,lo,hi,le,e,holds,wire⟩

end RangeLIS.Blocks
