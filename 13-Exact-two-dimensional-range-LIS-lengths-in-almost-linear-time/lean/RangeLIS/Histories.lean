module

public import RangeLIS.Tables

@[expose] public section

/-!
Persistent arrays, grouped first letters, and building all suffix versions.
-/

/-! A binary array with implicit zero subtrees. Keys are zero based. -/

namespace RangeLIS
open Code

def fetch : Nat → V → Nat → V
  | 0, v, _ => v
  | h+1, v, k =>
    if k < width h then fetch h v.left k else fetch h v.right (k-width h)

def writeAt : Nat → V → Nat → V → V
  | 0, _, _, y => y
  | h+1, v, k, y =>
    if k < width h then .pair (writeAt h v.left k y) v.right
    else .pair v.left (writeAt h v.right (k-width h) y)

def readArgs (H : Nat) (v : V) (i : Nat) := V.pair v (.pair (.num i) (.num (width H)))
def writeArgs (H : Nat) (v : V) (i : Nat) (z : V) := V.pair (readArgs H v i) z

def fetchBody : Code :=
  let v := arg.L
  let i := arg.R.L
  let m := arg.R.R.quot (.lit 2)
  .test m
    (.test (i.less m)
      ((v.L.fork (i.fork m)).seq .again)
      ((v.R.fork ((i.minus m).fork m)).seq .again)) v

def writeBody : Code :=
  let v := arg.L.L
  let i := arg.L.R.L
  let m := arg.L.R.R.quot (.lit 2)
  .test m
    (.test (i.less m)
      (.fork (((v.L.fork (i.fork m)).fork arg.R).seq .again) v.R)
      (.fork v.L (((v.R.fork ((i.minus m).fork m)).fork arg.R).seq .again))) arg.R

def fetchCode : Code := .fn fetchBody
def writeCode : Code := .fn writeBody

theorem fetch_same (H : Nat) (v : V) (i : Nat) (z : V) :
    fetch H (writeAt H v i z) i = z := by
  induction H generalizing i v with
  | zero => rfl
  | succ h ih =>
    rw [writeAt,fetch]
    split <;> simp only [V.left,V.right] <;> exact ih _ _

theorem fetch_other {H i j : Nat} (v z : V)
    (hi : i < width H) (hj : j < width H) (ne : i ≠ j) :
    fetch H (writeAt H v i z) j = fetch H v j := by
  induction H generalizing v i j with
  | zero => rw [width_zero] at hi hj; omega
  | succ h ih =>
    rw [width_next] at hi hj
    rw [writeAt, fetch, fetch]
    split <;> split
    · exact ih _ (by omega) (by omega) (by omega)
    · rfl
    · rfl
    · exact ih _ (by omega) (by omega) (by omega)

variable {b : Budget}

theorem fetch_work (hp : 2 ≤ b.cap) (p : Code) (H : Nat) (v : V) (i : Nat) :
    Work b p fetchCode (readArgs H v i) (fetch H v i) (H+1) := by
  induction H generalizing i v with
  | zero =>
    have e := Work.same b fetchBody (readArgs 0 v i)
    apply Work.enter
    exact (e.R.R.quot (Work.lit hp)).iszero e.L
  | succ h ih =>
    have e := Work.same b fetchBody (readArgs (h+1) v i)
    have m := (e.R.R.quot (Work.lit hp)).out (congrArg V.num (width_half h))
    apply Work.enter
    apply m.nz (Nat.ne_of_gt (width_pos _))
    rw [fetch]
    by_cases k : i < width h
    · rw [ite_eq_left k]
      exact e.R.L.lt m k ((e.L.L.fork (e.R.L.fork m)).use (ih _ _).again)
    · rw [ite_eq_right k]
      exact e.R.L.ge m (Nat.le_of_not_lt k)
        ((e.L.R.fork ((e.R.L.minus m).fork m)).use (ih _ _).again)

theorem write_work (hp : 2 ≤ b.cap) (p : Code) (H : Nat) (v : V) (i : Nat) (z : V) :
    Work b p writeCode (writeArgs H v i z) (writeAt H v i z) (H+1) := by
  induction H generalizing i v with
  | zero =>
    have e := Work.same b writeBody (writeArgs 0 v i z)
    apply Work.enter
    exact (e.L.R.R.quot (Work.lit hp)).iszero e.R
  | succ h ih =>
    have e := Work.same b writeBody (writeArgs (h+1) v i z)
    have m := (e.L.R.R.quot (Work.lit hp)).out (congrArg V.num (width_half h))
    apply Work.enter
    apply m.nz (Nat.ne_of_gt (width_pos _))
    rw [writeAt]
    by_cases k : i < width h
    · rw [ite_eq_left k]
      have r := ((e.L.L.L.fork (e.L.R.L.fork m)).fork e.R).use (ih _ _).again
      exact e.L.R.L.lt m k (r.fork e.L.L.R)
    · rw [ite_eq_right k]
      have r := ((e.L.L.R.fork ((e.L.R.L.minus m).fork m)).fork e.R).use (ih _ _).again
      apply e.L.R.L.ge m (Nat.le_of_not_lt k)
      exact (e.L.L.L.fork r).weaken (by omega)

end RangeLIS

/-! Access to an input array by index. -/

namespace RangeLIS
open Code

def fillArgs (H i : Nat) (A : List Nat) : V :=
  .pair (.pair (.num (width H)) (.num i)) (pack A)

def Indexed (H : Nat) (F : V) (A : List Nat) : Prop :=
  ∀ i x, A[i]? = some x → fetch H F i = .num x

variable {H i x n : Nat} {b : Budget} {A : List Nat} {F C : V}

theorem Bounded.lift {N : Nat} (h : Bounded n A) (le : n ≤ N) : Bounded N A :=
  fun y hy => ⟨(h y hy).1,Nat.le_trans (h y hy).2 le⟩

end RangeLIS

/-! Two views of an indexed word. The reverse view complements values and
uses the actual length to reverse indices, including with padding. -/

namespace RangeLIS
open Code

def view (H rev : Nat) (v : V) :=
  V.pair (.num (width H)) (.pair (.num rev) v)

def accessCode : Code :=
  let N := arg.L.L
  let rev := arg.L.R.L
  let v := arg.L.R.R
  let i := arg.R
  let get := fun j : Code => (v.fork (j.fork N)).seq fetchCode
  .test rev ((N.plus (.lit 1)).minus (get ((rev.minus (.lit 1)).minus i))) (get i)

def Reader (H : Nat) (v : V) (A : List Nat) : Prop :=
  ∀ {b : Budget}, width H+1 ≤ b.cap → ∀ (p : Code) (i x : Nat), A[i]? = some x →
    Work b p accessCode (.pair v (.num i)) (.num x) (H+1)

variable {H : Nat} {F : V} {A : List Nat}

theorem Indexed.forward (h : Indexed H F A) : Reader H (view H 0 F) A := by
  intro b hp p i x e
  have two : 2 ≤ b.cap := by have := width_pos H; omega
  have w := Work.same b p (.pair (view H 0 F) (.num i))
  exact w.L.R.L.iszero ((w.L.R.R.fork (w.R.fork w.L.L)).use
    ((fetch_work two p H F i).out (h _ _ e)))

theorem Indexed.backward (h : Indexed H F A) :
    Reader H (view H A.length F) (reflect (width H) A) := by
  intro b hp p i x e
  have hi := (List.getElem?_eq_some_iff.mp e).choose
  rw [reflect_length] at hi
  rw [reflect,List.getElem?_map,List.getElem?_reverse hi] at e
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp e
  have two : 2 ≤ b.cap := by have := width_pos H; omega
  have one : 1 ≤ b.cap := by omega
  have w := Work.same b p (.pair (view H A.length F) (.num i))
  have idx := (w.L.R.L.minus (Work.lit one)).minus w.R
  have get := (w.L.R.R.fork (idx.fork w.L.L)).use
    ((fetch_work two p H F (A.length-1-i)).out (h _ _ hy))
  apply w.L.R.L.nz (by omega : A.length ≠ 0)
  exact (((w.L.L.plus (Work.lit one) hp).fork get).seq (Work.op .sub)).weaken (by omega)

end RangeLIS

/-! A single forward array suffices. Reverse reads use index arithmetic
and the complement map, with no additional array or transposed data. -/

namespace RangeLIS
open Code

def bufferBody : Code :=
  let n := arg.L.L
  let i := arg.L.R
  let next := ((n.fork (i.plus (lit 1))).fork arg.R.R).seq .again
  .test arg.R.tag (((next.fork (i.fork n)).fork arg.R.L).seq writeCode) (lit 0)

def bufferCode := Code.fn bufferBody

def bufferCost (H n : Nat) := n*(H+2)+1

def Buffered (H i : Nat) (A : List Nat) (F : V) :=
  ∀ j y, A[j]? = some y → fetch H F (i+j) = .num y

variable {H i x n : Nat} {b : Budget} {A : List Nat} {F : V}

theorem Buffered.step (h : Buffered H (i+1) A F) (hi : i+(x::A).length ≤ width H) :
    Buffered H i (x::A) (writeAt H F i (.num x)) := by
  intro j y hit
  rw [List.length_cons] at hi
  cases j with
  | zero =>
    simp only [List.getElem?_cons_zero,Option.some.injEq] at hit
    subst y
    exact fetch_same ..
  | succ j =>
    rw [List.getElem?_cons_succ] at hit
    have ix := (List.getElem?_eq_some_iff.mp hit).choose
    rw [fetch_other F _ (by omega) (by omega) (by omega),show i+j.succ = i+1+j by omega]
    exact h _ _ hit

theorem buffer_work (hp : width H + 1 ≤ b.cap) (p : Code) (hi : i+A.length ≤ width H) :
    ∃ F, Buffered H i A F ∧ Work b p bufferCode (fillArgs H i A) F (bufferCost H A.length) := by
  have hw := width_pos H
  have one : 1 ≤ b.cap := by omega
  have two : 2 ≤ b.cap := by omega
  induction A generalizing i with
  | nil =>
    have e := Work.same b bufferBody (fillArgs H i [])
    refine ⟨.num 0,by simp [Buffered],?_⟩
    rw [bufferCost,List.length_nil,Nat.zero_mul]
    apply Work.enter
    exact e.R.atom Work.zero
  | cons x A ih =>
    have hi' := hi
    rw [List.length_cons] at hi'
    obtain ⟨F,h,call⟩ := ih (i := i+1) (by omega)
    have e := Work.same b bufferBody (fillArgs H i (x::A))
    have step := ((e.L.L.fork (e.L.R.plus (Work.lit one) (by omega : i+1 ≤ b.cap))).fork e.R.R).use
      call.again
    have write := ((step.fork (e.L.R.fork e.L.L)).fork e.R.L).seq
      (write_work two bufferBody H F i (.num x))
    refine ⟨_,h.step hi,?_⟩
    rw [bufferCost,List.length_cons,Nat.succ_mul]
    apply Work.enter
    exact e.R.node (write.weaken (by unfold bufferCost; omega))

theorem forward_work (hp : width H + 1 ≤ b.cap) (p : Code)
    (perm : Permutation n A) (hn : n ≤ width H) :
    ∃ F, Indexed H F A ∧ Work b p bufferCode (fillArgs H 0 A) F (bufferCost H n) := by
  obtain ⟨F,h,k⟩ := buffer_work hp p (i := 0) (A := A) (by rw [Nat.zero_add,perm.size]; exact hn)
  rw [perm.size] at k
  exact ⟨F,fun j y hit => by simpa only [Nat.zero_add] using h j y hit,k⟩

end RangeLIS

/-! The outer tree is indexed by the value of the first selected letter. -/

namespace RangeLIS
open Code

def summary (H : Nat) (w : List Nat) (s d : Nat) :=
  tab H 0 (env w s (s+width d))

def index (H : Nat) (w : List Nat) : Nat → Nat → V
  | s, 0 => .pair (summary H w s 0) (.num 0)
  | s, d+1 => .pair (summary H w s (d+1))
      (.pair (index H w s d) (index H w (s+width d) d))

def Ready (H : Nat) (U : Pool) (w : List Nat) : Nat → Nat → Prop
  | s, 0 => Held U H 0 (env w s (s+width 0))
  | s, d+1 => Held U H 0 (env w s (s+width (d+1))) ∧
      Ready H U w s d ∧ Ready H U w (s+width d) d

def combineCode : Code :=
  (((lit 0).fork arg.L).fork ((lit 0).fork arg.R)).seq spliceCode

def baseBody : Code :=
  .test arg.L
    ((((arg.L.minus (.lit 1)).fork arg.R).seq .again).keep (arg.R.R.fork (arg.L.fork arg.L)))
    (arg.R.fork (.lit 0))

def baseCode : Code := .fn baseBody

def emptyTab (H : Nat) := tab H 0 (fun _ => 0)

variable {H d s i j a : Nat} {w : List Nat} {U W : Pool} {b : Budget} {p : Code}

@[simp] theorem index_summary (H w s d) : (index H w s d).left = summary H w s d :=
  by cases d <;> rfl

theorem Ready.root (h : Ready H U w s d) : Held U H 0 (env w s (s+width d)) := by
  cases d
  · exact h
  · exact h.1

theorem Ready.mono (h : Ready H U w s d) (sub : U ⊆ W) : Ready H W w s d := by
  induction d generalizing s with
  | zero => exact h.root.mono sub
  | succ d ih => exact ⟨h.root.mono sub,ih h.2.1,ih h.2.2⟩

theorem Ready.extend (h : Ready H U w s d) (L : Pool) : Ready H (L++U) w s d :=
  h.mono (List.subset_append_right _ _)

theorem Ready.empty (H U s d) : Ready H U [] s d := by
  induction d generalizing s with
  | zero => exact Held.constant _ _ _
  | succ d ih => exact ⟨Held.constant ..,ih _,ih _⟩

theorem env_fits (h : w.length ≤ b.cap) (i j : Nat) : Fits b (env w i j) :=
  fun t => Nat.le_trans (env_le_score w i j t) (Nat.le_trans (score_length ..) h)

theorem combine_work (len : w.length ≤ b.cap) (ij : i ≤ j) (ja : j ≤ a)
    (left : Held U H 0 (env w i j)) (right : Held U H 0 (env w j a)) (p : Code) :
    Work b p combineCode (.pair (tab H 0 (env w i j)) (tab H 0 (env w j a)))
      (tab H 0 (env w i a)) (H+1) ∧ Extended U H 0 (env w i a) (H+1) := by
  have eq : upper (env w i j) (env w j a) = env w i a :=
    funext fun t => (env_split w ij ja t).symm
  obtain ⟨e,d⟩ := splice_work (env_up w i j) (env_up w j a) (env_fits len i j) (env_fits len j a)
    (env_cross w i j a) (by simp) left right p
  rw [eq] at e d
  simp only [spliceArgs,env_zero] at e
  have h := Work.same b p (.pair (tab H 0 (env w i j)) (tab H 0 (env w j a)))
  exact ⟨((Work.zero.fork h.left).fork (Work.zero.fork h.right)).use e,d⟩

theorem base_same (H s t d : Nat) : index H [] s d = index H [] t d := by
  induction d generalizing s t with
  | zero => rfl
  | succ d ih =>
    rw [index,index,ih s t,ih (s+width d) (t+width d)]
    rfl

theorem base_work (hp : 1 ≤ b.cap) (H s d : Nat) (p : Code) :
    Work b p baseCode (.pair (.num d) (emptyTab H)) (index H [] s d) (d+1) := by
  induction d with
  | zero =>
    have e := Work.same b baseBody (.pair (.num 0) (emptyTab H))
    apply Work.enter
    exact e.left.iszero (e.right.fork Work.zero)
  | succ d ih =>
    have e := Work.same b baseBody (.pair (.num (d+1)) (emptyTab H))
    have z := ((e.left.minus (Work.lit hp)).fork e.right).use ih.again
    have h := Work.same b baseBody (.pair (index H [] s d) (.pair (.num (d+1)) (emptyTab H)))
    apply Work.enter
    apply e.left.nz (by omega)
    exact z.keep (h.right.right.fork (h.left.fork (h.left.out (base_same ..))))

theorem untouched (h : ¬(i < a ∧ a ≤ j)) : env (a::w) i j = env w i j := by
  funext t
  rw [env,ite_eq_right h]

theorem index_skip (H : Nat) (w : List Nat) (out : ¬(s < a ∧ a ≤ s+width d)) :
    index H (a::w) s d = index H w s d := by
  induction d generalizing s with
  | zero =>
    rw [index,index]
    unfold summary
    rw [untouched out]
  | succ d ih =>
    have z := width_next d
    rw [index,index, ih (s := s) (by omega), ih (s := s+width d) (by omega)]
    unfold summary
    rw [untouched out]

theorem Ready.skip (h : Ready H U w s d) (out : ¬(s < a ∧ a ≤ s+width d)) :
    Ready H U (a::w) s d := by
  induction d generalizing s with
  | zero =>
    rw [Ready,untouched out]
    exact h
  | succ d ih =>
    have z := width_next d
    rw [Ready,untouched out]
    exact ⟨h.1,ih h.2.1 (by omega),ih h.2.2 (by omega)⟩

end RangeLIS

namespace RangeLIS
open Code

/-- Collect the summary above a given floor. The threshold is local
to the subtree and the last argument is the shared zero table. -/
def gatherArgs (v : V) (k n H : Nat) :=
  V.pair v (.pair (.num k) (.pair (.num n) (emptyTab H)))

def gatherBody : Code :=
  let root := arg.L
  let k := arg.R.L
  let half := arg.R.R.L.quot (.lit 2)
  let z := arg.R.R.R
  let rest := half.fork z
  let first := (root.R.L.fork (k.fork rest)).seq .again
  let second := (root.R.R.fork ((k.minus half).fork rest)).seq .again
  .test k
    (.test root.R.tag
      (.test (k.less half) ((first.fork root.R.R.L).seq combineCode) second) z) root.L

def gatherCode : Code := .fn gatherBody

def searchCost (H d : Nat) := (H+2)*(d+1)

theorem searchCost_next (H d) :
    searchCost H (d+1) = searchCost H d + (H+1) + 1 := by
  unfold searchCost
  rw [Nat.mul_succ]
  omega

theorem searchCost_pos (H d) : 1 ≤ searchCost H d := by
  unfold searchCost
  rw [Nat.mul_succ]
  omega

variable {H d s a : Nat} {w : List Nat} {U : Pool} {b : Budget}

theorem gather_work (len : w.length ≤ b.cap) (hp : 2 ≤ b.cap)
    (lo : s ≤ a) (hi : a ≤ s+width d) (old : Ready H U w s d) (p : Code) :
    Work b p gatherCode (gatherArgs (index H w s d) (a-s) (width d) H)
      (tab H 0 (env w a (s+width d))) (searchCost H d) ∧
    Extended U H 0 (env w a (s+width d)) (searchCost H d) := by
  induction d generalizing s with
  | zero =>
    have e := Work.same b gatherBody (gatherArgs (index H w s 0) (a-s) (width 0) H)
    have h := searchCost_pos H 0
    by_cases same : s = a
    · subst a
      refine ⟨?_,old.root.extendZero _⟩
      rw [Nat.sub_self] at e ⊢
      exact ((e.R.L.iszero (q := _) e.L.L).enter).weaken h
    · have eq : env w a (s+width 0) = fun _ => 0 := by
        rw [width_zero]
        exact funext (env_empty w (by omega : s+1 ≤ a))
      rw [eq]
      refine ⟨?_,(Held.constant H 0 U).extendZero _⟩
      apply Work.weaken _ h
      apply Work.enter
      exact e.R.L.nz (by omega) (e.L.R.atom e.R.R.R)
  | succ d ih =>
    have e := Work.same b gatherBody
      (gatherArgs (index H w s (d+1)) (a-s) (width (d+1)) H)
    have hw := width_next d
    have hpw := width_pos d
    have pos := searchCost_pos H (d+1)
    by_cases same : s = a
    · subst a
      refine ⟨?_,old.root.extendZero _⟩
      rw [Nat.sub_self] at e ⊢
      apply Work.weaken _ pos
      apply Work.enter
      exact e.R.L.iszero e.L.L
    have m := (e.R.R.L.quot (Work.lit hp)).out (congrArg V.num (width_half d))
    have part := m.fork e.R.R.R
    by_cases left : a-s < width d
    · obtain ⟨recurs,L,lc,lh⟩ := ih lo (by omega) old.2.1
      have r := old.2.2.root.extend L
      obtain ⟨c,K,kc,kh⟩ := combine_work len (by omega) (Nat.le_add_right _ _) lh r gatherBody
      have step := (e.L.R.L.fork (e.R.L.fork part)).use recurs.again
      have endpos : s+width d + width d = s+width (d+1) := by omega
      rw [← endpos, searchCost_next]
      refine ⟨?_,K++L,by rw [List.length_append]; omega,by rwa [List.append_assoc]⟩
      apply Work.enter
      apply e.R.L.nz (by omega)
      apply e.L.R.node
      exact e.R.L.lt m left ((step.fork (e.L.R.R.L.out (index_summary H w (s+width d) d))).seq c)
    · obtain ⟨recurs,L,lc,lh⟩ := ih (s := s+width d) (by omega) (by omega) old.2.2
      have k := (e.R.L.minus m).out (congrArg V.num (show a-s-width d = a-(s+width d) by omega))
      have step := (e.L.R.R.fork (k.fork part)).use recurs.again
      have endpos : s+width d + width d = s+width (d+1) := by omega
      rw [← endpos, searchCost_next]
      refine ⟨?_,L,by omega,lh⟩
      apply Work.enter
      apply e.R.L.nz (by omega)
      apply e.L.R.node
      exact e.R.L.ge m (by omega) (step.weaken (by omega))

theorem query_work (len : w.length ≤ b.cap) (hp : 2 ≤ b.cap)
    (hi : a ≤ width H) (bd : ∀ x ∈ w, x ≤ width H)
    (old : Ready H U w 0 H) (p : Code) :
    Work b p gatherCode (gatherArgs (index H w 0 H) a (width H) H)
      (tab H 0 (score w a)) (searchCost H H) ∧
    Extended U H 0 (score w a) (searchCost H H) := by
  have h := gather_work len hp (Nat.zero_le a) (by simpa using hi) old p
  have eq : env w a (width H) = score w a := funext (env_score bd a)
  simpa only [Nat.sub_zero,Nat.zero_add,eq] using h

end RangeLIS

namespace RangeLIS
open Code

def glueCode : Code := .fork ((arg.L.L.fork arg.R.L).seq combineCode) arg

def replaceArgs (v : V) (k n : Nat) (row : V) :=
  V.pair v (.pair (.num k) (.pair (.num n) row))

def replaceBody : Code :=
  let root := arg.L
  let k := arg.R.L
  let half := arg.R.R.L.quot (.lit 2)
  let row := arg.R.R.R
  let rest := half.fork row
  let first := (root.R.L.fork (k.fork rest)).seq .again
  let second := (root.R.R.fork ((k.minus half).fork rest)).seq .again
  .test root.R.tag
    ((.test (half.less k) (root.R.L.fork second) (first.fork root.R.R) : Code).seq glueCode)
    (row.fork (.lit 0))

def replaceCode : Code := .fn replaceBody

/-- Prepend a letter. The input contains the index, key, full width
and the zero table. A predecessor query constructs the continuation. -/
def prependCode : Code :=
  let old := arg.L
  let key := arg.R.L
  let size := arg.R.R.L
  let row := ((arg.seq gatherCode).fork (key.fork size)).seq setCode
  (old.fork (key.fork (size.fork row))).seq replaceCode

def addCost (H : Nat) := searchCost H H + (H+1) + searchCost H H

variable {H d s x : Nat} {w : List Nat} {U : Pool} {b : Budget}

theorem glue_work (len : w.length ≤ b.cap)
    (l : Ready H U w s d) (r : Ready H U w (s+width d) d) (p : Code) :
    Work b p glueCode (.pair (index H w s d) (index H w (s+width d) d))
      (index H w s (d+1)) (H+1) ∧
    ∃ K : Pool, K.length ≤ H+1 ∧ Ready H (K++U) w s (d+1) := by
  have e := Work.same b p (.pair (index H w s d) (index H w (s+width d) d))
  obtain ⟨c,K,k,h⟩ := combine_work len (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    l.root r.root p
  have a := (e.left.L.out (index_summary ..)).fork (e.right.L.out (index_summary ..))
  have z := (a.use c).fork e
  have en : s+width d+width d = s+width (d+1) := by rw [width_next,Nat.add_assoc]
  rw [en] at z h
  exact ⟨z,K,k,h,l.extend K,r.extend K⟩

theorem replace_work (len : (x::w).length ≤ b.cap) (hp : 2 ≤ b.cap)
    (lo : s < x) (hi : x ≤ s+width d) (old : Ready H U w s d)
    (row : Held U H 0 (start x w)) (p : Code) :
    Work b p replaceCode
      (replaceArgs (index H w s d) (x-s) (width d) (tab H 0 (start x w)))
      (index H (x::w) s d) (searchCost H d) ∧
    ∃ K : Pool, K.length ≤ searchCost H d ∧ Ready H (K++U) (x::w) s d := by
  induction d generalizing s with
  | zero =>
    rw [width_zero] at hi
    have eq : env (x::w) s (s+width 0) = start x w := by
      have hx : x = s+1 := by omega
      rw [hx,width_zero]
      exact funext (env_leaf w s)
    have e := Work.same b replaceBody
      (replaceArgs (index H w s 0) (x-s) (width 0) (tab H 0 (start x w)))
    refine ⟨?_,[],Nat.zero_le _,?_⟩
    · rw [show index H (x::w) s 0 = .pair (summary H (x::w) s 0) (.num 0) by rfl,summary,eq]
      apply Work.weaken _ (searchCost_pos ..)
      apply Work.enter
      exact e.L.R.atom (e.R.R.R.fork Work.zero)
    · rw [Ready,eq]
      exact row
  | succ d ih =>
    have e := Work.same b replaceBody
      (replaceArgs (index H w s (d+1)) (x-s) (width (d+1)) (tab H 0 (start x w)))
    have m := (e.R.R.L.quot (Work.lit hp)).out (congrArg V.num (width_half d))
    have rest := m.fork e.R.R.R
    have hw := width_next d
    rw [searchCost_next]
    by_cases go : width d < x-s
    · obtain ⟨r,L,li,ri⟩ := ih (s := s+width d) (by omega) (by omega) old.2.2
      have out : ¬(s < x ∧ x ≤ s+width d) := by omega
      obtain ⟨g,K,ki,h⟩ := glue_work len ((old.2.1.skip out).extend L) ri replaceBody
      have k := (e.R.L.minus m).out (congrArg V.num (show x-s-width d = x-(s+width d) by omega))
      have v := (e.L.R.R.fork (k.fork rest)).use r.again
      have u := e.L.R.L.out (index_skip H w out).symm
      refine ⟨?_,K++L,by rw [List.length_append]; omega,by rwa [List.append_assoc]⟩
      apply Work.enter
      apply e.L.R.node
      apply Work.seq _ g
      exact m.lt e.R.L go (by simpa using u.fork v)
    · obtain ⟨l,L,li,le⟩ := ih lo (by omega) old.2.1
      have out : ¬(s+width d < x ∧ x ≤ s+width d+width d) := by omega
      obtain ⟨g,K,ki,h⟩ := glue_work len le ((old.2.2.skip out).extend L) replaceBody
      have v := (e.L.R.L.fork (e.R.L.fork rest)).use l.again
      have u := e.L.R.R.out (index_skip H w out).symm
      refine ⟨?_,K++L,by rw [List.length_append]; omega,by rwa [List.append_assoc]⟩
      apply Work.enter
      apply e.L.R.node
      apply Work.seq _ g
      exact m.ge e.R.L (by omega) (v.fork u)

theorem prepend_work (len : (x::w).length ≤ b.cap) (hp : 2 ≤ b.cap)
    (lo : 0 < x) (hi : x ≤ width H) (bd : ∀ y ∈ w, y ≤ width H)
    (old : Ready H U w 0 H) (p : Code) :
    Work b p prependCode (gatherArgs (index H w 0 H) x (width H) H)
      (index H (x::w) 0 H) (addCost H) ∧
    ∃ K : Pool, K.length ≤ addCost H ∧ Ready H (K++U) (x::w) 0 H := by
  have e := Work.same b p (gatherArgs (index H w 0 H) x (width H) H)
  have len' := len
  rw [List.length_cons] at len'
  obtain ⟨g,L,li,hl⟩ := query_work (by omega : w.length ≤ b.cap) hp hi bd old p
  have m : Fits b (start x w) := by
    intro t
    have := score_length w x t
    rw [start]
    split <;> omega
  obtain ⟨k,K,ki,hk⟩ := set_work (score_up w x) (start_up x w) (start_jump w x)
    m hp lo (by simpa using hi) hl p
  obtain ⟨r,M,mi,hm⟩ := replace_work len hp lo (by simpa using hi)
    ((old.extend L).extend K) hk p
  have d := ((e.use g).fork (e.R.L.fork e.R.R.L)).seq k
  have v := (e.L.fork (e.R.L.fork (e.R.R.L.fork d))).seq r
  refine ⟨?_,M++K++L,?_,by simpa only [List.append_assoc] using hm⟩
  · simpa only [Nat.zero_add,Nat.add_zero,addCost,prependCode] using v
  · simp only [List.length_append,addCost]
    omega

end RangeLIS

/-! A suffix sweep requested on demand. The keys for the longest window
already cover every shorter suffix with the same end and input view. -/

namespace RangeLIS
open Code

def shape (H : Nat) := V.pair (.num H) (.pair (.num (width H)) (emptyTab H))

def windowArgs (H : Nat) (v : V) (l r : Nat) :=
  V.pair (.pair (shape H) v) (.pair (.num l) (.num r))

def windowBody : Code :=
  let s := arg.L.L
  let v := arg.L.R
  let l := arg.R.L
  let r := arg.R.R
  let old := (arg.L.fork ((l.plus (.lit 1)).fork r)).seq .again
  let x := (v.fork l).seq accessCode
  .test (l.less r)
    ((old.fork (x.fork s.R)).seq prependCode)
    ((s.L.fork s.R.R).seq baseCode)

def windowCode := Code.fn windowBody
def histUnit (H : Nat) := addCost H + (H+1) + 1
def histCost (H d : Nat) := (d+1)*histUnit H

def History (b : Budget) (H : Nat) (A : List Nat) (v : V) (l r : Nat) (U : Pool) : Prop :=
  ∀ i, l ≤ i → i ≤ r →
    Ready H U (part A i r) 0 H ∧
    Wire b arg windowCode (windowArgs H v i r) (index H (part A i r) 0 H)

variable {H l r cap t : Nat} {A : List Nat} {v x y : V} {b b' : Budget}
  {U : Pool} {f p : Code}

theorem Work.share (h : Work b f p x y t) :
    ∃ K : List Key, K.length ≤ t ∧ Wire ⟨b.cap,K++b.shared⟩ f p x y := by
  obtain ⟨K,k,i,d⟩ := h
  refine ⟨K,k,[],Nat.le_refl _,i,d.mono ?_⟩
  exact fun _ e => .inl (List.mem_append.mpr e.symm)

theorem History.more (h : History b H A v l r U) (eq : b.cap = b'.cap)
    (sub : b.shared ⊆ b'.shared) : History b' H A v l r U := by
  intro i lo hi
  have k := h i lo hi
  exact ⟨k.1,k.2.change eq (fun _ e => sub e)⟩

theorem history_start (hp : width H+1 ≤ cap) (v : V) (A : List Nat) (r : Nat) :
    ∃ (K : List Key) (U : Pool), K.length ≤ histCost H 0 ∧ U.length ≤ histCost H 0 ∧
      History ⟨cap,K⟩ H A v r r U := by
  have one : 1 ≤ cap := by omega
  have e := Work.same ⟨cap,[]⟩ windowBody (windowArgs H v r r)
  have d : Work ⟨cap,[]⟩ windowBody windowBody (windowArgs H v r r) (index H [] 0 H) (H+1) :=
    e.R.L.ge e.R.R (Nat.le_refl r)
      ((e.L.L.L.fork e.L.L.R.R).use (base_work one H 0 H windowBody))
  obtain ⟨K,k,h⟩ := (Work.enter (f := arg) d).share
  rw [List.append_nil] at h
  refine ⟨K,[],by simp [histCost,histUnit]; omega,Nat.zero_le _,?_⟩
  intro i lo hi
  rw [Nat.le_antisymm hi lo,part_self]
  exact ⟨Ready.empty ..,h⟩

theorem history_step (hp : width H + 1 ≤ b.cap)
    (read : Reader H v A) (bd : Bounded (width H) A)
    (size : A.length ≤ width H) (lr : l < r) (rr : r ≤ A.length)
    (old : History b H A v (l+1) r U) :
    ∃ (K : List Key) (L : Pool), K.length ≤ histUnit H ∧ L.length ≤ histUnit H ∧
      History ⟨b.cap,K++b.shared⟩ H A v l r (L++U) := by
  have hi : l < A.length := by omega
  have one : 1 ≤ b.cap := by omega
  have two : 2 ≤ b.cap := by have := width_pos H; omega
  have hit := List.getElem?_eq_getElem hi
  obtain ⟨lo,up⟩ := bd _ (List.mem_of_getElem? hit)
  obtain ⟨ready,tail⟩ := old (l+1) (Nat.le_refl _) lr
  have len : (A[l]::part A (l+1) r).length ≤ b.cap := by
    rw [List.length_cons,part_length rr]; omega
  obtain ⟨ins,L,lc,now⟩ := prepend_work len two lo up
    (fun z hz => (bd.part (l+1) r z hz).2) ready windowBody
  have e := Work.same b windowBody (windowArgs H v l r)
  have inc := e.R.L.plus (Work.lit one) (by omega : l+1 ≤ b.cap)
  have t := (e.L.fork (inc.fork e.R.R)).use tail.again
  have x := (e.L.R.fork e.R.L).use (read hp windowBody _ _ hit)
  have d : Work b windowBody windowBody (windowArgs H v l r)
      (index H (A[l]::part A (l+1) r) 0 H) (0+(H+1+0)+addCost H) :=
    e.R.L.lt e.R.R lr ((t.fork (x.fork e.L.L.R)).seq ins)
  obtain ⟨K,k,h⟩ := (Work.enter (f := arg) d).share
  refine ⟨K,L,by unfold histUnit; omega,by unfold histUnit; omega,?_⟩
  intro i low high
  by_cases eq : i = l
  · rw [eq,part_cons hit lr]
    exact ⟨now,h⟩
  · obtain ⟨a,u⟩ := old i (by omega) high
    exact ⟨a.extend L,u.change rfl (fun _ e => List.mem_append.mpr (.inr e))⟩

theorem history (hp : width H+1 ≤ cap)
    (read : Reader H v A) (bd : Bounded (width H) A)
    (size : A.length ≤ width H) (lr : l ≤ r) (rr : r ≤ A.length) :
    ∃ (K : List Key) (U : Pool), K.length ≤ histCost H (r-l) ∧
      U.length ≤ histCost H (r-l) ∧ History ⟨cap,K⟩ H A v l r U := by
  generalize eq : r-l = d
  induction d generalizing l with
  | zero =>
    rw [show l = r by omega]
    exact history_start hp v A r
  | succ d ih =>
    obtain ⟨K,U,k,u,h⟩ := ih (l := l+1) (by omega) (by omega)
    obtain ⟨M,L,m,t,w⟩ := history_step (b := ⟨cap,K⟩) hp read bd size
      (l := l) (by omega) rr h
    rw [histCost,Nat.succ_mul]
    unfold histCost at k u
    refine ⟨M++K,L++U,?_,?_,w⟩ <;> rw [List.length_append] <;> omega

end RangeLIS

/-! Sharing a pair of sweeps around one vertical cut. In the reverse
direction every requested window is a suffix of one fixed word. -/

namespace RangeLIS
open Code

variable {H L X R Z cap d e : Nat} {A : List Nat} {F : V} {b b' : Budget}

theorem histCost.mono (H : Nat) (le : d ≤ e) : histCost H d ≤ histCost H e :=
  Nat.mul_le_mul_right _ (Nat.succ_le_succ le)

def profileArgs (H : Nat) (v : V) (l r a : Nat) :=
  V.pair (windowArgs H v l r) (.num a)

def profileCode : Code :=
  ((arg.L.seq windowCode).fork (arg.R.fork arg.L.L.L.R)).seq gatherCode

theorem History.profile {l r i a : Nat} {U : Pool} {v : V}
    (h : History b H A v l r U)
    (hp : width H+1 ≤ b.cap) (size : A.length ≤ width H) (bd : Bounded (width H) A)
    (lo : l ≤ i) (hi : i ≤ r) (ha : a ≤ width H) (p : Code) :
    Work b p profileCode (profileArgs H v i r a) (tab H 0 (score (part A i r) a))
      (searchCost H H) ∧ Extended U H 0 (score (part A i r) a) (searchCost H H) := by
  have len := (part_sub A i r).length_le
  have two : 2 ≤ b.cap := by have := width_pos H; omega
  obtain ⟨ready,root⟩ := h i lo hi
  obtain ⟨q,m⟩ := query_work (by omega : (part A i r).length ≤ b.cap) two ha
    (fun x hx => (bd.part i r x hx).2) ready p
  have a' := Work.same b p (profileArgs H v i r a)
  exact ⟨((a'.L.use root.reframe).fork (a'.R.fork a'.L.L.L.R)).use q,m⟩

end RangeLIS

/-! The cut context, endpoint encoding, and the split identity. -/

namespace RangeLIS
open Code

def context (H n : Nat) (F : V) := V.pair (.pair (shape H) (.num n)) F

def bounds (l r a b : Nat) :=
  V.pair (.pair (.num l) (.num r)) (.pair (.num a) (.num b))

variable {H l r a b X c L R Z u : Nat} {A w : List Nat}
  {B : Budget} {F : V} {U : Pool} {f g : Curve}

theorem Side.full {k : Nat} (h : Side A l r a b X b k) (lx : l ≤ X) (xr : X ≤ r)
    (ab : a ≤ b) : k = box A l r a b := by
  apply Nat.le_antisymm (h.le lx xr (Nat.le_refl _))
  obtain ⟨T,path,e⟩ := box_attain A l r a b
  rw [←e]
  exact h.covers lx xr ab path (fun p hp _ => (path.2 p hp).2.2.2.2)

end RangeLIS

/-! Taking the smaller of two computed indices. -/

namespace RangeLIS
open Code

def Code.minimum (x y : Code) := test (x.less y) x y
variable {C : Budget} {p k j : Code} {x F : V} {i d m H B n l r a b : Nat}

theorem Work.minimum (f : Wire C p k x (.num i)) (g : Wire C p j x (.num d)) :
    Wire C p (k.minimum j) x (.num (min i d)) := by
  by_cases h : i < d
  · rw [Nat.min_eq_left (Nat.le_of_lt h)]
    exact f.lt g h f
  · rw [Nat.min_eq_right (Nat.le_of_not_lt h)]
    exact f.ge g (Nat.le_of_not_lt h) g

end RangeLIS
