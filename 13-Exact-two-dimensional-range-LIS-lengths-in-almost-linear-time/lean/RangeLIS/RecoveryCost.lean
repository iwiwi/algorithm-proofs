module

public import RangeLIS.Selection

@[expose] public section

/-!
Direct expansion of reduced strings. Every internal occurrence has two nonempty children.
-/

namespace RangeLIS.CPU
open RAM RAM.Store Expr Report

def unfoldBody (flip : Bool) : Expr :=
  let first := if flip then rightAt 0 else leftAt 0
  let last := if flip then leftAt 1 else rightAt 1
  let visit := bind (bind first .again) (bind last .again)
  let y := if flip then two .sub (get .r3) (halfAt 0) else halfAt 0
  let leaf := test (slot 0) (bind (one .emit y) (val 0)) (val 0)
  test (oddAt 0) visit leaf

def expansion (flip : Bool) (N : Nat) (x : V) :=
  if flip then reflect N (letters x) else letters x

def visitTime (x : V) := 40 * (max 1 (2 * (letters x).length - 1))

variable {w N cap : Nat} {D : Radix} {S : Store} {s : State} {x y : V} {a : Handle}

theorem unfoldRun (hp : 4 ≤ w) (ok : Links w cap S) (room : Room w cap S.size)
    (im : Image w D S s) (ref : Ref w cap S x a) (red : Trim x)
    (reg : s.reg .r3 = N+1) (small : N+1 < 2^w) (flip : Bool) (l : List Nat) :
    Pay w (unfoldBody flip) (unfoldBody flip) (a.key::l) s 0
      {s with out := (expansion flip N x).reverse ++ s.out} (visitTime x) := by
  let body := unfoldBody flip
  induction x generalizing a s l with
  | num n =>
    cases ref with
    | num le =>
      have tag := tag_run (l := 2*n::l) (a := .num n) (i := 0) hp rfl s body
      have z : Pay w body (slot 0) (2*n::l) s (2*n) s 1 := Pay.slot 0
      by_cases eq : n = 0
      · subst n
        have empty : expansion flip N (.num 0) = [] := by cases flip <;> rfl
        rw [empty,List.reverse_nil,List.nil_append]
        exact Pay.weaken (tag.no (z.no Pay.zero)) (by decide)
      have fits : 2*n < 2^w := by unfold Room at room; omega
      have half := (half_run (l := 2*n::l) (i := 0) hp fits rfl s body).out
        (by omega : 2*n/2 = n)
      have size : visitTime (.num n) = 40 := by simp [visitTime,letters,eq]
      rw [size]
      cases flip with
      | false =>
        have exp : expansion false N (.num n) = [n] := by simp [expansion,letters,eq]
        rw [exp,List.reverse_singleton,List.singleton_append]
        exact Pay.weaken (tag.no (z.yes (by omega) ((half.one .emit).bind Pay.zero))) (by decide)
      | true =>
        have exp : expansion true N (.num n) = [N+1-n] := by simp [expansion,letters,eq,reflect]
        rw [exp,List.reverse_singleton,List.singleton_append]
        have high := (Pay.get (f := body) (l := 2*n::l) (w := w) .r3).out reg
        have value := high.two half .sub (by change N+1-n < 2^w; omega)
        exact Pay.weaken (tag.no (z.yes (by omega) ((value.one .emit).bind Pay.zero))) (by decide)
  | pair x y ix iy =>
    cases ref with
    | @pair _ _ h g i left right atIndex =>
      let p := Handle.ptr i
      have tag := tag_run (l := p.key::l) (a := p) (i := 0) hp rfl s body
      obtain ⟨hi,v,j⟩ := ok.fields _ _ _ atIndex
      have read := fields_run (l := p.key::l) (i := 0) (a := p) hp im room hi rfl body
      have lx := Trim.has red.1 red.2.2.1
      have ly := Trim.has red.2.1 red.2.2.2
      have enough : visitTime x + visitTime y + 40 ≤ visitTime (.pair x y) := by
        unfold visitTime; rw [letters,List.length_append]; omega
      cases flip with
      | false =>
        let u := {s with out := (letters x).reverse ++ s.out}
        have im' := im.move (t := u) rfl rfl rfl rfl
        have more := fields_run (l := 0::p.key::l) (i := 1) (a := p) hp im' room hi rfl body
        have l₀ := read.1
        have r₁ := more.2
        simp only [p,deref,v,j] at l₀ r₁
        have xf := ix im left red.1 reg (p.key::l)
        have yf := iy im' right red.2.1 reg (0::p.key::l)
        have go := (l₀.bind xf.again).bind (r₁.bind yf.again)
        simp only [expansion,letters,Bool.false_eq_true,ite_false,List.reverse_append,List.append_assoc]
        exact Pay.weaken (tag.yes (Nat.succ_ne_zero 0) go) (by omega)
      | true =>
        let u := {s with out := (reflect N (letters y)).reverse ++ s.out}
        have im' := im.move (t := u) rfl rfl rfl rfl
        have more := fields_run (l := 0::p.key::l) (i := 1) (a := p) hp im' room hi rfl body
        have r₀ := read.2
        have l₁ := more.1
        simp only [p,deref,v,j] at r₀ l₁
        have yf := iy im right red.2.1 reg (p.key::l)
        have xf := ix im' left red.1 reg (0::p.key::l)
        have go := (r₀.bind yf.again).bind (l₁.bind xf.again)
        have eq : expansion true N (.pair x y) = reflect N (letters y) ++ reflect N (letters x) := by
          simp [expansion,letters,reflect]
        rw [eq,List.reverse_append,List.append_assoc]
        exact Pay.weaken (tag.yes (Nat.succ_ne_zero 0) go) (by omega)

def plainLeft (i : Nat) := two .div (leftAt i) (val 2)

def send : Expr :=
  let head := one (.put .r3) (two .add (plainLeft 0) (val 1))
  let first := bind (leftAt 0) (scope (unfoldBody false) .again)
  let last := bind (rightAt 1) (scope (unfoldBody true) .again)
  bind head (bind (rightAt 1) (bind (rightAt 0)
    (bind first (bind last (plainLeft 3)))))

theorem pairAccess (hp : 4 ≤ w) (ok : Links w cap S) (room : Room w cap S.size)
    (h : Ref w cap S (.pair x y) a) :
    ∃ u v, Ref w cap S x u ∧ Ref w cap S y v ∧
      ∀ {D s} {l : List Nat} {i : Nat}, Image w D S s → l[i]?.getD 0 = a.key → ∀ f,
        Pay w f (leftAt i) l s u.key s 10 ∧ Pay w f (rightAt i) l s v.key s 10 := by
  cases h with
  | @pair _ _ h g i left right atIndex =>
    obtain ⟨hi,v,j⟩ := ok.fields _ _ _ atIndex
    refine ⟨_,_,left,right,?_⟩
    intro D s l k im h' f
    have read := fields_run (l := l) (i := k) (a := .ptr i) hp im room hi h' f
    simpa only [deref,v,j] using read

theorem plainRun {f : Expr} {l : List Nat} {i n : Nat} (hp : 4 ≤ w)
    (e : Pay w f (leftAt i) l s (Handle.num n).key s 10) (fit : n < 2^w) :
    Pay w f (plainLeft i) l s n s 12 :=
  (e.two (Pay.val (words hp).1) .div (by change 2*n/2 < 2^w; omega)).out
    (by change 2*n/2 = n; omega)

theorem sendRun {k : Nat} (hp : 4 ≤ w) (ok : Links w cap S) (room : Room w cap S.size)
    (im : Image w D S s) (ref : Ref w cap S (answer N k x y) a)
    (rx : Trim x) (ry : Trim y) (eq : (joined N x y).length = k)
    (f : Expr) (l : List Nat) :
    ∃ t, t.b = s.b ∧ t.tape = s.tape ∧ t.out = (joined N x y).reverse ++ s.out ∧
      Pay w f send (a.key::l) s k t (192*(k+1)) := by
  obtain ⟨n,r,nr,rl,access⟩ := pairAccess hp ok room ref
  obtain ⟨m,j,mr,jr,next⟩ := pairAccess hp ok room rl
  obtain ⟨d,e,dr,er,strings⟩ := pairAccess hp ok room jr
  cases nr with
  | num hn =>
    cases mr with
    | num hk =>
      have high : N+1 < 2^w := by unfold Room at room; omega
      have small : k < 2^w := by unfold Room at room; omega
      have read := (access (l := a.key::l) (i := 0) im rfl f).1
      have n' := plainRun hp read (by omega)
      have c := words hp
      let t := s.set .r3 (N+1)
      have head : Pay w f (one (.put .r3) (two .add (plainLeft 0) (val 1))) (a.key::l)
          s (N+1) t 15 :=
        (n'.two (Pay.val (by omega : 1 < 2^w)) .add high).one _
      have im' := im.move (t := t) rfl rfl rfl rfl
      let l₁ := (N+1)::a.key::l
      have tail := (access (l := l₁) (i := 1) im' rfl f).2
      let l₂ := r.key::l₁
      have contents := (next (l := l₂) (i := 0) im' rfl f).2
      let l₃ := j.key::l₂
      have first := (strings (l := l₃) (i := 0) im' rfl f).1
      have un := unfoldRun hp ok room im' dr rx (N := N) rfl high false l₃
      let u := {t with out := (letters x).reverse ++ t.out}
      have iu := im'.move (t := u) rfl rfl rfl rfl
      have last := (strings (l := 0::l₃) (i := 1) iu rfl f).2
      have vn := unfoldRun hp ok room iu er ry (N := N) rfl high true (0::l₃)
      let v := {u with out := (reflect N (letters y)).reverse ++ u.out}
      have iv := iu.move (t := v) rfl rfl rfl rfl
      have len := plainRun hp (next (l := 0::0::l₃) (i := 3) iv rfl f).1 small
      have left := first.bind un.again.scope
      have right := last.bind vn.again.scope
      refine ⟨v,rfl,rfl,?_,?_⟩
      · rw [joined,List.reverse_append,List.append_assoc]
        rfl
      apply (head.bind (tail.bind (contents.bind (left.bind (right.bind len))))).weaken
      rw [joined,List.length_append,reflect_length] at eq
      unfold visitTime
      omega

def sendAsk (p q : Code) :=
  bind attach (bind (entry (listing (.fork p q)) q) send)

section
variable {mode : Setting} {H n i j : Nat} {p q : Code} {A : List Nat} {a : Rect}
  {m m' : Cache}

theorem sendAskRun (fit : Allows mode w n (listing (.fork p q)) (i+j))
    (h : Ready mode w n (listing (.fork p q)) A m i s) (legal : Legal n a)
    (out : Output H A (a.l-1) a.r (a.a-1) a.b x y)
    (run : Run (limit n) q q (input n A [a]) m (answer (RangeLIS.width H) (lenFor A a) x y) m' j) (f : Expr) :
    ∃ t, t.b.base = fanout mode n ∧ t.tape = [] ∧ t.out = (joined (RangeLIS.width H) x y).reverse ∧
      Pay w f (sendAsk p q) [] {s with tape := rectWords a} (lenFor A a) t
        (gas (plan mode w n).depth (20+j) + 192*(lenFor A a+1)) := by
  let L := listing (.fork p q)
  obtain ⟨S,t,x0,v,r,sz,it,cap,used,empty,first⟩ := attach_run fit h legal f
  obtain ⟨_,_,_,_,_,_,_,old⟩ := h
  have cost : t.b.size ≤ s.b.size+gas (plan mode w n).depth 12 := first.usage
  have reserve := Nat.lt_of_le_of_lt
    (gas_mono (plan mode w n).depth (show 20*(n+1)+i+1+12+j ≤ 64*(n+1)+(i+j) by omega)) fit.bank
  rw [gas_add (plan mode w n).depth _ j,gas_add (plan mode w n).depth _ 12] at reserve
  have book : InBook L (.fork p q) := List.Subset.refl _
  obtain ⟨b,T,u,ok,_,result,len,im,e,call⟩ := translate run fit.cfg book.fork.2 book.fork.2 v
    (fit.room.more (by omega)) r it cap (by omega) []
  obtain ⟨fin,board,tape,valid,send⟩ := sendRun fit.cfg.four ok.ok (fit.room.more (by omega))
    im result out.first out.second out.size f [x0.key]
  have mid : Pay w f (entry L q) [x0.key] t b.key u (gas (plan mode w n).depth j+1) := call.scope
  simp only [extra,Prod.mk.injEq] at e
  refine ⟨fin,by rw [board,im.geom.base]; rfl,tape.trans (e.2.2.2.1.trans used),?_,?_⟩
  · rw [valid,e.2.2.2.2,empty,List.append_nil]
  apply (first.bind (mid.bind send)).weaken
  rw [gas_add]
  have := tick_low (plan mode w n).depth
  unfold gas
  omega

end

end RangeLIS.CPU

/-!
An online reporting contract including expansion, reserved space and restoration.
-/

namespace RangeLIS
open CPU

/-- Return the optimum and emit, in input order, the values of one
attaining sublist. A permutation has exactly one occurrence of each value. -/
def Reports (P : List Point) (q : Rect) (k : Nat) (values : List Nat) :=
  Exact P q k ∧ ∃ T : List Point, T.Sublist P ∧ (∀ p ∈ T, q.contains p) ∧
    T.Pairwise (fun u v => u.y < v.y) ∧ T.length = k ∧ T.map Point.y = values

/-- Setup also reserves space for a maximum-size output. The separate
charge for expansion is at most 384 transitions per reported value plus
384 transitions. Outputs are stored in reverse emission order. -/
def ReportingLaw (pre ask : Expr) (w n reserve d setupCap askCap setupPower askPower : Nat) (A : List Nat) :=
  let code := pre.mass + ask.mass
  let s := CPU.start (tape n A [])
  (∃ z t j, Halts w pre s z t j) ∧
  ∀ z t j, Halts w pre s z t j →
    let budget := cost code n t.b.base (j+(reserve+384*(n+1)))
    z = 0 ∧ t.tape = [] ∧ t.out = [] ∧
    Safe w code pre s j budget ∧ budget < 2^w ∧
    budget ≤ setupCap ∧ budget ^ d ≤ setupPower ∧
    queryCost reserve ≤ askCap ∧ queryCost reserve ^ d ≤ askPower ∧
    ∀ q, Legal n q →
      let v := {t with tape := rectWords q}
      (∃ y r i, Halts w ask v y r i) ∧
      ∀ y r i, Halts w ask v y r i →
        Reports (points A) q y r.out.reverse ∧ r.tape = [] ∧
        r.b.base = t.b.base ∧ Safe w code ask v i budget ∧ i ≤ reserve + 384*(y+1) ∧
        popCount (mark t) r ≤ i ∧ restore (mark t) r = t

namespace CPU
open Report

variable {p q : Code} {n t u C k : Nat} {mode : Setting} {A : List Nat} {m : Cache}

def reportSize (mode : Setting) (p q : Code) := (prepare mode p q).mass + (sendAsk p q).mass

theorem outputCorrect {H : Nat} {x y : V} {q : Rect} {out : List Nat}
    (legal : Legal n q) (h : Output H A (q.l-1) q.r (q.a-1) q.b x y)
    (e : out = (joined (RangeLIS.width H) x y).reverse) :
    Reports (points A) q (lenFor A q) out.reverse := by
  have aux : (joined (RangeLIS.width H) x y).Sublist ((part (points A) (q.l-1) q.r).map Point.y) := by
    simpa only [part,List.map_drop,List.map_take,points_values] using h.valid.1
  obtain ⟨T,sub,eq⟩ := List.sublist_map_iff.mp aux
  have inc := h.valid.2.1
  have len := h.size
  rw [eq,List.length_map] at len
  rw [eq] at inc
  refine ⟨exact_box legal A,T,sub.trans (part_sub ..),?_,List.pairwise_map.mp inc,len,?_⟩
  · intro p hp
    have cr := (part_points ..).mp (sub.subset hp)
    have lim := h.valid.2.2 p.y (by rw [eq]; exact List.mem_map.mpr ⟨p,hp,rfl⟩)
    unfold Legal at legal
    unfold Rect.contains
    omega
  rw [e,List.reverse_reverse,eq]

theorem reportingService {d F G E J K : Nat} (perm : Permutation n A)
    (linear : bits k n+1 ≤ (2*K+13)*logN n)
    (first : Run (limit n) p p (input n A []) blank (.num 0) m t)
    (handle : ∀ a, Legal n a → ∃ x y r v,
      Output (logN n) A (a.l-1) a.r (a.a-1) a.b x y ∧ Run (limit n) q q (input n A [a]) m
      (answer (RangeLIS.width (logN n)) (lenFor A a) x y) r v ∧ v ≤ u)
    (space : Allows mode (bits k n) n (RAM.listing (.fork p q)) (t+u))
    (addr : cost (reportSize mode p q) n (fanout mode n)
      (2*gas (bits k n) (64*(n+1)+(t+u))) < 2^bits k n)
    (joint : charge n (t+u) * fanout mode n ≤ C*(n+1)*F)
    (one : askUnits mode n u ≤ C*G)
    (big : ∀ x, x ≤ (overhead (reportSize mode p q) K*C)*(n+1)*F → x^d ≤ E)
    (small : ∀ x, x ≤ (overhead (reportSize mode p q) K*C)*G → x^d ≤ J) :
    ReportingLaw (prepare mode p q) (sendAsk p q) (bits k n) n (reserveSize mode k n u) d
      ((overhead (reportSize mode p q) K*C)*(n+1)*F) ((overhead (reportSize mode p q) K*C)*G) E J A := by
  let M := reportSize mode p q
  let w := bits k n
  let depth := (plan mode w n).depth
  let I := reserveSize mode k n u + 384*(n+1)
  have l : I = 2*gas depth (20+u)-1+384*(n+1) := rfl
  have fit := space.smaller (Nat.le_add_right ..)
  obtain ⟨s,hot,j,startup,le⟩ := prepare_run perm fit first (prepare mode p q)
  refine ⟨⟨_,_,_,startup.halts⟩,?_⟩
  intro z s' j' other
  obtain ⟨rfl,rfl,rfl⟩ := startup.halts.unique other
  have empty : s.tape = [] ∧ s.out = [] := by
    obtain ⟨_,_,_,_,_,e,_⟩ := hot
    simp only [extra,Prod.mk.injEq] at e
    exact e.2.2.2
  have base : s.b.base = fanout mode n := by
    obtain ⟨_,_,_,im,_⟩ := hot
    exact im.geom.base
  have ext : 192*(n+1) ≤ gas depth (n+1) := by
    rw [gas,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by have := tick_low depth; omega)
  have summ : j+gas depth (20+u)+192*(n+1) ≤ gas w (64*(n+1)+(t+u)) := by
    apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add le (Nat.le_refl _)) ext)
    rw [←gas_add,←gas_add]
    exact Nat.le_trans (gas_mono _ (by omega)) (gas_depth fit.fmt.short _)
  have join : 2*j-1+I ≤ 2*(j+gas depth (20+u)+192*(n+1))-1 := by
    have := startup.positive
    omega
  have cap : cost M n s.b.base (2*j-1+I) < 2^w := by
    rw [base]
    exact Nat.lt_of_le_of_lt (cost_mono _ _ _ (Nat.le_trans join
      (Nat.le_trans (Nat.sub_le ..) (Nat.mul_le_mul_left 2 summ)))) addr
  have h : cost M n s.b.base (2*j-1+I) ≤ (overhead M K*C)*(n+1)*F := by
    rw [base]
    apply Nat.le_trans (cost_mono _ _ _ join)
    apply Nat.le_trans (cost_bound mode M linear summ)
    rw [Nat.mul_assoc (overhead M K) C,Nat.mul_assoc (overhead M K)]
    exact Nat.mul_le_mul_left _ joint
  have query : queryCost (reserveSize mode k n u) ≤ (overhead M K*C)*G := by
    apply Nat.le_trans (query_bound M linear (Nat.le_refl (gas (plan mode (bits k n) n).depth (20+u))))
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ one
  have less := cost_mono M n s.b.base (Nat.le_add_right (2*j-1) I)
  have safe := startup.halts.cold_safe perm (Nat.zero_le n) (fun _ e => False.elim (List.not_mem_nil e))
    (Nat.lt_of_le_of_lt less cap)
  refine ⟨rfl,empty.1,empty.2,safe.larger less,cap,h,big _ h,query,small _ query,?_⟩
  intro a legal
  obtain ⟨x,y,m',v,ok,call,work⟩ := handle a legal
  obtain ⟨r,rbase,used,out,i,answer,lim⟩ := sendAskRun
    (space.smaller (Nat.add_le_add_left work t)) hot legal ok call (sendAsk p q)
  refine ⟨⟨_,_,_,answer.halts⟩,?_⟩
  intro y' r' i' e
  obtain ⟨rfl,rfl,rfl⟩ := answer.halts.unique e
  have same := rbase.trans base.symm
  have size : lenFor A a ≤ n :=
    Nat.le_trans (score_length ..) (Nat.le_trans (part_sub ..).length_le (Nat.le_of_eq perm.size))
  have time : 2*i-1 ≤ reserveSize mode k n u + 384*(lenFor A a+1) := by
    have le := gas_mono depth (Nat.add_le_add_left work 20)
    change i ≤ gas depth (20+v) + 192*(lenFor A a+1) at lim
    change 2*i-1 ≤ 2*gas depth (20+u)-1 + 384*(lenFor A a+1)
    omega
  have full : 2*i-1 ≤ I := Nat.le_trans time (Nat.add_le_add_left
    (Nat.mul_le_mul_left 384 (Nat.succ_le_succ size)) _)
  have low := cost_mono M n s.b.base (Nat.add_le_add_left full (2*j-1))
  rw [←same] at low cap
  have valid := answer.halts.query_safe perm legal startup.halts (Nat.lt_of_le_of_lt low cap)
  have back := answer.halts.recover valid empty.1 empty.2
  rw [same] at low
  rw [same] at valid
  exact ⟨outputCorrect legal ok out,used,same,valid.larger low,time,back⟩

end CPU
end RangeLIS

/-!
Total extra work at every position cut. It fits the same asymptotic budgets.
-/

namespace RangeLIS.Report
open Code

open Fast Blocks

def oneCut (H u : Nat) := sidesTime H u 1+1

theorem panelBound (H u d : Nat) :
    sidesTime H u (width d)+1 ≤ width d * oneCut H u := by
  have pos := width_pos d
  have h := Nat.le_mul_of_pos_left (sidesTime H u 0+1) pos
  simp only [sidesTime,versionsTime,Nat.zero_mul,Nat.add_zero] at h
  simp only [oneCut,sidesTime,versionsTime,Nat.one_mul,Nat.mul_add,Nat.mul_one]
  simp only [Nat.mul_add,Nat.mul_one] at h
  omega

theorem copiesBound (H : Nat) (t : Tuning) (h : Nat) :
    copyTime H t h ≤ (h+1)*(width h * oneCut H t.u) := by
  induction h with
  | zero => rw [copyTime,Nat.one_mul]; exact panelBound ..
  | succ h ih =>
    have a := panelBound H t.u (h+1)
    have eq : width (h+1)*oneCut H t.u = width h*oneCut H t.u + width h*oneCut H t.u := by
      rw [width_next,Nat.add_mul]
    rw [copyTime,Nat.succ_mul (h+1),eq,Nat.mul_add]
    omega

variable {H u n i v : Nat} {sched : Schedule}

theorem cutProduct (n : Nat) (le : u ≤ H+1) :
    (buildFactors H u n).Bound 5 2 0 500 (oneCut H u) := by
  let f := buildFactors H u n
  have h := f.first.sub (show H+1 ≤ H+2 by omega)
  have l := f.first.sub (show H ≤ H+2 by omega)
  have up := f.first.sub (show u+1 ≤ H+2 by omega)
  have link := (f.second.mul (up.add 1)).add 1
  have cut := (l.mul (link.add 1)).add 1
  have lead := f.first.mul ((h.plus h).add 1)
  have fuse := h.plus (lead.plus cut)
  have collect := h.mul (fuse.add 1)
  have band := (collect.plus h).add 1
  have arm := (f.second.mul (band.add 1)).add 1
  have close := fuse.plus arm
  have edit := h.mul (close.add 1)
  have add := (collect.plus (h.plus cut)).plus edit
  have start := h.mul (arm.add 1)
  have done := (h.plus add).add 1
  have versions := (start.add 1).plus ((f.fixed 1).mul done)
  have sides := (up.plus ((h.plus cut).plus (versions.plus versions))).add 1
  exact (sides.add 1).pad (by decide) (by decide) (by decide) (by decide)

theorem copiesProduct (sched : Schedule) (n : Nat) :
    pays sched (logN n) n (copyTime (logN n) (tuning sched (logN n)) (logN n)) := by
  let H := logN n
  let f := buildFactors H (tuning sched H).u n
  have h := f.first.sub (show H+1 ≤ H+2 by omega)
  have w := (f.third.byLeft 2).sub (log_small n)
  have t := tuned sched (log_positive n)
  have cost := (h.mul (w.mul (cutProduct n t.stride))).sub (copiesBound ..)
  refine cost.pad (by decide) (by decide) (by decide) ?_
  have : 0 < inflation sched (logN n) := width_pos _
  omega

theorem setupBill
    (steps : i ≤ (setupTime sched (logN n) n+1)*v) :
    charge n i * RangeLIS.fanout (.wide sched) n ≤
      runConstant (2*v)*(n+1)*packetSetupFactor sched n := by
  let H := logN n
  let a := construction sched H n+1
  let c := copyTime H (tuning sched H) H
  have bound : pays sched (logN n) n (max a c) :=
    Nat.max_le.mpr ⟨Blocks.setupProduct sched rfl,copiesProduct sched n⟩
  have total : setupTime sched (logN n) n + 1 = a+c := by
    unfold a c construction setupTime H
    omega
  apply fullCost _ bound
  rw [←Nat.mul_assoc,Nat.mul_two]
  rw [total] at steps
  exact Nat.le_trans steps (Nat.mul_le_mul_right _
    (Nat.add_le_add (Nat.le_max_left ..) (Nat.le_max_right ..)))

theorem foldFour {d a c : Nat} (le : a ≤ 4*c) :
    foldTime u d a ≤ 4*foldTime u d c := by
  rw [foldTime,foldTime,Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (by omega)

theorem retrieveBill {t : Tuning} :
    retrieveTime H t+1 ≤ 4*(askTime H t+1) := by
  have p : playTime H t ≤ 4*pairTime H t := by
    unfold playTime capTime pairTime gainTime Blocks.tourCost
    omega
  have f : allTime H t ≤ 4*allSidesTime H t := foldFour (foldFour p)
  unfold retrieveTime askTime
  omega

theorem fourUnits {t : Tuning} (h : i ≤ (retrieveTime H t+1)*v) :
    i ≤ (askTime H t+1)*(4*v) := by
  rw [←Nat.mul_assoc,Nat.mul_comm _ 4]
  exact Nat.le_trans h (Nat.mul_le_mul_right _ retrieveBill)

end RangeLIS.Report
