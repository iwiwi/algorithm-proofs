module

public import RangeLIS.Rows

@[expose] public section

/-!
Gather two lists in one pass. The output sizes, element properties and
coverage of the workers in the final cache are all retained.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {α β γ : Type} {b : Budget} {e : α → V} {g : β → V} {s : γ → V}
  {p q f : Code} {v : V} {n m t : Nat} {xs : List α}

def duo (g : β → V) (s : γ → V) (ys : List β) (zs : List γ) :=
  V.pair (line g ys) (line s zs)

def Gathers (b : Budget) (f p : Code) (v : V) (g : β → V) (s : γ → V)
    (m n t : Nat) (P : β → Prop) (Q : γ → Prop)
    (ready : Budget → List β → List γ → Prop) :=
  ∃ ys zs, ys.length ≤ m ∧ zs.length ≤ n ∧ (∀ y ∈ ys, P y) ∧ (∀ z ∈ zs, Q z) ∧
    Work b f p v (duo g s ys zs) t ∧
    ∀ c : Budget, c.cap = b.cap → Cached c f p v → ready c ys zs

def appendBoth :=
  let a := (arg.L.L.fork arg.R.L).seq joinCode
  let b := (arg.L.R.fork arg.R.R).seq joinCode
  a.fork b

def sweepBody (job : Code) :=
  let now := (arg.L.fork arg.R.L).seq job
  let tail := (arg.L.fork arg.R.R).seq .again
  Code.test arg.R.tag ((now.fork tail).seq appendBoth) ((lit 0).fork (lit 0))

def sweep (job : Code) := Code.fn (sweepBody job)
def sweepBill (k m n t : Nat) := k*(t+m+n+3)+1

theorem appendBothRun (g : β → V) (s : γ → V)
    (ys ys' : List β) (zs zs' : List γ) (f : Code) :
    Work b f appendBoth (.pair (duo g s ys zs) (duo g s ys' zs'))
      (duo g s (ys++ys') (zs++zs')) (ys.length+1+(zs.length+1)) := by
  have a := Work.same b f (V.pair (duo g s ys zs) (duo g s ys' zs'))
  exact ((a.L.L.fork a.R.L).use (joinRun _ _ _ _)).fork
    ((a.L.R.fork a.R.R).use (joinRun _ _ _ _))

theorem sweepRun {P : β → Prop} {Q : γ → Prop}
    {ready : α → Budget → List β → List γ → Prop}
    (grow : ∀ x c ys zs ys' zs', ready x c ys zs → ys ⊆ ys' → zs ⊆ zs' → ready x c ys' zs')
    (run : ∀ x ∈ xs,
      Gathers b (sweepBody q) q (.pair v (e x)) g s m n t P Q (ready x)) (f : Code) :
    Gathers b f (sweep q) (.pair v (line e xs)) g s (xs.length*m) (xs.length*n)
      (sweepBill xs.length m n t) P Q (fun c ys zs => ∀ x ∈ xs, ready x c ys zs) := by
  induction xs with
  | nil =>
    have u := Work.same b (sweepBody q) (V.pair v (.num 0))
    have bill : sweepBill 0 m n t = 1 := by simp [sweepBill]
    exact ⟨[],[],Nat.zero_le _,Nat.zero_le _,by simp,by simp,
      (Work.enter (u.R.atom (Work.zero.fork Work.zero))).weaken (Nat.le_of_eq bill.symm),by simp⟩
  | cons x xs ih =>
    obtain ⟨ys,zs,ly,lz,py,pz,first,left⟩ := run x (List.mem_cons_self ..)
    obtain ⟨ys',zs',ly',lz',py',pz',next,right⟩ :=
      ih (fun w hw => run w (List.mem_cons_of_mem _ hw))
    let input := V.pair v (line e (x::xs))
    have a := Work.same b (sweepBody q) input
    have r := (a.L.fork a.R.L).use first
    have t' := (a.L.fork a.R.R).use next.again
    have both := (r.fork t').seq (appendBothRun g s ys ys' zs zs' _)
    refine ⟨ys++ys',zs++zs',?_,?_,?_,?_,Work.weaken (Work.enter (a.R.node both)) ?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul]; omega
    · rw [List.length_append,List.length_cons,Nat.succ_mul]; omega
    · intro y h; exact (List.mem_append.mp h).elim (py _) (py' _)
    · intro z h; exact (List.mem_append.mp h).elim (pz _) (pz' _)
    · unfold sweepBill
      rw [List.length_cons,Nat.succ_mul]
      omega
    intro c eq hot u mem
    have k := Work.same c (sweepBody q) input
    obtain ⟨front,rest⟩ := (hot.body.node k.R).before.fork
    rcases List.mem_cons.mp mem with rfl|m'
    · exact grow _ _ _ _ _ _ (left c eq (front.after (k.L.fork k.R.L)))
        (List.subset_append_left ..) (List.subset_append_left ..)
    have tail := (rest.after (k.L.fork k.R.R)).unroll
    have same : Cached c f (sweep q) (.pair v (line e xs)) := by
      obtain ⟨z,h⟩ := tail
      exact ⟨_,h.reframe⟩
    exact grow _ _ _ _ _ _ (right c eq same _ m')
      (List.subset_append_right ..) (List.subset_append_right ..)

variable {H D : Nat} {ys ys' : List (Panel H)} {gs gs' : List Curve}

theorem growPanels (sub : ys ⊆ ys') (x : Panel H) (m : HasPanel H D ys x) : HasPanel H D ys' x := by
  obtain ⟨y,h,e⟩ := m
  exact ⟨_,sub h,e⟩

theorem growCurves (sub : gs ⊆ gs') (x : Curve) (m : Holds H gs x) : Holds H gs' x := by
  obtain ⟨y,h,e⟩ := m
  exact ⟨_,sub h,e⟩

end RangeLIS.Blocks

/-!
One batch per guide. Each candidate row supplies aligned panels and
the full reference profiles for the two final direction tests.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {C : Game} {H e d u D X j k : Nat} {b c : Budget} {v : V} {p : Code}
  {ys ys' : List (Sheet C.H)} {gs gs' : List Curve}

def planArgs (C : Game) (v : V) (D u e d : Nat) :=
  V.pair (.pair (.num (width D)) (.num (width u))) (region C v e d)

def rowPanels :=
  let a := arg.L.R.R
  let param := arg.L.L.L.fork (arg.L.R.L.fork arg.R)
  param.fork (a.R.L.fork (a.L.fork a.R.R))

def rowSamples := (arg.L.R.L.fork arg.R).fork arg.L.R.R
def visitRow := (rowPanels.seq localCode).fork (rowSamples.seq sampleAll)
def visitBill (H D j n : Nat) := localBill H D j n + enumCost (width n+1) (sampleCost H j)

def FinishedRow (C : Game) (v : V) (D e X : Nat) (b : Budget) (ys : List (Sheet C.H))
    (gs : List Curve) :=
  StoredGuides b C v D e X ys ∧ SeenSamples b C v e X gs

theorem rowVisit (ok : Inspect b C v j) (L : Layout C e d) (row : X < C.N)
    (D u : Nat) (p : Code) :
    Gathers b p visitRow (.pair (planArgs C v D u e d) (.num X))
      (guideName (width D)) (surface C.H) (width (d-e)) (width (d-e)+1)
      (visitBill C.H D j (d-e)) (fun _ => True) (FromStamp C.G C.H)
      (FinishedRow C v D e X) := by
  obtain ⟨xs,sz,r,h⟩ := localRun ok row D L.whole
  obtain ⟨a,k⟩ := sampleAllRun ok L row p
  let data := V.pair (planArgs C v D u e d) (.num X)
  have x := Work.same b p data
  have param := x.L.L.L.fork (x.L.R.L.fork x.R)
  have arg1 := param.fork (x.L.R.R.R.L.fork (x.L.R.R.L.fork x.L.R.R.R.R))
  have arg2 := (x.L.R.L.fork x.R).fork x.L.R.R
  refine ⟨xs,references C X e d,Nat.le_of_lt sz,Nat.le_of_eq (referencesLen ..),
    by simp,referencesGood row,(arg1.use r.reframe).fork (arg2.use a),?_⟩
  intro c eq hot
  have q := recover hot.fork.1 arg1 eq
  have seen := k c eq (recover hot.fork.2 arg2 eq)
  have sub := h c eq (by obtain ⟨_,o⟩ := q; exact ⟨_,o.reframe⟩)
  constructor
  · intro i r w m
    exact sub i r w m w.base (by rw [L.stop]; exact w.stop)
  · intro t lo hi al
    obtain ⟨mem,r⟩ := seen t lo hi al
    exact ⟨⟨_,mem,rfl⟩,r⟩

theorem finishedGrow (X : Nat) (c : Budget) (ys : List (Sheet C.H)) (gs : List Curve)
    (ys' : List (Sheet C.H)) (gs' : List Curve)
    (done : FinishedRow C v D e X c ys gs) (a : ys ⊆ ys') (g : gs ⊆ gs') :
    FinishedRow C v D e X c ys' gs' :=
  ⟨done.1.grow a,done.2.grow (growCurves g)⟩

def fillRows :=
  let scan := ((arg.R.R.L.R.fork arg.L).fork arg.R.L.R).seq prepareRows
  let all := (arg.R.fork arg.L).seq (sweep visitRow)
  (scan.fork all).seq arg.R

def planRows := (arg.R.seq (.fn rowList)).keep fillRows

def planCost (H D u j n : Nat) :=
  let w := width n
  (enumCost w (epochCost H j)+1) + (prepareRowsBill H u w +
    sweepBill w w (w+1) (visitBill H D j n) + 0)

structure PlannedRows (b : Budget) (C : Game) (v : V) (D u e d : Nat)
    (xs : List Nat) (ys : List (Sheet C.H)) (gs : List Curve) : Prop where
  rows : Timetable C e xs
  scan : ∀ p, Wire b p (.fn rowList) (region C v e d) (line V.num xs)
  ready : WarmRows b C.H u xs
  done : ∀ X ∈ xs, FinishedRow C v D e X b ys gs

theorem PlannedRows.grow {xs : List Nat} (z : PlannedRows b C v D u e d xs ys gs)
    (a : ys ⊆ ys') (g : gs ⊆ gs') : PlannedRows b C v D u e d xs ys' gs' :=
  ⟨z.rows,z.scan,z.ready,fun X m => finishedGrow X b _ _ _ _ (z.done X m) a g⟩

def Planned (C : Game) (v : V) (D u e d : Nat)
    (b : Budget) (ys : List (Sheet C.H)) (gs : List Curve) :=
  ∃ xs, PlannedRows b C v D u e d xs ys gs

theorem planRun (ok : Inspect b C v j) (L : Layout C e d) (D u : Nat) (p : Code) :
    Gathers b p planRows (planArgs C v D u e d) (guideName (width D)) (surface C.H)
      (width (d-e)*width (d-e)) (width (d-e)*(width (d-e)+1)) (planCost C.H D u j (d-e))
      (fun _ => True) (FromStamp C.G C.H) (Planned C v D u e d) := by
  obtain ⟨xs,table,len,scan⟩ := rowListRun ok L rowList
  have size : xs.length = width (d-e) := len
  obtain ⟨warm,avail⟩ := rowsPrepared ok.two (Nat.le_trans (Nat.le_succ _) ok.cap) table.1 u p
  obtain ⟨ys,gs,s,t,h,l,work,cache⟩ := sweepRun
    (v := planArgs C v D u e d) (e := V.num) (xs := xs) (q := visitRow)
    (ready := FinishedRow C v D e) (finishedGrow (C := C) (v := v) (D := D) (e := e))
    (fun X m => rowVisit ok L (table.1 X m) D u _) p
  have src := Work.same b p (planArgs C v D u e d)
  have first := src.R.use (Work.enter scan)
  have a := Work.same b p (V.pair (line V.num xs) (planArgs C v D u e d))
  have init := (a.R.R.L.R.fork a.L).fork a.R.L.R
  have all := a.R.fork a.L
  have out := Work.same b p (V.pair (.num 0) (duo (guideName (width D)) (surface C.H) ys gs))
  rw [size] at s t warm work
  refine ⟨ys,gs,s,t,h,l,first.keep (((init.use warm).fork (all.use work)).seq out.R),?_⟩
  intro c eq hot
  have r := hot.before.fork.1.after (Work.same c p (planArgs C v D u e d)).R
  have k := r.result (Work.enter scan) eq
  have z := (recover hot (first.fork src) eq).before.fork
  exact ⟨xs,table,fun _ => k.reframe,avail c eq (recover z.1 init eq),cache c eq (recover z.2 all eq)⟩

end RangeLIS.Blocks

/-!
Ordinary solvers for the two children implement all probes of a guide.
Use their paid versions only while generating rows and panels.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {a b : Budget} {H u k D j d s i : Nat} {S : Strip} {v : V}
  {U : Pool} {f : Curve} {p : Code}

def contractBody :=
  let size := digitStep arg.L (lit 2)
  let next := (size.fork (arg.R.minus (lit 1))).seq .again
  Code.test arg.R next arg.L

theorem contractRun (two : 2 ≤ b.cap) (d i : Nat) (p : Code) :
    Work b p (.fn contractBody) (.pair (.num (width d)) (.num i))
      (.num (width (d-i))) (i+1) := by
  induction i generalizing d with
  | zero =>
    have e := Work.same b contractBody (V.pair (.num (width d)) (.num 0))
    exact Work.enter (e.R.iszero e.L)
  | succ i ih =>
    have e := Work.same b contractBody (V.pair (.num (width d)) (.num (i+1)))
    have one : 1 ≤ b.cap := by omega
    have scale := digitRun (u := 1) one e.L (Work.lit two)
    have next := (scale.fork (e.R.minus (Work.lit one))).use (ih (d-1)).again
    rw [show d-(i+1)=d-1-i by omega]
    exact Work.enter (e.R.nz (Nat.succ_ne_zero _) next)

def endLevel (k d : Nat) := d - stride k d

def chooseAtom (k size : Code) := (size.fork ((k.fork size).seq strideCode)).seq (.fn contractBody)

theorem atomRun {K T : Code} {w : V} (two : 2 ≤ b.cap) (cap : width H ≤ b.cap)
    (dim : d ≤ H) (limit : k ≤ H+1) (rk : Wire b p K w (.num k))
    (rd : Wire b p T w (.num (width d))) :
    Work b p (chooseAtom K T) w (.num (width (endLevel k d))) (3*(H+2)) := by
  have step := (rk.fork rd).use (stride_work two (Nat.le_trans (width_mono dim) cap) dim limit p)
  have run := (rd.fork step).seq (contractRun two d (stride k d) p)
  exact run.weaken (by have := stride_le k d; omega)

def slotGame (S : Strip) (H : Nat) (f : Curve) (s d : Nat) (top : s+width d ≤ width H) :
    Game := ⟨S,H,f,s,s+width d,Nat.lt_add_of_pos_right (width_pos _),top⟩

def drawer (H u k D : Nat) (S : Strip) (v : V) :=
  V.pair (.num (width D)) (ticket H u k S v)

def slotData (H u k D : Nat) (S : Strip) (v : V) (d s : Nat) (f : Curve) :=
  V.pair (drawer H u k D S v) (spanV d s f)

def buildRegion :=
  let box := arg.L.R
  let cfg := box.R
  let size := arg.R.L.L
  let base := arg.R.L.R
  let n := box.L.L
  let w := size.quot (lit 2)
  let child := fun s T => ((((w.fork s).fork T).fork cfg).seq compileCode).L
  let a := child base arg.R.R.R.L
  let b := child (base.plus w) arg.R.R.R.R
  let probe := (arg.R.fork cfg).fork (a.fork b)
  let atom := chooseAtom cfg.L size
  (probe.fork n).fork (base.fork (atom.fork size))

def regionBill (H : Nat) := 3*(H+2)+1
def inspectCost (H k : Nat) := pollCost H (price H k H)

theorem priceBelow (dim : d ≤ H) : price H k d ≤ price H k H := by
  have t := stride_mono k dim
  apply fee_mono
  unfold level
  omega

theorem regionRun (base : Supplied a H S v) (mode : GroupSize H k)
    (eq : a.cap = b.cap) (sub : a.shared ⊆ b.shared) (paid : Provisioned a b H k S v U)
    (held : Held U (d+1) s f) (hf : Up f) (limit : f (width H) ≤ width H)
    (top : s+width (d+1) ≤ width H) (D u : Nat) (p : Code) :
    let C := slotGame S H f s (d+1) top
    ∃ ctx, Inspect b C ctx (inspectCost H k) ∧
      Work b p (.fn buildRegion) (slotData H u k D S v (d+1) s f)
        (region C ctx (endLevel k (d+1)) (d+1)) (regionBill H) := by
  have dim : d+1 ≤ H := heightOf (by omega)
  have small : d ≤ H := by omega
  have cap : width H ≤ b.cap := by have := base.capacity; omega
  have hp : 2 ≤ b.cap := by rw [←eq]; exact base.hp
  have len := width_next d
  obtain ⟨A,left,l⟩ := compile_work base mode eq paid held.left hf limit small (by omega)
    buildRegion _ (.enter _)
  obtain ⟨B,right,r⟩ := compile_work base mode eq paid held.right hf limit small (by omega)
    buildRegion _ (.enter _)
  have poll := poll_work base hf limit dim top (left.localSolver.raise (priceBelow small))
    (right.localSolver.raise (priceBelow small)) k
  have store := produces base poll
  refine ⟨pollArgs H k S v (d+1) s f A.left B.left,⟨hp,?_,?_,?_⟩,?_⟩
  · change width H+1 ≤ b.cap; have := base.capacity; omega
  · intro x y hx hy q; exact (poll x y hx hy q).change eq sub
  · intro x y hx hy q; exact (store x y hx hy q).change eq sub
  have e := Work.same b buildRegion (slotData H u k D S v (d+1) s f)
  have cfg := e.L.R.R
  have w := (e.R.L.L.quot (Work.lit hp)).out (congrArg V.num (width_half d))
  have fst := (((w.fork e.R.L.R).fork e.R.R.R.L).fork cfg).use l
  have mid := e.R.L.R.plus w (show s+width d ≤ b.cap by omega)
  have snd := (((w.fork mid).fork e.R.R.R.R).fork cfg).use r
  have probe := (e.R.fork cfg).fork (fst.L.fork snd.L)
  have atom := atomRun hp cap dim mode.bound cfg.L e.R.L.L
  have actual := (probe.fork e.L.R.L.L).fork (e.R.L.R.fork (atom.fork e.R.L.L))
  exact Work.weaken (Work.enter actual) (by unfold regionBill; omega)

end RangeLIS.Blocks

/-!
Build only aligned slots from the list of distinct absolute labels.
A single record can serve many full left profiles.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {a b c : Budget} {H u k D j d s i : Nat} {S : Strip} {x v : V}
  {U : Pool} {f : Curve} {p : Code} {ys ys' : List (Sheet H)} {gs gs' : List Curve}

theorem planMono (le : i ≤ k) : planCost H D u j i ≤ planCost H D u j k := by
  have w := width_mono le
  have ell : localBill H D j i ≤ localBill H D j k :=
    Nat.mul_le_mul w (Nat.mul_le_mul_right _ (Nat.succ_le_succ le))
  have ev : visitBill H D j i ≤ visitBill H D j k :=
    Nat.add_le_add ell (Nat.succ_le_succ (Nat.mul_le_mul_right _ (Nat.succ_le_succ w)))
  have m : digitCost u (width i) ≤ digitCost u (width k) :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.succ_le_succ w))) _
  have z : prepareRowsBill H u (width i) ≤ prepareRowsBill H u (width k) :=
    Nat.succ_le_succ (Nat.mul_le_mul w (Nat.succ_le_succ (Nat.mul_le_mul_left _ m)))
  have n : sweepBill (width i) (width i) (width i+1) (visitBill H D j i) ≤
      sweepBill (width k) (width k) (width k+1) (visitBill H D j k) :=
    Nat.succ_le_succ (Nat.mul_le_mul w (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add ev w) (Nat.succ_le_succ w)) _))
  exact Nat.add_le_add (Nat.succ_le_succ (Nat.succ_le_succ (Nat.mul_le_mul_right _ w)))
    (Nat.add_le_add_right (Nat.add_le_add z n) _)

def permit :=
  let step := (arg.L.L.fork arg.L.R.L.R).fork (arg.seq (.fn buildRegion))
  step.seq planRows

def openSlot :=
  let s := arg.R.L.R
  let w := arg.R.L.L
  let zero := (lit 0).fork (lit 0)
  Code.test arg.R.R.R.tag (.test (s.equal (prefixCode s w)) permit zero) zero

def slotVolume (k : Nat) := width k*(width k+1)
def slotExpense (H D u k : Nat) := regionBill H + planCost H D u (inspectCost H k) k

def PerSlot (S : Strip) (H u k D : Nat) (v : V) (f : Curve) (s d : Nat)
    (top : s+width d ≤ width H) (b : Budget) (ys : List (Sheet H)) (gs : List Curve) :=
  let C := slotGame S H f s d top
  ∃ ctx, (∀ p, Wire b p (.fn buildRegion) (slotData H u k D S v d s f)
    (region C ctx (endLevel k d) d)) ∧ Planned C ctx D u (endLevel k d) d b ys gs

def OnFile (S : Strip) (H u k D : Nat) (v x : V) (b : Budget)
    (ys : List (Sheet H)) (gs : List Curve) :=
  ∃ d s f, ∃ top : s+width d ≤ width H,
    x = spanV d s f ∧ Up f ∧ (0 < d → aligned (width d) s → PerSlot S H u k D v f s d top b ys gs)

theorem OnFile.more (r : OnFile S H u k D v x b ys gs) (le : ys ⊆ ys') (lg : gs ⊆ gs') :
    OnFile S H u k D v x b ys' gs' := by
  obtain ⟨d,s,f,top,name,up,get⟩ := r
  refine ⟨d,s,f,top,name,up,?_⟩
  intro pos al
  obtain ⟨ctx,hot,xs,done⟩ := get pos al
  exact ⟨ctx,hot,xs,done.grow le lg⟩

theorem permitRun (base : Supplied a H S v) (mode : GroupSize H k)
    (eq : a.cap = b.cap) (sub : a.shared ⊆ b.shared) (paid : Provisioned a b H k S v U)
    (held : Held U (d+1) s f) (hf : Up f) (limit : f (width H) ≤ width H)
    (top : s+width (d+1) ≤ width H) (al : aligned (width (d+1)) s) (D u : Nat) (p : Code) :
    Gathers b p permit (slotData H u k D S v (d+1) s f) (guideName (width D)) (surface H)
      (slotVolume k) (slotVolume k) (slotExpense H D u k)
      (fun _ => True) (FromStamp S.right H) (PerSlot S H u k D v f s (d+1) top) := by
  let C := slotGame S H f s (d+1) top
  have L : Layout C (endLevel k (d+1)) (d+1) := ⟨al,rfl,Nat.sub_le ..⟩
  obtain ⟨ctx,h,run⟩ := regionRun base mode eq sub paid held hf limit top D u p
  obtain ⟨ys,gs,ny,ng,fy,fg,w,ready⟩ := planRun h L D u p
  have bound : d+1-endLevel k (d+1) ≤ k := by unfold endLevel; have := stride_le k (d+1); omega
  have m := width_mono bound
  have e := Work.same b p (slotData H u k D S v (d+1) s f)
  have make := (e.L.L.fork e.L.R.L.R).fork (e.use run)
  refine ⟨ys,gs,Nat.le_trans ny (Nat.mul_le_mul m (Nat.le_succ_of_le m)),
    Nat.le_trans ng (Nat.mul_le_mul m (Nat.succ_le_succ m)),fy,fg,
    Work.weaken (make.seq w) ?_,?_⟩
  · simp only [Nat.zero_add]
    exact Nat.add_le_add_left (planMono bound) _
  intro c hc hot
  have get := (recover hot.before.fork.2 e hc).result run hc
  exact ⟨ctx,fun _ => get.reframe,ready _ hc (recover hot make hc)⟩

theorem openSlotRun (base : Supplied a H S v) (mode : GroupSize H k)
    (eq : a.cap = b.cap) (sub : a.shared ⊆ b.shared) (paid : Provisioned a b H k S v U)
    (legal : Legit U H x) (D u : Nat) (p : Code) :
    Gathers b p openSlot (.pair (drawer H u k D S v) x) (guideName (width D)) (surface H)
      (slotVolume k) (slotVolume k) (slotExpense H D u k)
      (fun _ => True) (FromStamp S.right H) (OnFile S H u k D v x) := by
  obtain ⟨d,s,f,rfl,dim,hf,limit,top,held⟩ := legal
  cases d with
  | zero =>
    have e := Work.same b p (slotData H u k D S v 0 s f)
    exact ⟨[],[],Nat.zero_le _,Nat.zero_le _,by simp,by simp,
      (e.R.R.R.atom (Work.zero.fork Work.zero)).weaken (Nat.zero_le _),
      fun _ _ _ => ⟨0,s,f,top,rfl,hf,fun l => by contradiction⟩⟩
  | succ d =>
    have e := Work.same b p (slotData H u k D S v (d+1) s f)
    have cap : s ≤ b.cap := by have := base.capacity; omega
    have pre := prefixRun e.R.L.R e.R.L.L cap
    by_cases z : s = baseAt (width (d+1)) s
    · have al : aligned (width (d+1)) s := ⟨_,z.symm⟩
      obtain ⟨ys,gs,ny,ng,fy,fg,run,done⟩ :=
        permitRun base mode eq sub paid held hf limit top al D u p
      have same := congrArg V.num z
      refine ⟨_,_,ny,ng,fy,fg,e.R.R.R.node (e.R.L.R.equal pre same run),?_⟩
      intro c hc hot
      have r := Work.same c p (slotData H u k D S v (d+1) s f)
      have w := prefixRun r.R.L.R r.R.L.L (show s ≤ c.cap by omega)
      have test := (r.R.L.R.fork w).seq (Work.op .eq)
      have nz : (Op.eq.apply c.cap (.pair (.num s) (.num (baseAt (width (d+1)) s)))).read ≠ 0 := by
        rw [←z]; simp [Op.apply,V.same_iff,V.left,V.right,V.read]
      have pass := (hot.node r.R.R.R).yes test nz
      exact ⟨d+1,s,f,top,rfl,hf,fun _ _ => done c hc pass⟩
    have notAligned : ¬aligned (width (d+1)) s := by
      intro al
      exact z (aligned_base al ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (width_pos _)⟩ (width_pos _)).symm
    exact ⟨[],[],Nat.zero_le _,Nat.zero_le _,by simp,by simp,
      (e.R.R.R.node (e.R.L.R.different pre (fun h => z (V.num.inj h)) (Work.zero.fork Work.zero))).weaken
        (Nat.zero_le _),
      fun _ _ _ => ⟨d+1,s,f,top,rfl,hf,fun _ al => False.elim (notAligned al)⟩⟩

def unpackLabels :=
  let ticket := arg.L.R
  let cfg := ticket.R.R.L.L.L.fork ticket.L.L
  arg.L.fork ((cfg.fork arg.R).seq findSlots)

def planLeft := unpackLabels.seq (sweep openSlot)
def guideCapacity (H k n : Nat) := H*n*slotVolume k

def leftExpense (H D u k n t : Nat) :=
  n*(tableSteps H k+1) + (findCost H t n +
    sweepBill (H*n) (slotVolume k) (slotVolume k) (slotExpense H D u k))

def PathData (S : Strip) (H u k D : Nat) (v : V) (fs : List Curve)
    (b : Budget) (ys : List (Sheet H)) (gs : List Curve) :=
  ∃ vs, (∀ f, Holds H fs f → Seen vs f H 0) ∧
    ∀ x ∈ vs, OnFile S H u k D v x b ys gs

theorem PathData.grow {fs : List Curve} (r : PathData S H u k D v fs b ys gs)
    (le : ys ⊆ ys') (lg : gs ⊆ gs') : PathData S H u k D v fs b ys' gs' := by
  obtain ⟨vs,h,a⟩ := r
  exact ⟨vs,h,fun _ m => (a _ m).more le lg⟩

theorem planLeftRun {n t : Nat} {fs : List Curve} (base : Supplied b H S v) (mode : GroupSize H k)
    (ok : ∀ f ∈ fs, Up f ∧ f (width H) ≤ width H) (held : ∀ f ∈ fs, Held U H 0 f)
    (sz : fs.length ≤ n) (lim : n ≤ width t) (fits : U.length*2 ≤ n) (D u : Nat) (p : Code) :
    Gathers b p planLeft (.pair (drawer H u k D S v) (line (surface H) fs))
      (guideName (width D)) (surface H) (guideCapacity H k n) (guideCapacity H k n)
      (leftExpense H D u k n t) (fun _ => True) (FromStamp S.right H) (PathData S H u k D v fs) := by
  obtain ⟨K,len,paid⟩ := reserve_labels b H k S v U
  let a : Budget := ⟨b.cap,K++b.shared⟩
  have cap : width H ≤ a.cap := by change width H ≤ b.cap; have := base.capacity; omega
  have sub : b.shared ⊆ a.shared := List.subset_append_right ..
  obtain ⟨vs,data,run⟩ := findRun (show 2 ≤ a.cap from base.hp) cap ok held sz lim fits p
  obtain ⟨ys,gs,ny,ng,fy,fg,w,ready⟩ := sweepRun (xs := vs) (e := id) (q := openSlot)
    (v := drawer H u k D S v) (ready := OnFile S H u k D v)
    (fun _ _ _ _ _ _ r => r.more)
    (fun x hx => openSlotRun (b := a) base mode rfl sub paid (data.legal _ hx) D u _) p
  have e := Work.same a p (V.pair (drawer H u k D S v) (line (surface H) fs))
  have box := e.L.R
  have names := e.L.fork (((box.R.R.L.L.L.fork box.L.L).fork e.R).use run)
  have charge := Work.pay (b := b) K (names.seq w)
  refine ⟨ys,gs,Nat.le_trans ny (Nat.mul_le_mul_right _ data.size),
    Nat.le_trans ng (Nat.mul_le_mul_right _ data.size),fy,fg,charge.weaken ?_,?_⟩
  · have fee := Nat.mul_le_mul_right (tableSteps H k+1) (show U.length ≤ n by omega)
    have cost := Nat.mul_le_mul_right (slotExpense H D u k+slotVolume k+slotVolume k+3) data.size
    unfold leftExpense sweepBill; omega
  intro c eq hot
  exact ⟨vs,data.covers,ready c eq (recover hot names eq)⟩

end RangeLIS.Blocks
