module

public import RangeLIS.Inventory

@[expose] public section

/-!
Gather every needed nonuniform comparison panel at a cut.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {U : Pool} {S : Strip} {H n h d D t : Nat} {b : Budget} {p : Code}
  {fs : List Curve}

def enumerateArgs (D d : Nat) (xs : V) := V.pair (.num (width D)) (slotArgs d xs)

def tagBody :=
  let order := arg.R.seq slotsOrder
  let now := (arg.R.L.fork arg.L).seq (gather printTag)
  let h := arg.R.R.L.L.minus (lit 1)
  let w := arg.R.R.L.R.quot (lit 2)
  let next := arg.R.L.fork ((h.fork w).fork (arg.L.seq onlyNext))
  let step := (now.fork (next.seq .again)).seq joinCode
  Code.test arg.R.L.L (order.keep step) (lit 0)

def allLevels := Code.fn tagBody

def tagUnit (H D t n : Nat) :=
  sortSteps (orderTime H) n t + gatherCost n (printBill D H) (H+1) +
    gatherCost n 0 2 + (n*(H+1)+1) + 1

def tagCost (H D t n d : Nat) := (d+1)*tagUnit H D t n

theorem tagPrices {r m s : Nat} (le : d+1 ≤ H) (sz : n ≤ m) (sub : s ≤ n)
    (lim : r ≤ s*(d+1+1)) :
    sortSteps (orderTime (d+1)) n t +
      (gatherCost s (printBill D (d+1)) (d+1+1) +
        (0+(0+0+gatherCost s 0 2) + tagCost H D t m d) + (r+1)) + 1 ≤
        tagCost H D t m (d+1) := by
  have l := Nat.le_trans sub sz
  have g := Nat.mul_le_mul_right (0+2+2) l
  have a : r ≤ m * (H+1) := Nat.le_trans lim (Nat.mul_le_mul l (Nat.succ_le_succ le))
  have z : printBill D (d+1) ≤ printBill D H := Nat.mul_le_mul_left _ (Nat.succ_le_succ le)
  have u := Nat.mul_le_mul l (show printBill D (d+1)+(d+1+1)+2 ≤ printBill D H+(H+1)+2 by omega)
  have e := sortMono (t := t) le sz
  rw [tagCost,tagCost,Nat.succ_mul (d+1)]
  unfold tagUnit gatherCost
  omega

theorem allLevelsRun {xs : List (Slot H d)} (hp : 2 ≤ b.cap) (cap : width H ≤ b.cap)
    (le : d ≤ H) (sz : xs.length ≤ n) (lim : n ≤ width t) (fits : U.length*2 ≤ n)
    (ready : Qualified S U xs) (D : Nat) (p : Code) :
    ∃ vs, Emitted S D n xs vs ∧ Work b p allLevels (enumerateArgs D d (line Slot.name xs))
      (line (userName (width D)) vs) (tagCost H D t n d) := by
  induction d with
  | zero =>
    have a := Work.same b tagBody (enumerateArgs D 0 (line Slot.name xs))
    exact ⟨[],⟨by simp,by simp,fun _ _ => True.intro⟩,(Work.enter (a.R.L.L.iszero Work.zero)).weaken
      (by simp [tagCost,tagUnit])⟩
  | succ d ih =>
    obtain ⟨ys,ord,order⟩ := sortRun (absCompare hp cap (d+1)) (Nat.le_trans sz lim) tagBody
    have ny : (layerBelow ys).length ≤ n :=
      Nat.le_trans (variedSize ord (fun x m => (ready x m).1)) fits
    obtain ⟨zs,seen,run⟩ := ih (by omega) ny (belowReady ord ready)
    have e := Work.same b tagBody (enumerateArgs D (d+1) (line Slot.name xs))
    have r := Work.same b tagBody (slotArgs (d+1) (line Slot.name xs))
    have args := Work.zero.fork (r.L.L.fork (r.L.R.fork r.L.R))
    have q := e.R.use ((args.fork r.R).use order)
    have v := Work.same b tagBody (V.pair (line Slot.name ys) (enumerateArgs D (d+1) (line Slot.name xs)))
    have m := (v.R.R.L.R.quot (Work.lit hp)).out (congrArg V.num (width_half d))
    have dim := v.R.R.L.L.minus (Work.lit (by omega : 1 ≤ b.cap))
    have nx := v.R.L.fork ((dim.fork m).fork (v.L.use (onlyNextRun hp cap ys _)))
    have now := (v.R.L.fork v.L).use (printAll hp cap le ys D tagBody)
    have prep := now.fork (nx.seq run.again)
    have join := joinRun (b := b) (userName (width D)) (ys.flatMap (allTags le)) zs tagBody
    have result := q.keep (prep.seq join)
    have lim := flatBound (xs := ys) (g := allTags le) (fun _ _ => Nat.le_of_eq (printedCount ..))
    exact ⟨_,seen.push sz le ready ord,(Work.enter (e.R.L.L.nz (Nat.succ_ne_zero _) result)).weaken
      (tagPrices le sz ord.size lim)⟩

def extract :=
  let root := (arg.R.L.R.fork arg.R.R).seq liftSlots
  (arg.L.fork (arg.R.L.fork root)).seq allLevels

def extractBill (H D t n : Nat) := gatherCost n 0 1 + tagCost H D t n H

theorem extractRun (hp : 2 ≤ b.cap) (cap : width H ≤ b.cap) (src : ∀ f ∈ fs, FromStamp S.right H f)
    (held : ∀ f ∈ fs, Recorded U H 0 f)
    (sz : fs.length ≤ n) (lim : n ≤ width t) (fits : U.length*2 ≤ n) (D : Nat) (p : Code) :
    ∃ vs : List (Sheet H), vs.length ≤ n*(H+1)*H ∧ (∀ s ∈ vs, Authentic S s) ∧
      (∀ f, Holds H fs f → Needs D vs f H 0) ∧
      Work b p extract (enumerateArgs D H (line (surface H) fs))
        (line (userName (width D)) vs) (extractBill H D t n) := by
  have ok : ∀ f ∈ fs, Up f ∧ f (width H) ≤ width H := by
    intro f m
    obtain ⟨_,_,_,_,rfl⟩ := src _ m
    exact ⟨padded_up _ _,padded_le ..⟩
  obtain ⟨xs,size,rename,h,w⟩ := renameList (xs := fs) (e := spanV H 0) (z := Slot.name)
    (P := fun x : Slot H H => Recorded U H x.start x.curve ∧ FromStamp S.right H x.curve)
    (fun f m => ⟨⟨0,f,(ok _ m).1,(ok _ m).2,by omega⟩,⟨held _ m,src _ m⟩,rfl⟩)
  have e := Work.same b p (enumerateArgs D H (line (surface H) fs))
  have start := e.L.fork (e.R.L.fork ((e.R.L.R.fork e.R.R).use ((liftSlotsRun H fs b p).out rename.symm)))
  obtain ⟨vs,s,run⟩ := allLevelsRun hp cap (Nat.le_refl _) (show xs.length ≤ n by omega) lim fits h D p
  refine ⟨_,s.size,s.valid,?_,(start.seq run).weaken ?_⟩
  · intro f hf
    obtain ⟨g,m,e⟩ := hf
    obtain ⟨x,hx,eq⟩ := w _ m
    simp only [Slot.name,spanV,V.pair.injEq,V.num.injEq] at eq
    have ready := s.all x hx
    obtain ⟨⟨_,z⟩,t⟩ := eq
    rw [z] at ready t
    exact ready.same x.up (t.trans e)
  · have v := Nat.mul_le_mul_right (0+1+2) sz
    unfold extractBill gatherCost
    omega

end RangeLIS.Blocks

/-!
Two constant records for each stored guide window.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {h H D i s : Nat} {b : Budget} {p : Code} {S : Strip} {f : Curve}

def nullCurve : Curve := fun _ => 0
theorem nullUp : Up nullCurve := fun _ _ _ => Nat.le_refl _
theorem unitUp : Up id := fun _ _ l => l

theorem fullName (slope : Rising 0 id f) (hf : Up f) (eq : mass h s f = width h) :
    tab h s f = tab h 0 id := by
  rw [←unit_same h s 0]
  apply tab_jumps hf unitUp
  intro i hi
  have a := slope _ (s+i) (Nat.zero_le s) (by omega)
  have e := slope (s+i) (s+i+1) (Nat.zero_le _) (by omega)
  have t := slope (s+i+1) (s+width h) (Nat.zero_le _) (by omega)
  have u := width_pos h
  unfold mass at eq
  simp only [id,jump] at *
  omega

def flatTrees (h : Nat) := V.pair (tab h 0 nullCurve) (tab h 0 id)

def bothFlat :=
  let next := (arg.quot (lit 2)).seq .again
  let zero := (lit 0).fork (arg.L.L.fork arg.L.L)
  let ones := arg.R.fork (arg.L.R.fork arg.L.R)
  let leaf := ((lit 0).fork (lit 0)).fork ((lit 1).fork (lit 0))
  Code.test (arg.minus (lit 1)) (next.keep (zero.fork ones)) leaf

theorem flatNext (h : Nat) :
    flatTrees (h+1) = .pair (.pair (.num 0) (.pair (flatTrees h).left (flatTrees h).left))
      (.pair (.num (width (h+1))) (.pair (flatTrees h).right (flatTrees h).right)) := by
  unfold flatTrees
  have a := zeroName (s := 0+width h) (h := h) nullUp (by simp [mass,nullCurve])
  change _ = tab _ _ nullCurve at a
  simp only [tab]
  rw [unit_same h (0+width h) 0,a]
  simp [mass,nullCurve,V.left,V.right]

theorem bothFlatRun (two : 2 ≤ b.cap) (h : Nat) (p : Code) :
    Work b p (.fn bothFlat) (.num (width h)) (flatTrees h) (h+1) := by
  have one : 1 ≤ b.cap := by omega
  induction h with
  | zero =>
    have e := Work.same b bothFlat (.num (width 0))
    exact Work.enter ((e.minus (Work.lit one)).iszero
      ((Work.zero.fork Work.zero).fork ((Work.lit one).fork Work.zero)))
  | succ h ih =>
    have e := Work.same b bothFlat (.num (width (h+1)))
    have a := (e.quot (Work.lit two)).out (congrArg V.num (width_half h))
    have z := Work.same b bothFlat (V.pair (flatTrees h) (.num (width (h+1))))
    have t := (Work.zero.fork (z.L.L.fork z.L.L)).fork (z.R.fork (z.L.R.fork z.L.R))
    have v := (a.use ih.again).keep (t.out (flatNext h).symm)
    have nz : width (h+1)-1 ≠ 0 := by rw [width_next]; have := width_pos h; omega
    exact Work.weaken (Work.enter ((e.minus (Work.lit one)).nz nz v)) (by omega)

def twins (s : Sheet H) :=
  [question s.base s.dim s.le nullCurve nullUp,question s.base s.dim s.le id unitUp]

theorem twinsValid (s : Sheet H) (S : Strip) : ∀ t ∈ twins s, Authentic S t := by
  intro t m
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨_,.inl rfl,nullUp,rfl⟩
  obtain rfl := List.mem_singleton.mp m
  exact ⟨_,.inr (.inl rfl),unitUp,rfl⟩

def emitFlat (argT : Code) :=
  let addr := arg.R.R.R
  let h := addr.R.L
  let w := addr.R.R.L
  let src := (((h.fork w).fork argT).fork arg.R.L).seq rightPanel
  writeCell trueFlag addr.L h w src

def makeTwins :=
  let h := arg.R.R.R.L
  (h.seq (.fn bothFlat)).keep ((emitFlat arg.L.L).fork ((emitFlat arg.L.R).fork (lit 0)))

def twinBill (H D : Nat) := H+1 + (enumCost (width D) 0 + enumCost (width D) 0)

theorem emitFlatRun (one : 1 ≤ b.cap) (cap : width H ≤ b.cap) (x : Sheet H)
    {q : Code} (D : Nat) {v : V} (a : Wire b p q (.pair v (.pair (.num (width D))
      (guideName (width D) x))) (tab x.height 0 f)) (hf : Up f) :
    Work b p (emitFlat q) (.pair v (.pair (.num (width D)) (guideName (width D) x)))
      (userName (width D) (question x.base x.dim x.le f hf)) (enumCost (width D) 0) := by
  have e := Work.same b p (.pair v (.pair (.num (width D)) (guideName (width D) x)))
  have h := e.R.R.R.R.L
  have w := e.R.R.R.R.R.L
  have data := (((h.fork w).fork a).fork e.R.L).use (queryPanelRun x.dim f hf cap one x.le D p)
  exact Work.weaken ((Work.zero.fork Work.zero).fork
    (e.R.R.R.L.fork (h.fork (w.fork data)))) (by omega)

theorem makeTwinsRun (two : 2 ≤ b.cap) (cap : width H ≤ b.cap) (x : Sheet H) (D : Nat) (p : Code) :
    Work b p makeTwins (.pair (.num (width D)) (guideName (width D) x))
      (line (userName (width D)) (twins x)) (twinBill H D) := by
  let v := V.pair (.num (width D)) (guideName (width D) x)
  have e := Work.same b p v
  have a := e.R.R.R.L.use (bothFlatRun two x.height p)
  have z := Work.same b p (.pair (flatTrees x.height) v)
  have one : 1 ≤ b.cap := by omega
  have l := emitFlatRun one cap x D z.L.L nullUp
  have r := emitFlatRun one cap x D z.L.R unitUp
  exact Work.weaken (a.keep (l.fork (r.fork Work.zero))) (by unfold twinBill; have := x.dim; omega)

theorem twinsRun (two : 2 ≤ b.cap) (cap : width H ≤ b.cap) (xs : List (Sheet H))
    (D : Nat) (p : Code) :
    Work b p (gather makeTwins) (.pair (.num (width D)) (line (guideName (width D)) xs))
      (line (userName (width D)) (xs.flatMap twins)) (gatherCost xs.length (twinBill H D) 2) :=
  gatherRun (g := twins) (fun _ _ => Nat.le_refl _) (fun x _ => makeTwinsRun two cap x D _) _

theorem twinsSize {xs : List (Sheet H)} :
    (xs.flatMap twins).length ≤ xs.length*2 :=
  flatBound (fun _ _ => Nat.le_refl _)

def withUniform (gs : List (Sheet H)) (raw : List (Panel H)) (qs : List (Sheet H)) : Archive H :=
  ⟨gs,raw,gs.flatMap twins ++ qs⟩

theorem coverAll {gs qs : List (Sheet H)} {raw : List (Panel H)}
    (full : Needs D qs f H 0) (slope : Rising 0 id f) : InPlace (withUniform gs raw qs) D f := by
  intro a h w hi le al end' hf x m eq
  by_cases t : Mixed h a f
  · exact (full.ask hf slope (zero_aligned _) (Nat.zero_le _) (by omega) al le hi t).grow
      (List.subset_append_right ..)
  obtain ⟨s,d,e,p,u,v⟩ := x
  simp only [Sheet.zone,List.cons.injEq] at eq
  obtain ⟨rfl,l,q,_⟩ := eq
  obtain rfl := width_inj l
  obtain rfl := width_inj q
  by_cases low : mass d s f = 0
  · refine ⟨question s u v nullCurve nullUp,
      List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨_,m,List.mem_cons_self ..⟩)),?_⟩
    exact userEq s u v nullUp (shifted_up hf s)
      (by rw [shiftZero]; exact (zeroName hf low).symm) D
  have high : mass d s f = width d := by unfold Mixed at t; omega
  refine ⟨question s u v id unitUp,
    List.mem_append.mpr (.inl (List.mem_flatMap.mpr
      ⟨_,m,List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩)),?_⟩
  exact userEq s u v unitUp (shifted_up hf s) (by rw [shiftZero]; exact (fullName slope hf high).symm) D

theorem withValid {gs qs : List (Sheet H)} {raw : List (Panel H)}
    (valid : ∀ t ∈ qs, Authentic S t) :
    ∀ t ∈ (withUniform gs raw qs).queries, Authentic S t := by
  intro t m
  rcases List.mem_append.mp m with l|r
  · obtain ⟨s,_,a⟩ := List.mem_flatMap.mp l
    exact twinsValid s S t a
  exact valid _ r

end RangeLIS.Blocks

/-!
Prepare the two lists of comparison panels as one search table.
-/

namespace RangeLIS.Blocks
open Code

open Fast

structure Tuning where
  gear : Gear
  D : Nat
  m : Nat
  d : Nat

namespace Tuning

def k (t : Tuning) := t.gear.inner
def u (t : Tuning) := t.gear.span
def features (t : Tuning) (H : Nat) := pages H t.D t.m t.d
def rounds (t : Tuning) (H : Nat) := levelCount (sortHeight H) t.m
def decisions (t : Tuning) (H : Nat) := t.rounds H + 2
def bill (t : Tuning) (H n : Nat) := searchBill (t.features H) n (sortHeight H)
  (panelCost H t.D) (t.rounds H)

end Tuning

structure Tuned (H : Nat) (t : Tuning) : Prop where
  levels : 0 < t.D
  height : t.D ≤ H
  scale : 0 < t.m
  span : t.m ≤ H
  depth : 0 < t.d
  stride : t.u ≤ H+1
  full : t.D ≤ t.d
  small : t.D+t.D+(t.m+1) ≤ max (H+1) 5

variable {H n : Nat} {b : Budget} {v T : V} {t : Tuning} {ys qs : List (Sheet H)} {xs : List (Panel H)}
  {p : Code} {S : Strip} {fs gs rs zs : List Curve} {I P : Pool}

theorem Tuned.pos (ok : Tuned H t) : 0 < H := Nat.lt_of_lt_of_le ok.levels ok.height

theorem Tuned.feasible (ok : Tuned H t) (cap : width H + width H ≤ b.cap) :
    Feasible b pageCmp (t.features H) (panelCost H t.D) := by
  apply pageFeasible (mp := ok.scale) (dp := ok.depth)
  · exact Nat.le_trans (width_mono ok.height) (by omega)
  have z := width_mono ok.span
  change 2^(t.m+1) ≤ b.cap
  rw [Nat.pow_succ]
  change 2^t.m ≤ width H at z
  omega

theorem count_ge {a u : Nat} (h : 0 < u) : a ≤ u * levelCount a u := by
  have e := Nat.div_add_mod a u
  have l := Nat.mod_lt a h
  rw [levelCount,Nat.mul_add,Nat.mul_one]; omega

theorem Tuned.fits (ok : Tuned H t) (cap : width H + width H ≤ b.cap)
    (dc : rankDigits ≤ b.cap) : (t.features H).ceiling ≤ b.cap := by
  change width t.D * width t.D * width (t.m+1) ≤ b.cap
  unfold width
  rw [← Nat.pow_add,← Nat.pow_add]
  have u := width_mono ok.small
  rcases Nat.le_total (H+1) 5 with q|q
  · rw [Nat.max_eq_right q] at u; exact Nat.le_trans u dc
  · rw [Nat.max_eq_left q,width_next] at u; exact Nat.le_trans u cap

def finalPanels (t : Tuning) (H : Nat) (T : V) (ys : List (Sheet H)) (xs : List (Panel H))
    (qs : List (Sheet H)) :=
  V.pair (.pair T (line (panelName (width t.D)) xs))
    (.pair (.pair (t.features H).data (line (guideName (width t.D)) ys))
      (line (userName (width t.D)) qs))

def dossier (t : Tuning) (H : Nat) (T : V) (u : Archive H) :=
  V.pair ((t.features H).request u.objects) T

def assembleKeys : Code :=
  let hints := arg.R.L.R
  let params := arg.R.L.L
  let padding := (params.L.R.fork hints).seq (gather makeTwins)
  let right := (padding.fork arg.R.R).seq joinCode
  params.fork ((hints.fork right).seq joinCode)

def finishPanels : Code :=
  let run := ((arg.L.seq (prepSearch pageCmp)).fork (arg.L.fork arg.R.L.L)).R
  assembleKeys.keep run

def finishRate (H D g : Nat) := gatherCost g (twinBill H D) 2 + (g*2+1) + (g+1)

def finalCost (t : Tuning) (H n : Nat) :=
  finishRate H t.D (guideCapacity H t.k n) + t.bill H (objectLimit H t.u t.k n)

theorem assembleRun (two : 2 ≤ b.cap) (cap : width H ≤ b.cap)
    (sy : ys.length ≤ n) (t : Tuning) (xs : List (Panel H)) (qs : List (Sheet H)) (T : V) (p : Code) :
    Work b p assembleKeys (finalPanels t H T ys xs qs)
      ((t.features H).request (withUniform ys xs qs).objects) (finishRate H t.D n) := by
  have e := Work.same b p (finalPanels t H T ys xs qs)
  have r := e.R.L.R
  have w := e.R.L.L
  have pad := (w.L.R.fork r).use (twinsRun two cap ys t.D p)
  have right := (pad.fork e.R.R).seq
    (joinRun (userName (width t.D)) (ys.flatMap twins) qs p)
  have l := joinRun (b := b) (t.features H).name (marksOf false ys)
    (marksOf true (ys.flatMap twins ++ qs)) p
  unfold Tuning.features at l
  rw [markedName,markedName] at l
  have step := w.fork ((r.fork right).seq l)
  apply Work.weaken step
  have a := Nat.mul_le_mul_right (twinBill H t.D+2+2) sy
  have u := twinsSize (xs := ys)
  rw [show (marksOf false ys).length = ys.length by simp [marksOf]]
  unfold finishRate gatherCost; omega

theorem finalRun (ok : Tuned H t) (cap : width H + width H ≤ b.cap)
    (dc : rankDigits ≤ b.cap) (group : t.k ≤ H+1) (size : Digits H 12 n)
    (sy : ys.length ≤ guideCapacity H t.k n)
    (sx : qs.length ≤ panelLimit H (stockLimit H t.u t.k n) H)
    (valid : ∀ q ∈ qs, Authentic S q) (xs : List (Panel H)) (T : V) (p : Code) :
    Work b p finishPanels (finalPanels t H T ys xs qs)
      (dossier t H T (withUniform ys xs qs)) (finalCost t H n) ∧
    ∀ c : Budget, c.cap = b.cap → Cached c p finishPanels (finalPanels t H T ys xs qs) →
      Available c pageCmp (t.features H) (withUniform ys xs qs).objects (t.decisions H) := by
  let u := withUniform ys xs qs
  have l : u.objects.length ≤ objectLimit H t.u t.k n := by
    have := twinsSize (xs := ys)
    simp only [u,withUniform,Archive.objects,marksOf,List.length_append,List.length_map,objectLimit]
    omega
  have sep : Separated (t.features H) u.objects := separatedPages (withValid valid)
  obtain ⟨run,ready⟩ := prepSearchRun (ok.feasible cap)
    (Nat.le_trans l (objectDigits ok.pos ok.stride group size)) (ok.fits cap dc) sep
    (count_ge ok.scale) ok.full p
  have e := Work.same b p (finalPanels t H T ys xs qs)
  have r := assembleRun (ok.feasible cap).two (by omega) sy t xs qs T p
  have a := Work.same b p (V.pair ((t.features H).request u.objects) (finalPanels t H T ys xs qs))
  have step := ((a.L.use run).fork (a.L.fork a.R.L.L)).R
  refine ⟨(r.keep step).weaken ?_,?_⟩
  · have inc : t.bill H u.objects.length ≤ t.bill H (objectLimit H t.u t.k n) :=
      Nat.mul_le_mul_right _ l
    simp only [Nat.add_zero,finalCost]
    exact Nat.add_le_add_left inc _
  intro c eq hot
  have h := Fast.recover hot (r.fork e) eq
  exact ready c eq (Fast.recover h.before.fork.1 a.L eq)

theorem extractRoom {z k u : Nat} (pos : 0 < u) (l : z ≤ n) (sp : P.length ≤ n)
    (len : I.length ≤ z*stampNames H + P.length) :
    z ≤ stockLimit H u k n ∧ I.length*2 ≤ stockLimit H u k n := by
  have v := Nat.mul_le_mul_right (stampNames H) (show z ≤ guideCapacity H k n + n by omega)
  have q : I.length ≤ extraNames H k n+2 := by unfold extraNames savedNames; omega
  have step := Nat.mul_le_mul q (show 2 ≤ width u from width_mono pos)
  unfold stockLimit; omega

def dispatchData (H : Nat) (t : Tuning) (S : Strip) (v : V) (fs rs : List Curve) :=
  V.pair (.pair (.pair (drawer H t.u t.k t.D S v) (bookCfg H t.u)) (t.features H).data)
    (.pair (line (surface H) fs) (line (surface H) rs))

def openRecords : Code :=
  let d := arg.L.L.L
  ((d.fork arg.R.L).seq planLeft).fork ((d.R.R.R.fork arg.R.R).seq restored)

def collectStock : Code :=
  let key := arg.R.L.L
  let gear := key.R.fork key.L.L
  let rows := arg.L.L.R.fork (arg.R.R.L.fork arg.L.R)
  let slot := key.L.L.fork (key.R.R.fork arg.L.R)
  let tags := slot.seq extract
  ((gear.fork rows).seq buildSupply).fork ((arg.R.L.R.fork arg.L.L.L).fork tags)

def dispatch := openRecords.keep (collectStock.seq finishPanels)

def dispatchCost (H : Nat) (t : Tuning) (n : Nat) :=
  (leftExpense H t.D t.u t.k n (sortHeight H) + restoredCost H n) +
  ((supplyCost H t.D t.u t.k n + extractBill H t.D (sortHeight H) (stockLimit H t.u t.k n)) + finalCost t H n)

structure Collected (b : Budget) (H : Nat) (t : Tuning) (S : Strip) (v : V)
    (fs rs gs zs : List Curve) (T : V) (ys : Archive H) : Prop where
  bands : SavedBands b H S v rs zs
  paths : PathData S H t.u t.k t.D v fs b ys.guides gs
  supply : InStock b H t.D t.u fs gs zs T ys.plain
  locate : ∀ x y, Holds H zs (S.right x y) → InPlace ys t.D (S.right x y)
  search : Available b pageCmp (t.features H) ys.objects (t.decisions H)

theorem dispatchRun (ok : Tuned H t) (group : GroupSize H t.k) (pos : 0 < t.u)
    (size : Digits H 12 n) (dc : rankDigits ≤ b.cap)
    (data : Supplied b H S v) (pool : History b H S.word v S.first S.last P)
    (hf : ∀ f ∈ fs, Up f ∧ f (width H) ≤ width H) (held : ∀ f ∈ fs, Held I H 0 f)
    (hr : ∀ f ∈ rs, Up f ∧ f (width H) ≤ width H)
    (si : I.length*2 ≤ n) (sp : P.length ≤ n) (sf : fs.length ≤ n) (sr : rs.length ≤ n)
    (p : Code) :
    ∃ T ys, Work b p dispatch (dispatchData H t S v fs rs)
        (dossier t H T ys) (dispatchCost H t n) ∧
      ∀ c : Budget, c.cap = b.cap → Cached c p dispatch (dispatchData H t S v fs rs) →
        ∃ gs zs, Collected c H t S v fs rs gs zs T ys := by
  have cap : width H+1 ≤ b.cap := by have := data.capacity; omega
  obtain ⟨ys,gs,sy,sg,_,vg,guide,path⟩ := planLeftRun data group hf held sf
    (size.more (show 12 ≤ rankDigits by decide)).asWidth si t.D t.u p
  obtain ⟨zs,len,vz,rep,keep⟩ := restoredRun data hr
  have src : ∀ g ∈ gs++zs, FromStamp S.right H g := by
    intro g m; rcases List.mem_append.mp m with h|h
    · exact vg g h
    exact vz g h
  obtain ⟨T,xs,_,build,read⟩ := supplyRun ok.pos ok.stride group.bound size dc cap pos data
    pool src hf held (by omega) sp sg sf (by omega) t.D p
  obtain ⟨U,us,all⟩ := manyRecorded data pool vz
  have stock := (stockDigits ok.pos ok.stride group.bound size).more (show 29 ≤ rankDigits by decide)
  have room := extractRoom (k := t.k) pos (show zs.length ≤ n by omega) sp us
  obtain ⟨qs,sq,valid,atHome,print⟩ := extractRun data.hp (Nat.le_trans (Nat.le_succ _) cap) vz
    all room.1 stock.asWidth room.2 t.D p
  have bound := Nat.le_trans sq (Nat.mul_le_mul_left _ (Nat.le_succ _))
  obtain ⟨finish,ready⟩ := finalRun (b := b) ok (by have := data.capacity; omega)
    dc group.bound size sy bound valid xs T p
  let x := dispatchData H t S v fs rs
  have e := Work.same b p x
  have d := e.L.L.L
  have l := d.fork e.R.L
  have r := d.R.R.R.fork e.R.R
  have a := (l.use guide).fork (r.use rep.reframe)
  let y := V.pair (duo (guideName (width t.D)) (surface H) ys gs) (line (surface H) zs)
  have g := Work.same b p (V.pair y x)
  have gear := g.R.L.L.R.fork g.R.L.L.L.L
  have rows := g.L.L.R.fork (g.R.R.L.fork g.L.R)
  have head := gear.fork rows
  have tags := (g.R.L.L.L.L.fork (g.R.L.L.R.R.fork g.L.R)).use print
  have f := (head.use build).fork ((g.R.L.R.fork g.L.L.L).fork tags)
  refine ⟨T,withUniform ys xs qs,(a.keep (f.seq finish)).weaken ?_,?_⟩
  · have z : restoredCost H rs.length ≤ restoredCost H n :=
      Nat.succ_le_succ (Nat.mul_le_mul_right _ sr)
    simp only [dispatchCost,Nat.add_zero,Nat.zero_add]
    exact Nat.add_le_add_right (Nat.add_le_add_left z _) _
  intro c eq hot
  have p := hot.before.fork.1.fork
  have rdy := Fast.recover hot (a.fork e) eq
  have left := path c eq (Fast.recover p.1 l eq)
  have right := keep c eq ((Fast.recover p.2 r eq).call (.enter _)).2
  have stock := read c eq (Fast.recover rdy.before.fork.1 head eq)
  refine ⟨gs,zs,right,left,stock,?_,ready c eq (Fast.recover rdy f eq)⟩
  intro x y onList
  apply coverAll (atHome _ onList)
  intro i j _ l
  have z := padded_slope (S.row x) y l
  change i + padded (S.row x) y j ≤ j + padded (S.row x) y i
  omega

end RangeLIS.Blocks

/-!
Install the accelerated search structures for an entire position split.
Histories and bands in both orientations are included in the charge.
-/

namespace RangeLIS.Blocks
open Code

open Fast

structure Situated (cap H : Nat) (t : Tuning) (A : List Nat) (F : V) : Prop
    extends Sized cap H t.gear A F where
  ok : Tuned H t

structure Collection (b : Budget) (H : Nat) (t : Tuning) (A : List Nat) (F : V) (L X R : Nat)
    (T : V) (ys : Archive H) : Prop where
  stock : ∃ U W fs rs gs zs,
    SideReady b H t.u A (view H 0 F) L X U fs ∧
    SideReady b H t.u (reflect (width H) A) (view H A.length F) (A.length-R) (A.length-X) W rs ∧
    Supplied b H (fromRight H A X R) (view H A.length F) ∧
    Collected b H t (fromRight H A X R) (view H A.length F) fs rs gs zs T ys

variable {t : Tuning} {H D L X R : Nat} {F : V} {b : Budget} {A : List Nat} {U W : Pool}

def trays (H : Nat) (t : Tuning) (A : List Nat) (F : V) (L X R : Nat) :=
  V.pair (t.features H).data (.pair (.num (width t.u)) (cutData H t.gear A F L X R))

def stockTrays : Code :=
  let x := arg.R
  let sh := x.R.R.L.L
  let cfg := (x.R.L.L.fork x.L).fork (sh.L.fork sh.R.L)
  let d := arg.L.L.L.fork (x.seq makeTicket)
  let key := (d.fork cfg).fork arg.L
  (key.fork ((x.seq leftBands).fork (x.seq rightBands))).seq dispatch

def trayCost (H : Nat) (t : Tuning) (D : Nat) :=
  windowSteps H t.u D + windowSteps H t.u D +
  dispatchCost H t (leftLimit H t.u D)

theorem trayRun (src : Situated b.cap H t A F)
    (lx : L ≤ X) (xr : X ≤ R) (rr : R ≤ A.length)
    (ls : X-L ≤ D) (rs : R-X ≤ D) (dim : D ≤ width H)
    (left : History b H A (view H 0 F) L X U)
    (right : History b H (reflect (width H) A) (view H A.length F) (A.length-R) (A.length-X) W)
    (lc : U.length ≤ histCost H D) (rc : W.length ≤ histCost H D) (p : Code) :
    ∃ T ys, Work b p stockTrays (trays H t A F L X R) (dossier t H T ys) (trayCost H t D) ∧
      ∀ c : Budget, c.cap = b.cap → Cached c p stockTrays (trays H t A F L X R) →
        Collection c H t A F L X R T ys := by
  let S := fromRight H A X R
  let v := view H A.length F
  let u := t.u
  let x := V.pair (.num (width u)) (cutData H t.gear A F L X R)
  have cap : width H+1 ≤ b.cap := by have := src.capacity; omega
  have small : (reflect (width H) A).length ≤ width H := by simpa using src.order
  have le : A.length-R ≤ A.length-X := Nat.sub_le_sub_left xr _
  have sup : Supplied b H S v := ⟨src.capacity,le,small,src.valid.reflect,W,right⟩
  obtain ⟨fs,f,l,lh⟩ := windowRun cap src.array.forward src.order
    (Nat.le_trans xr rr) lx ls left u p
  obtain ⟨ts,z,r,rh⟩ := windowRun cap src.array.backward small (by simp) le
    (show A.length-X-(A.length-R) ≤ D by omega) right u p
  obtain ⟨I,si,lf⟩ := f.pool
  have tail : groupCount H u D ≤ leftLimit H u D := Nat.le_add_right ..
  have pool : (I++U).length*2 ≤ leftLimit H u D := by
    rw [List.length_append,leftLimit]; omega
  have sp : W.length ≤ leftLimit H u D := by unfold leftLimit; omega
  obtain ⟨T,ys,work,post⟩ := dispatchRun src.ok src.groups src.jump
    (leftDigits src.height src.ok.stride dim) src.digits sup right f.valid lf z.valid pool sp
    (Nat.le_trans f.size tail) (Nat.le_trans z.size tail) p
  have e := Work.same b p x
  have sh := e.R.R.L.L
  have bands := e.L.fork sh.R.R
  have settings := e.R.L
  have key := (settings.R.L.fork e.L).fork settings.R.R
  have lf := (bands.fork e.R.R).use l
  have rt := (bands.fork settings.R.R.R).use r
  have a := Work.same b p (trays H t A F L X R)
  have d := a.L.L.L.fork (a.R.use key)
  have w := a.R.R.R.L.L
  have cfg := (a.R.R.L.L.fork a.R.L).fork (w.L.fork w.R.L)
  have init := ((d.fork cfg).fork a.L).fork ((a.R.use lf).fork (a.R.use rt))
  refine ⟨T,ys,(init.seq work).weaken (by simp only [trayCost,Nat.zero_add]; exact Nat.le_refl _),?_⟩
  intro c eq hot
  have m := hot.before.fork.2.fork
  have left' := lh c eq (Fast.recover (Fast.recover m.1 a.R eq) (bands.fork e.R.R) eq)
  have right' := rh c eq (Fast.recover (Fast.recover m.2 a.R eq) (bands.fork settings.R.R.R) eq)
  have sup' : Supplied c H S v :=
    ⟨eq.symm ▸ src.capacity,le,small,src.valid.reflect,W,right'.hist⟩
  obtain ⟨gs,zs,h⟩ := post c eq (Fast.recover hot init eq)
  exact ⟨U,W,fs,ts,gs,zs,left',right',sup',h⟩

def atSplit (H : Nat) (t : Tuning) (A : List Nat) (F : V) (L X R : Nat) :=
  V.pair (t.features H).data (cutData H t.gear A F L X R)

def installBody := (arg.L.fork (arg.R.seq scaleCut)).seq (arg.R.L.fork stockTrays)
def install := Code.fn installBody

def installation (H : Nat) (t : Tuning) (D : Nat) :=
  histCost H D + histCost H D + (t.u+1+trayCost H t D+1)

def Accessible (b : Budget) (H : Nat) (t : Tuning) (A : List Nat) (F : V) (L X R : Nat) :=
  ∃ T ys, Collection b H t A F L X R T ys ∧
    ∀ p, Wire b p install (atSplit H t A F L X R) (savedCut t.u (dossier t H T ys))

theorem Situated.prep (src : Situated b.cap H t A F)
    (lx : L ≤ X) (xr : X ≤ R) (rr : R ≤ A.length)
    (ls : X-L ≤ D) (rs : R-X ≤ D) (dim : D ≤ width H) (p : Code) :
    let x := atSplit H t A F L X R
    ∃ v, Work b p install x v (installation H t D) ∧
      ∀ c : Budget, c.cap = b.cap → Cached c p install x → Accessible c H t A F L X R := by
  have cap : width H+1 ≤ b.cap := by have := src.capacity; omega
  obtain ⟨I,U,ic,uc,left⟩ := history cap src.array.forward src.valid src.order lx
    (Nat.le_trans xr rr)
  obtain ⟨J,W,jc,wc,right⟩ := history cap src.array.backward src.valid.reflect
    (by simpa using src.order) (show A.length-R ≤ A.length-X by omega) (by simp)
  let a : Budget := ⟨b.cap,(I++J)++b.shared⟩
  have lsub : I ⊆ a.shared := List.Subset.trans (List.subset_append_left _ _) (List.subset_append_left ..)
  have rsub : J ⊆ a.shared := List.Subset.trans (List.subset_append_right _ _) (List.subset_append_left ..)
  have i := histCost.mono H ls
  have j := histCost.mono H (show A.length-X-(A.length-R) ≤ D by omega)
  obtain ⟨T,ys,call,post⟩ := trayRun (b := a) src lx xr rr ls rs dim (left.more rfl lsub)
    (right.more rfl rsub) (Nat.le_trans uc i) (Nat.le_trans wc j) installBody
  have e := Work.same a installBody (cutData H t.gear A F L X R)
  have u : width t.u ≤ a.cap := by
    apply Nat.le_trans (width_mono src.ok.stride)
    change width (H+1) ≤ b.cap
    rw [width_next]
    have := src.capacity
    omega
  have v := Work.same a installBody (atSplit H t A F L X R)
  have seed := v.L.fork (v.R.use ((e.L.L.use (arityRun u installBody)).fork e))
  have f := Work.same a installBody (trays H t A F L X R)
  have run := Work.enter (f := p) (seed.seq (f.R.L.fork call))
  have cold := Work.pay (b := b) (I++J) run
  refine ⟨_,cold.weaken ?_,?_⟩
  · simp only [List.length_append,installation,Nat.add_zero,Nat.zero_add]; omega
  intro c eq hot
  exact ⟨_,_,post c eq (Fast.recover hot.body seed eq).fork.2,fun _ => (hot.result cold eq).reframe⟩

end RangeLIS.Blocks

/-!
Build the position tree. Each invocation prepares one clipped split.
-/

namespace RangeLIS.Blocks
open Code

open Fast

def treeArgs (H : Nat) (t : Tuning) (n : Nat) (F : V) (s h : Nat) :=
  V.pair (t.features H).data (divideArgs H t.gear n F s h)

def loadSplit := (arg.L.fork (arg.R.seq prepareSide)).seq install

def populateBody : Code :=
  let next := ((arg.L.fork (divideLeft arg.R)).seq .again).fork
    ((arg.L.fork (divideRight arg.R)).seq .again)
  let branch := Code.test (arg.R.R.R.quot (lit 2)) next (lit 0)
  (loadSplit.fork branch).seq (lit 0)

def populate := Code.fn populateBody

def treeTime (H : Nat) (t : Tuning) : Nat → Nat
  | 0 => installation H t (width 0) + 1
  | h+1 => installation H t (width (h+1)) + (treeTime H t h + treeTime H t h) + 1

variable {b : Budget} {H s h : Nat} {t : Tuning} {A : List Nat} {F : V} {p : Code}

theorem Situated.here (src : Situated b.cap H t A F) (top : s+width h ≤ width H) (p : Code) :
    let x := treeArgs H t A.length F s h
    ∃ v, Work b p loadSplit x v (installation H t (width h)) ∧
      ∀ c : Budget, c.cap = b.cap → Cached c p loadSplit x →
        Accessible c H t A F (min s A.length) (pivot A.length s h) (min (s+width h) A.length) := by
  have both := center_bound s h
  have w := side_work (b := b) src.toSource top p
  have lx : min s A.length ≤ pivot A.length s h := by unfold pivot; omega
  have xr : pivot A.length s h ≤ min (s+width h) A.length := by unfold pivot; omega
  obtain ⟨v,run,h'⟩ := src.prep (b := b) (D := width h) lx xr (by omega)
    (by unfold pivot; omega) (by unfold pivot; omega) (by omega) p
  have e := Work.same b p (treeArgs H t A.length F s h)
  have key := e.L.fork (e.R.use w)
  exact ⟨_,key.use run,fun c eq hot => h' c eq (Fast.recover hot key eq)⟩

theorem populateRun (src : Situated b.cap H t A F) (top : s+width h ≤ width H) (p : Code) :
    Work b p populate (treeArgs H t A.length F s h) (.num 0) (treeTime H t h) := by
  have two := src.two (b := b)
  induction h generalizing s with
  | zero =>
    have w := Work.same b populateBody (treeArgs H t A.length F s 0)
    have z : Wire b populateBody (arg.R.R.R.quot (lit 2)) (treeArgs H t A.length F s 0)
        (.num 0) := w.R.R.R.quot (Work.lit two)
    obtain ⟨v,f,_⟩ := src.here (b := b) top populateBody
    exact Work.enter ((f.fork (z.iszero Work.zero)).seq Work.zero)
  | succ h ih =>
    have w := Work.same b populateBody (treeArgs H t A.length F s (h+1))
    obtain ⟨l,r⟩ := w.R.subtrees two (Nat.le_trans top (src.room (b := b)))
    have wh := width_next h
    have left := (w.L.fork l).use (ih (by omega)).again
    have right := (w.L.fork r).use (ih (by omega)).again
    have pos := Nat.ne_of_gt (width_pos h)
    obtain ⟨v,f,_⟩ := src.here (b := b) top populateBody
    exact Work.enter ((f.fork ((w.R.half two).nz pos (left.fork right))).seq Work.zero)

theorem populatedHere (src : Situated b.cap H t A F) (top : s+width h ≤ width H)
    (run : Cached b p populate (treeArgs H t A.length F s h)) :
    Accessible b H t A F (min s A.length) (pivot A.length s h) (min (s+width h) A.length) := by
  obtain ⟨_,_,h⟩ := src.here (b := b) top populateBody
  exact h b rfl run.body.before.fork.1

theorem populatedBelow (src : Situated b.cap H t A F) (top : s+width (h+1) ≤ width H)
    (run : Cached b p populate (treeArgs H t A.length F s (h+1))) :
    Cached b arg populate (treeArgs H t A.length F s h) ∧
    Cached b arg populate (treeArgs H t A.length F (s+width h) h) := by
  have two := src.two (b := b)
  have w := Work.same b populateBody (treeArgs H t A.length F s (h+1))
  obtain ⟨l,r⟩ := w.R.subtrees two (Nat.le_trans top (src.room (b := b)))
  have branch := (run.body.before.fork.2.yes (w.R.half two) (Nat.ne_of_gt (width_pos h))).fork
  exact ⟨(branch.1.after (w.L.fork l)).unroll,(branch.2.after (w.L.fork r)).unroll⟩

end RangeLIS.Blocks
