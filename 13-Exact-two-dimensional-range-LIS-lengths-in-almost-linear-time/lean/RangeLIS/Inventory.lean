module

public import RangeLIS.BandRecovery
public import RangeLIS.FastIndex

@[expose] public section

/-!
Capacity of the joint book and jump library at a cut.
The same fixed rank length suffices for the combined list of panels.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {H u k n D : Nat} {b : Budget} {v : V} {S : Strip}
  {I P : Pool} {fs gs zs : List Curve} {U : List V}

def extraNames (H k n : Nat) := savedNames H (guideCapacity H k n+n) n+n
def stockLimit (H u k n : Nat) :=
  (guideCapacity H k n+n+1+n) + (extraNames H k n+2)*width u
def objectLimit (H u k n : Nat) :=
  (guideCapacity H k n)*3 + panelLimit H (stockLimit H u k n) H

theorem guideDigits (hp : 0 < H) (group : k ≤ H+1) (size : Digits H 12 n) :
    Digits H 18 (guideCapacity H k n) := by
  have w : H+1 ≤ width H := Nat.lt_two_pow_self
  have a := digitsWidth hp group
  exact ((Digits.unit (by omega : H ≤ width H)).prod size).prod
    (a.prod (a.sum hp (Digits.unit (width_pos H))))

theorem stockDigits (hp : 0 < H) (span : u ≤ H+1) (group : k ≤ H+1)
    (size : Digits H 12 n) : Digits H 29 (stockLimit H u k n) := by
  have w : H+1 ≤ width H := Nat.lt_two_pow_self
  have h := Digits.unit w
  have l := Digits.unit (by omega : H ≤ width H)
  have one := Digits.unit (width_pos H)
  have two := Digits.unit (by omega : 2 ≤ width H)
  have g := (guideDigits hp group size).sum hp size
  have stamp : Digits H 4 (stampNames H) := l.sum hp ((h.sum hp one).prod h)
  exact (((g.sum hp one).sum hp size).sum hp
    (((((g.prod stamp).sum hp size).sum hp size).sum hp two).prod (digitsWidth hp span)))

theorem objectDigits (hp : 0 < H) (span : u ≤ H+1) (group : k ≤ H+1)
    (size : Digits H 12 n) : objectLimit H u k n ≤ width (sortHeight H) := by
  have h := Digits.unit (show H+1 ≤ width H from Nat.lt_two_pow_self)
  have three : Digits H 2 3 := Nat.le_trans (show 3 ≤ width 2 by decide)
    (digitsWidth hp (by omega) : Digits H 2 (width 2))
  exact (((guideDigits hp group size).prod three).sum hp (((stockDigits hp span group size).prod h).prod h)).asWidth

theorem stockRoster (hp : 0 < H) (span : u ≤ H+1) (group : k ≤ H+1)
    (size : Digits H 12 n) (dc : rankDigits ≤ b.cap) (cap : width H+1 ≤ b.cap) (pos : 0 < u)
    (sz : U.length ≤ extraNames H k n) :
    Roster b H u (width H) (width H) (stockLimit H u k n) rankDigits (sortHeight H) U := by
  have m := (stockDigits hp span group size).more (show 29 ≤ rankDigits by decide)
  refine ⟨by have := width_pos H; omega,cap,by omega,m.asWidth,m,width_pos _,by omega,dc,pos,?_⟩
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right sz 2)) (Nat.le_add_left ..)

theorem jointStock (data : Supplied b H S v) (pool : History b H S.word v S.first S.last P)
    (src : ∀ g ∈ gs++zs, FromStamp S.right H g)
    (ok : ∀ f ∈ fs, Up f ∧ f (width H) ≤ width H) (held : ∀ f ∈ fs, Held I H 0 f)
    (si : I.length ≤ n) (sp : P.length ≤ n) (sg : gs.length ≤ guideCapacity H k n)
    (sz : zs.length ≤ n) :
    ∃ W : List V, W.length ≤ extraNames H k n ∧
      (∀ g ∈ rightWords gs zs, Up g ∧ g (width H) ≤ width H) ∧
      (∀ g ∈ rightWords gs zs, Kept W H (surface H g)) ∧
      (∀ g ∈ fs++zs, Up g ∧ g (width H) ≤ width H) ∧
      ∀ g ∈ fs++zs, Kept W H (surface H g) := by
  obtain ⟨L,len,store⟩ := allKept (Q := []) (rs := []) data pool src (by simp) (by simp)
  have valid := correctRight (rs := []) src (by simp)
  simp only [rightWords,List.append_nil] at valid store
  have bound : L.length ≤ savedNames H (guideCapacity H k n+n) n := by
    rw [List.length_append,List.length_nil,Nat.zero_add] at len
    exact Nat.le_trans len (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add sg sz)) sp)
  refine ⟨L++I.map Label.value,?_,valid,fun g h => (store g h).more (List.subset_append_left ..),?_,?_⟩
  · rw [List.length_append,List.length_map]; exact Nat.add_le_add bound si
  · intro f m
    rcases List.mem_append.mp m with h|h
    · exact ok f h
    exact valid f (.tail _ (List.mem_append.mpr (.inr h)))
  intro f m
  rcases List.mem_append.mp m with h|h
  · exact (heldKept (held _ h) (ok _ h).1).more (List.subset_append_right ..)
  exact (store f (.tail _ (List.mem_append.mpr (.inr h)))).more (List.subset_append_left ..)

def supplyData (H D u : Nat) (fs gs zs : List Curve) :=
  V.pair (.pair (bookCfg H u) (.num (width D)))
    (.pair (line (surface H) gs) (.pair (line (surface H) fs) (line (surface H) zs)))

def buildSupply :=
  let key := arg.L.L
  let book := (key.fork (arg.R.L.fork arg.R.R.R)).seq rightCode
  let cfg := ((arg.L.R.fork key.L.R).fork key.R.R).fork key.R.L
  let next := (cfg.fork (arg.R.R.seq joinCode)).seq library
  book.fork next

def supplyCost (H D u k n : Nat) :=
  let s := stockLimit H u k n
  rightTime H u s (guideCapacity H k n) + ((n+1)+libraryBill H D u s (sortHeight H) H)

structure InStock (b : Budget) (H D u : Nat) (fs gs zs : List Curve) (T : V)
    (ys : List (Panel H)) : Prop where
  book : Searchable b H u gs zs T
  read : ∀ f, Holds H (fs++zs) f → Routed b H u f ∧ StoredWords b H D ys f

theorem InStock.more {c : Budget} {T : V} {ys xs : List (Panel H)}
    (cur : InStock c H D u fs gs zs T ys) (sub : ys ⊆ xs) :
    InStock c H D u fs gs zs T xs := by
  refine ⟨cur.book,?_⟩
  intro f h
  obtain ⟨a,b⟩ := cur.read f h
  exact ⟨a,b.grow (growPanels sub)⟩

theorem supplyRun (hp : 0 < H) (span : u ≤ H+1) (group : k ≤ H+1)
    (size : Digits H 12 n) (dc : rankDigits ≤ b.cap) (cap : width H+1 ≤ b.cap) (pos : 0 < u)
    (data : Supplied b H S v) (pool : History b H S.word v S.first S.last P)
    (src : ∀ g ∈ gs++zs, FromStamp S.right H g)
    (ok : ∀ f ∈ fs, Up f ∧ f (width H) ≤ width H) (held : ∀ f ∈ fs, Held I H 0 f)
    (si : I.length ≤ n) (sp : P.length ≤ n) (sg : gs.length ≤ guideCapacity H k n)
    (sf : fs.length ≤ n) (sz : zs.length ≤ n) (D : Nat) (p : Code) :
    ∃ T ys, ys.length ≤ panelLimit H (stockLimit H u k n) H ∧
      Work b p buildSupply (supplyData H D u fs gs zs)
        (.pair T (line (panelName (width D)) ys)) (supplyCost H D u k n) ∧
      ∀ c : Budget, c.cap = b.cap → Cached c p buildSupply (supplyData H D u fs gs zs) →
        InStock c H D u fs gs zs T ys := by
  obtain ⟨U,sU,val,books,all,kept⟩ := jointStock data pool src ok held si sp sg sz
  have roster := stockRoster hp span group size dc cap pos sU
  have sr : (rightWords gs zs).length ≤ stockLimit H u k n := by
    rw [rightWords,List.length_cons,List.length_append,stockLimit]
    omega
  obtain ⟨T,setup,book⟩ := catalogRight roster val books sr sg p
  obtain ⟨xs,len,names,words,reps⟩ := renameList (xs := fs++zs) (e := surface H)
    (z := StripWord.name) (P := fun x : StripWord H (width H) => Kept U H x.name)
    (fun f h => ⟨⟨f,(all f h).1,mass_le (all f h).1 (by rw [Nat.zero_add]; exact (all f h).2)⟩,
      kept _ h,rfl⟩)
  have small : xs.length ≤ stockLimit H u k n := by
    rw [len,List.length_append,stockLimit]; omega
  have room := Nat.le_trans (Nat.mul_le_mul_left (U.length+2) (show 2 ≤ width u by
    have : u+1 ≤ width u := Nat.lt_two_pow_self; omega)) roster.room
  obtain ⟨ys,sz,build,ready⟩ := libraryRun roster.hp roster.mc (Nat.le_refl H) small roster.size
    room words D u
  let x := supplyData H D u fs gs zs
  have e := Work.same b p x
  have cfg := e.L.L
  have q := cfg.fork (e.R.L.fork e.R.R.R)
  have key := ((e.L.R.fork cfg.L.R).fork cfg.R.R).fork cfg.R.L
  have list := (e.R.R.use (joinRun (surface H) fs zs p)).out names.symm
  have boot := key.fork list
  have step := boot.seq build.reframe
  refine ⟨T,ys,sz,((q.use setup).fork step).weaken ?_,?_⟩
  · simp only [supplyCost,Nat.zero_add]; omega
  intro c eq hot
  refine ⟨book c eq (Fast.recover hot.fork.1 q eq),?_⟩
  intro f h
  obtain ⟨g,mem,id⟩ := h
  obtain ⟨y,m,out⟩ := reps g mem
  apply Annotated.finish
  exact ready c eq ((Fast.recover hot.fork.2 boot eq).call (.enter _)).2 f ⟨y,m,out.trans id⟩

end RangeLIS.Blocks

/-!
Bound the absolute labels of nonconstant panels. A continued profile adds only one boundary path.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {U P : Pool} {s d h a H : Nat} {w : List Nat} {f g : Curve} {b : Budget}
  {v : V} {S : Strip} {zs : List Curve}

def Mixed (d s : Nat) (f : Curve) := mass d s f ≠ 0 ∧ mass d s f ≠ width d

/-- A subtree consisting exclusively of zeros or exclusively of
ones does not require an absolute label. -/
def Recorded (U : Pool) : Nat → Nat → Curve → Prop
  | 0,_,_ => True
  | d+1,s,f =>
    (Mixed (d+1) s f → lab (d+1) s f ∈ U) ∧ Recorded U d s f ∧ Recorded U d (s+width d) f

theorem Recorded.more (m : Recorded U d s f) (t : U ⊆ P) : Recorded P d s f := by
  induction d generalizing s with
  | zero => trivial
  | succ d ih =>
    exact ⟨fun c => t (m.1 c),ih m.2.1,ih m.2.2⟩

theorem Recorded.held (m : Held U d s f) : Recorded U d s f := by
  induction m with
  | leaf => trivial
  | link hl _ _ a c => exact ⟨fun h => hl h.1,a,c⟩

theorem recordedOne (U : Pool) (d s : Nat) : Recorded U d s id := by
  induction d generalizing s with
  | zero => trivial
  | succ d ih => exact ⟨fun t => False.elim (t.2 (by simp [mass])),ih s,ih (s+width d)⟩

theorem Recorded.change (m : Recorded U d s f) (eq : tab d s f = tab d s g) :
    Recorded U d s g := by
  induction d generalizing s with
  | zero => trivial
  | succ d ih =>
    have k := eq
    simp only [tab,V.pair.injEq,V.num.injEq] at k
    refine ⟨fun t => ?_,ih m.2.1 k.2.1,ih m.2.2 k.2.2⟩
    unfold lab
    rw [← eq]
    exact m.1 (by unfold Mixed; rw [k.1]; exact t)

theorem recordLink (l : Recorded U d s f) (r : Recorded U d (s+width d) f) :
    Recorded (lab (d+1) s f::U) (d+1) s f :=
  ⟨fun _ => List.mem_cons_self ..,l.more (List.subset_cons_of_subset _ (List.Subset.refl _)),
    r.more (List.subset_cons_of_subset _ (List.Subset.refl _))⟩

theorem recordedPad (src : Held U h s (score w a)) (lo : s ≤ a) (hi : a ≤ s+width h) :
    ∃ L : Pool, L.length ≤ h ∧ Recorded (L++U) h s (padded w a) := by
  induction h generalizing s with
  | zero => exact ⟨[],Nat.le_refl _,trivial⟩
  | succ h ih =>
    have wh := width_next h
    rcases Nat.le_total a (s+width h) with lt|gt
    · obtain ⟨L,size,left⟩ := ih src.left lo lt
      have right : Recorded (L++U) h (s+width h) (padded w a) :=
        (Recorded.held (src.right.extend L)).change (extendFloor_after w lt)
      exact ⟨_::L,Nat.succ_le_succ size,recordLink left right⟩
    · obtain ⟨L,size,right⟩ := ih (s := s+width h) src.right gt (by omega)
      have left : Recorded (L++U) h s (padded w a) :=
        (recordedOne ..).change (extendFloor_before w gt)
      exact ⟨_::L,Nat.succ_le_succ size,recordLink left right⟩

theorem stampRecorded (data : Supplied b H S v) (pool : History b H S.word v S.first S.last P)
    (src : FromStamp S.right H f) :
    ∃ L : Pool, L.length ≤ stampNames H ∧ Recorded (L++P) H 0 f := by
  obtain ⟨x,y,_,hy,rfl⟩ := src
  have := data.capacity
  have := data.order
  obtain ⟨M,mc,q⟩ := (pool.profile (by omega) data.size data.values
    (Nat.le_max_left S.first (S.last-x)) (by omega) hy arg).2
  obtain ⟨L,len,e⟩ := recordedPad q (Nat.zero_le _) (by omega)
  exact ⟨L++M,by rw [List.length_append,stampNames]; omega,by rw [List.append_assoc]; exact e⟩

theorem manyRecorded (data : Supplied b H S v) (pool : History b H S.word v S.first S.last P)
    (src : ∀ f ∈ zs, FromStamp S.right H f) :
    ∃ U : Pool, U.length ≤ zs.length*stampNames H + P.length ∧
      ∀ f ∈ zs, Recorded U H 0 f := by
  obtain ⟨L,sz,t⟩ := collect (P := fun f W => Recorded (W++P) H 0 f)
    (fun _ _ _ h sub => h.more (List.append_subset.mpr ⟨sub.trans (List.subset_append_left ..),
      List.subset_append_right ..⟩)) (fun _ m => stampRecorded data pool (src _ m))
  exact ⟨L++P,by rw [List.length_append]; omega,t⟩

variable {D i e n : Nat} {p : Code} {ps qs : List (Sheet H)}

theorem HasQuery.grow {x : Sheet H} (h : HasQuery D ps x) (sub : ps ⊆ qs) :
    HasQuery D qs x := by
  obtain ⟨y,m,l⟩ := h; exact ⟨y,sub m,l⟩

theorem userEq (a : Nat) (hi : h ≤ H) (le : e ≤ h) (hf : Up f) (hg : Up g)
    (eq : tab h 0 f = tab h 0 g) (D : Nat) :
    userName (width D) (question a hi le f hf) = userName (width D) (question a hi le g hg) := by
  have z : ∀ n, panelName n (queryPanel hi e f hf) = panelName n (queryPanel hi e g hg) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold panelName at *
      rw [itemsNext,itemsNext,line,line,ih]
      simp only [queryPanel,Token.name,wordToken,eq]
  unfold userName Sheet.name
  simp only [question,z]

theorem shiftZero (g : Curve) (a h : Nat) : tab h 0 (shifted g a) = tab h a g := by
  rw [tab_shift,Nat.add_zero]

def Needs (D : Nat) (ps : List (Sheet H)) (f : Curve) : Nat → Nat → Prop
  | 0,_ => True
  | d+1,s => Mixed (d+1) s f →
    (∀ hi : d+1 ≤ H, ∀ w, ∀ le : w ≤ d+1, ∀ hf : Up f,
       HasQuery D ps (question s hi le (shifted f s) (shifted_up hf s))) ∧
     Needs D ps f d s ∧ Needs D ps f d (s+width d)

theorem Needs.more (m : Needs D ps f d s) (t : ps ⊆ qs) : Needs D qs f d s := by
  induction d generalizing s with
  | zero => trivial
  | succ d ih =>
    intro l
    obtain ⟨x,u,v⟩ := m l
    exact ⟨fun hi i le hf => (x hi i le hf).grow t,ih u,ih v⟩

theorem Needs.same (m : Needs D ps f d s) (hf : Up f)
    (eq : tab d s f = tab d s g) : Needs D ps g d s := by
  induction d generalizing s with
  | zero => trivial
  | succ d ih =>
    intro pos
    have a := congrArg V.left eq
    simp only [tab_mass,V.num.injEq] at a
    obtain ⟨x,l,r⟩ := m (by unfold Mixed; rw [a]; exact pos)
    refine ⟨?_,ih l (congrArg (fun t => t.right.left) eq),ih r (congrArg (fun t => t.right.right) eq)⟩
    intro hi w le hg
    obtain ⟨u,hu,e⟩ := x hi w le hf
    exact ⟨_,hu,e.trans (userEq s hi le (shifted_up hf s) (shifted_up hg s)
      (by rw [shiftZero,shiftZero,eq]) D)⟩

theorem Needs.ask (hf : Up f) (slope : Rising 0 id f)
    (m : Needs D ps f d s) (al : aligned (width d) s)
    (lo : s ≤ a) (hi : a+width h ≤ s+width d) (aw : aligned (width h) a)
    (le : e ≤ h) (dim : h ≤ H) (mix : Mixed h a f) :
    HasQuery D ps (question a dim le (shifted f a) (shifted_up hf a)) := by
  have low := heightOf (by omega : width h ≤ width d)
  induction d generalizing s with
  | zero =>
    have x := slope a (a+width h) (Nat.zero_le _) (by omega)
    have z : h = 0 := by omega
    subst h
    simp only [id,width_zero,Mixed,mass] at *
    omega
  | succ d ih =>
    have big : Mixed (d+1) s f := by
      have := hf _ _ lo
      have := hf _ _ hi
      have := slope _ _ (Nat.zero_le _) lo
      have := slope _ _ (Nat.zero_le _) hi
      have := slope a (a+width h) (Nat.zero_le _) (by omega)
      simp only [id,Mixed,mass] at *; omega
    obtain ⟨root,L,R⟩ := m big
    by_cases eq : h = d+1
    · subst h
      have : a = s := by omega
      subst a
      exact root dim e le hf
    have small : h ≤ d := by omega
    have wh := width_next d
    have sl := onSmaller al (Nat.le_succ d)
    rcases Nat.lt_or_ge a (s+width d) with left|right
    · exact ih L sl lo (aw.next (onSmaller sl.add small) left) small
    exact ih R sl.add right (by omega) small

end RangeLIS.Blocks

/-!
Generate all comparison scales for a specified absolute tab.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {H h D a i w : Nat} {b : Budget} {p : Code} {S : Strip} {f : Curve}

def printed (x : Slot H h) (hi : h ≤ H) : (i : Nat) → i ≤ h → List (Sheet H)
  | 0, le => [question x.start hi le x.letters.curve x.letters.mono]
  | i+1, le => question x.start hi le x.letters.curve x.letters.mono ::
      printed x hi i (by omega)

theorem printedCount (x : Slot H h) (hi : h ≤ H) (le : i ≤ h) :
    (printed x hi i le).length = i+1 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [printed,List.length_cons,ih]

theorem printedMem (x : Slot H h) (hi : h ≤ H) (le : i ≤ h) (m : w ≤ i) :
    question x.start hi (Nat.le_trans m le) x.letters.curve x.letters.mono ∈ printed x hi i le := by
  induction i with
  | zero =>
    have : w = 0 := by omega
    subst w
    exact List.mem_cons_self ..
  | succ i ih =>
    rw [printed]
    by_cases eq : w = i+1
    · subst w; exact List.mem_cons_self ..
    exact List.mem_cons_of_mem _ (ih (by omega) (by omega))

theorem printedAuth (x : Slot H h) (hi : h ≤ H) (le : i ≤ h)
    (src : FromStamp S.right H x.curve) :
    ∀ y ∈ printed x hi i le, Authentic S y := by
  have real : Coherent S x.start x.letters.curve := by
    obtain ⟨u,v,_,_,eq⟩ := src
    exact .inr (.inr ⟨u,v,by simp [Slot.letters,eq]⟩)
  induction i with
  | zero =>
    intro y m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨_,real,x.letters.mono,rfl⟩
  | succ i ih =>
    intro y m
    rcases List.mem_cons.mp m with rfl|t
    · exact ⟨_,real,x.letters.mono,rfl⟩
    exact ih (by omega) _ t

def printArgs (D i : Nat) (x : Slot H h) :=
  V.pair (.pair (.num (width D)) x.name) (.num (width i))

def emitSheet :=
  let x := arg.L.R
  let now := (((x.L.L.fork arg.R).fork x.R).fork arg.L.L).seq rightPanel
  writeCell trueFlag x.L.R x.L.L arg.R now

def printBody :=
  let next := (arg.L.fork (arg.R.quot (lit 2))).seq .again
  emitSheet.fork (.test (arg.R.minus (lit 1)) next (lit 0))

def printBill (D i : Nat) := (enumCost (width D) 0 + 1)*(i+1)

theorem emitRun (one : 1 ≤ b.cap) (cap : width H ≤ b.cap) (dim : h ≤ H) (le : i ≤ h)
    (D : Nat) (x : Slot H h) (p : Code) :
    Work b p emitSheet (printArgs D i x)
      (userName (width D) (question x.start dim le x.letters.curve x.letters.mono))
      (enumCost (width D) 0) := by
  have r := Work.same b p (printArgs D i x)
  have t := queryPanelRun dim x.letters.curve x.letters.mono cap one le D p
  change Work b p _ (panelR D h i (shifted x.curve x.start)) _ _ at t
  unfold panelR at t; rw [shiftZero] at t
  have u := (((r.L.R.L.L.fork r.R).fork r.L.R.R).fork r.L.L).use t
  exact Work.weaken ((Work.zero.fork Work.zero).fork
    (r.L.R.L.R.fork (r.L.R.L.L.fork (r.R.fork u)))) (by omega)

theorem printRun (two : 2 ≤ b.cap) (cap : width H ≤ b.cap) (dim : h ≤ H)
    (le : i ≤ h) (x : Slot H h) (D : Nat) (p : Code) :
    Work b p (.fn printBody) (printArgs D i x)
      (line (userName (width D)) (printed x dim i le)) (printBill D i) := by
  have one : 1 ≤ b.cap := by omega
  induction i with
  | zero =>
    have r := Work.same b printBody (printArgs D 0 x)
    have job := emitRun one cap dim le D x printBody
    exact Work.weaken (Work.enter (job.fork ((r.R.minus (Work.lit one)).iszero Work.zero)))
      (by unfold printBill; rw [Nat.mul_one]; omega)
  | succ i ih =>
    have r := Work.same b printBody (printArgs D (i+1) x)
    have job := emitRun one cap dim le D x printBody
    have previous := (r.R.quot (Work.lit two)).out (congrArg V.num (width_half i))
    have next := (r.L.fork previous).use (ih (by omega)).again
    have nz : width (i+1)-1 ≠ 0 := by rw [width_next]; have := width_pos i; omega
    exact Work.weaken (Work.enter (job.fork ((r.R.minus (Work.lit one)).nz nz next)))
      (by unfold printBill; rw [Nat.mul_succ _ (i+1)]; omega)

def allTags (dim : h ≤ H) (x : Slot H h) := printed x dim h (Nat.le_refl _)

def printTag := (arg.fork arg.R.L.L).seq (.fn printBody)

theorem printAll (two : 2 ≤ b.cap) (cap : width H ≤ b.cap) (dim : h ≤ H)
    (xs : List (Slot H h)) (D : Nat) (p : Code) :
    Work b p (gather printTag) (.pair (.num (width D)) (line Slot.name xs))
      (line (userName (width D)) (xs.flatMap (allTags dim)))
      (gatherCost xs.length (printBill D h) (h+1)) := by
  apply gatherRun (g := allTags dim)
  · exact fun _ _ => Nat.le_of_eq (printedCount ..)
  intro x _
  have r := Work.same b (Fast.gatherBody printTag) (V.pair (.num (width D)) x.name)
  exact (r.fork r.R.L.L).use (printRun two cap dim (Nat.le_refl _) x D _)

end RangeLIS.Blocks

/-!
Descend only through nonconstant words, deduplicating by absolute key at each level.
-/

namespace RangeLIS.Blocks
open Code

open Fast

variable {U : Pool} {S : Strip} {H n h d D t : Nat} {b : Budget} {p : Code}
  {xs ys : List (Slot H (d+1))} {zs : List (Sheet H)}

def varied (x : Slot H d) : Bool := decide (mass d x.start x.curve ≠ 0) &&
  decide (mass d x.start x.curve ≠ width d)

theorem varied_iff (x : Slot H d) : varied x ↔ Mixed d x.start x.curve := by
  simp [varied,Mixed]

def goBelow (x : Slot H (d+1)) : List (Slot H d) :=
  if varied x then [x.left,x.right] else []

def layerBelow (xs : List (Slot H (d+1))) := xs.flatMap goBelow

theorem variedSize (s : Sorted (absKeys H (d+1)) xs ys)
    (all : ∀ x ∈ xs, Recorded U (d+1) x.start x.curve) :
    (layerBelow ys).length ≤ U.length*2 := by
  have eq : ∀ xs : List (Slot H (d+1)), (layerBelow xs).length = (xs.filter varied).length*2 := by
    intro q
    induction q with
    | nil => simp [layerBelow]
    | cons x xs ih =>
      unfold layerBelow at *
      cases e : varied x <;> simp [goBelow,e,ih,Nat.succ_mul]
  rw [eq]
  apply Nat.mul_le_mul_right
  have strict : Strict (absKeys H (d+1)) (ys.filter varied) :=
    List.Pairwise.filter _ s.sorted
  apply strict.count U Slot.label
  · intro x y e
    apply (slotKey ..).mp
    simp only [Slot.label,lab,Label.mk.injEq] at e
    rw [Slot.name,Slot.name,spanV,spanV,e.2.2,e.2.1]
  intro x mem
  obtain ⟨hy,pos⟩ := List.mem_filter.mp mem
  exact (all x (s.subset hy)).1 ((varied_iff x).mp pos)

def Qualified (S : Strip) (U : Pool) (xs : List (Slot H h)) :=
  ∀ x ∈ xs, Recorded U h x.start x.curve ∧ FromStamp S.right H x.curve

theorem belowReady (s : Sorted (absKeys H (d+1)) xs ys) (m : Qualified S U xs) :
    Qualified S U (layerBelow ys) := by
  intro x mem
  obtain ⟨y,a,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨t,z⟩ := m y (s.subset a)
  unfold goBelow at h
  split at h
  · rcases List.mem_cons.mp h with rfl|q
    · exact ⟨t.2.1,z⟩
    obtain rfl := List.mem_singleton.mp q
    exact ⟨t.2.2,z⟩
  contradiction

def onlyMixed :=
  Code.test (arg.R.R.L.equal arg.R.L.L) (lit 0) splitAbs

theorem onlyMixedRun (hp : 2 ≤ b.cap) (cap : width H ≤ b.cap)
    (x : Slot H (d+1)) (p : Code) :
    Wire b p onlyMixed (.pair (.num 0) x.name) (line Slot.name (goBelow x)) := by
  have e := Work.same b p (.pair (.num 0) x.name)
  by_cases full : mass (d+1) x.start x.curve = width (d+1)
  · have c : ¬varied x := fun t => ((varied_iff x).mp t).2 full
    rw [goBelow,ite_eq_right c]
    exact e.R.R.L.equal e.R.L.L (congrArg V.num full) Work.zero
  have a : goBelow x = x.split := by
    unfold goBelow Slot.split
    have t : varied x = x.active := by
      apply Bool.eq_iff_iff.mpr
      rw [varied_iff,Slot.active_iff]
      simp [Mixed,full]
    rw [t]
  rw [a]
  exact e.R.R.L.different e.R.L.L (fun t => full (V.num.inj t)) (splitAbsRun hp cap x p)

def onlyNext := ((lit 0).fork arg).seq (gather onlyMixed)

theorem onlyNextRun (hp : 2 ≤ b.cap) (cap : width H ≤ b.cap)
    (xs : List (Slot H (d+1))) (p : Code) :
    Work b p onlyNext (line Slot.name xs) (line Slot.name (layerBelow xs)) (gatherCost xs.length 0 2) := by
  apply (Work.zero.fork (Work.same ..)).use
  exact gatherRun (fun x _ => by unfold goBelow; split <;> simp)
    (fun x _ => onlyMixedRun hp cap x _) _

structure Emitted (S : Strip) (D n : Nat) (xs : List (Slot H d)) (zs : List (Sheet H)) : Prop where
  size : zs.length ≤ n*(H+1)*d
  valid : ∀ z ∈ zs, Authentic S z
  all : ∀ x ∈ xs, Needs D zs x.curve d x.start

theorem Emitted.push (sz : xs.length ≤ n) (dim : d+1 ≤ H) (all : Qualified S U xs)
    (sorted : Sorted (absKeys H (d+1)) xs ys) (z : Emitted S D n (layerBelow ys) zs) :
    Emitted S D n xs (ys.flatMap (allTags dim) ++ zs) := by
  refine ⟨?_,?_,?_⟩
  · have q := flatBound (g := allTags dim) (xs := ys) (k := H+1)
      (fun _ _ => Nat.le_trans (Nat.le_of_eq (printedCount ..)) (Nat.succ_le_succ dim))
    have u := Nat.mul_le_mul_right (H+1) (Nat.le_trans sorted.size sz)
    have := z.size
    rw [List.length_append,Nat.mul_succ _ d]; omega
  · intro s a
    rcases List.mem_append.mp a with m|m
    · obtain ⟨y,hy,l⟩ := List.mem_flatMap.mp m
      exact printedAuth y dim (Nat.le_refl _) (all y (sorted.subset hy)).2 _ l
    exact z.valid _ m
  intro x m
  obtain ⟨y,hy,eq⟩ := sorted.covers x m
  have e := (slotKey x y).mpr eq
  simp only [Slot.name,spanV,V.pair.injEq,V.num.injEq] at e
  rw [e.1.2]
  have t := e.2
  rw [e.1.2] at t
  apply Needs.same _ y.up t.symm
  intro mix
  have sub : ∀ a ∈ goBelow y, Needs D (ys.flatMap (allTags dim) ++ zs) a.curve d a.start :=
    fun a ha => (z.all a (List.mem_flatMap.mpr ⟨y,hy,ha⟩)).more (List.subset_append_right ..)
  rw [goBelow,ite_eq_left ((varied_iff y).mpr mix)] at sub
  refine ⟨?_,sub _ (List.mem_cons_self ..),sub _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
  intro hi w le hf
  exact ⟨_,List.mem_append.mpr (.inl (List.mem_flatMap.mpr
    ⟨y,hy,printedMem y dim (Nat.le_refl _) le⟩)),rfl⟩

end RangeLIS.Blocks
