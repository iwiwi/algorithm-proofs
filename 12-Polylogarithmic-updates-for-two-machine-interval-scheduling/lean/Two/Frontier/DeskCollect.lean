module
public import Two.Frontier.Propagation

@[expose] public section

variable {δ : Nat}
namespace Two.Machine
open Keys Cell Duo Change Agenda

variable {I : Type} {D : Context I} {P : I → Int} {b : I → Bool}
  {d e : I → Agenda} {m H h j n a k : I → Nat} {t : I → Transition}

def Desk.born (v : Desk δ D m P b H h j d e a n t) :
    Newborn (δ+1) D m P b (fun i => (t i).newL.face ((t i).keep+1))
      (fun i => (t i).newR.face ((t i).keep+1))
      (fun i => (t i).newR.face (t i).keep) (fun i => (t i).point) := by
  have q (i : I) := (v.done i).next.len
  have y (i : I) := Nat.le_of_eq (q i).symm
  refine ⟨v.per.raiseTo _ (by omega),v.left.pos,v.test.raiseTo _ (by omega),
    v.mark.raiseTo _ (by omega),v.left.stop.view v.left.time.succ y,
    v.right.stop.view v.right.time.succ y,
    v.right.stop.view v.right.time (fun i => Nat.le_trans (Nat.le_succ _) (y i)),
    ?_,?_,Budget.le (fun i => Nat.le_trans (v.done i).incoming.1 (v.pay i)),
    Budget.le (fun i => Nat.le_trans (v.done i).incoming.2 (v.pay i))⟩
  · intro i; rw [←q]; exact (v.done i).left.tiny
  · intro i; rw [←q]; exact (v.done i).right.tiny

theorem watchedChange (x y : Book) :
    ((((y.base.diff x.base).union (y.mid.diff x.mid)).diff x.base).diff x.mid) =
      y.watched.diff x.watched := by
  ext z
  simp only [Book.watched,mem_diff,mem_union]
  grind

def Desk.obstruction (v : Desk δ D m P b H h j d e a n t) {price : I → Nat}
    (c : Word δ D (fun i => k i)) (s : ∀ i, 1 ≤ k i) (u : ∀ i, k i ≤ (t i).keep)
    (paid : ∀ i, (t i).invoice (P i) (b i) (k i) ≤ price i) :
    Batch (δ+1) D price (fun i => (((t i).mid (P i) (k i)).diff ((t i).prior.mids (k i)))) := by
  have q := v.step c s u (Nat.le_refl _) paid
  have z := unpack q.full.left.left.left
  refine (((q.data.base.union q.data.mid).diff z.1).diff z.2.1).eq ?_
  intro i
  rw [←Transition.whereAt (P i) (b i) (s i) (Nat.le_succ_of_le (u i))]
  exact watchedChange ((t i).before (k i)).level ((t i).after (P i) (b i) (k i)).level

def suffix (P : Int) (b : Bool) (t : Transition) (j : Nat) :=
  (t.passOn P b (t.keep-j)).index

def stockData (P : Int) (b : Bool) (t : Transition) :=
  rack (suffix P b t) (t.keep-1)

def Desk.seed (v : Desk δ D m P b H h j d e a n t)
    (w : ∀ i, 0<(t i).volume (d i) (a i)) :
    Work (δ+1) D m (fun i => suffix (P i) (b i) (t i) 0) := by
  have s (i : I) := (v.done i).next.start
  have q := v.step v.left.time s (fun _ => Nat.le_refl _) (Nat.le_refl _)
    (fun i => Nat.le_refl _)
  have cost : Budget D m (fun i => (t i).invoice (P i) (b i) (t i).keep) := by
    apply (v.sum w).smaller
    intro i
    exact Nat.le_trans (Nat.le_add_right ..) (portion_mem ((t i).pairedFee (P i) (b i)) (s i) (Nat.le_refl _))
  have z : Batch (δ+1) D m (fun i => (t i).mid (P i) ((t i).keep+1)) :=
    (v.born.book.base.union v.born.book.mid).eq (by intro i; rw [Transition.mid,ite_eq_right (by omega),
      Nat.add_sub_cancel,Book.watched])
  have a := (q.pair.events.mid.adjust cost).union (z.union (v.born.fresh.raiseTo _ (by omega)))
  apply (a.diff q.full.right.right.right.left).store.eq
  intro i
  simp only [suffix,Nat.sub_zero,Transition.passOn,Transition.inc]
  rw [show (t i).keep=((t i).signals (P i) (b i)).count from rfl,Relay.gatherLast]
  rfl

def Desk.merge (v : Desk δ D m P b H h j d e a n t)
    (c : Word δ D (fun i => k i)) (s : ∀ i, 1 < k i) (u : ∀ i, k i ≤ (t i).keep)
    (x : SetRead (δ+1) D (fun i => (t i).passOn (P i) (b i) (k i))) :
    Work (δ+1) D (fun i => (t i).pairedFee (P i) (b i) (k i))
      (fun i => ((t i).passOn (P i) (b i) (k i-1)).index) := by
  let r := fun i => (t i).pairedFee (P i) (b i) (k i)
  have l (i : I) := Nat.le_of_lt (s i)
  have g (i : I) : (t i).invoice (P i) (b i) (k i) ≤ r i := Nat.le_add_right ..
  have f := v.step (c.natSub (m:=fun _ => 1) (Word.int _ 1)) (fun i => by have := s i; omega)
    (fun i => Nat.le_trans (Nat.sub_le ..) (u i)) (Nat.le_refl _)
    (fun i => show (t i).invoice (P i) (b i) (k i-1) ≤ r i from Nat.le_add_left ..)
  have y := v.per.next.list x (fun i => ((v.done i).capped (l i) (u i)).1)
    (Budget.le fun i => Nat.le_trans ((v.done i).capped (l i) (u i)).2 (g i)) f.pos
  have inc := f.pair.events.mid.union (v.obstruction c l u g)
  apply ((y.union inc).diff f.full.right.right.right.left).store.eq
  intro i
  exact congrArg Keys.index ((v.done i).transferBack (s i) (u i))

def Desk.suffixes (v : Desk δ D m P b H h j d e a n t)
    (w : ∀ i, 0<(t i).volume (d i) (a i)) :
    Work (δ+1) D m (fun i => stockData (P i) (b i) (t i)) := by
  let f := fun i => (t i).pairedFee (P i) (b i)
  let r := fun i j => (t i).keep-j
  let y := fun i => suffix (P i) (b i) (t i)
  apply scanBy (v.left.time.natSub (m:=fun _ => 1) (Word.int D 1))
    (v.count.mono (fun _ => Nat.sub_le ..)) (by omega)
    (fun i j => f i (r i j)) (fun i j => portion 0 (f i) (r i j))
    (v.sum w) _ (fun i => rack (y i))
  · exact (v.seed w).both ((Fast.nil D).weaken v.left.pos)
  · intro J E e a j l c old
    have prior : Fast (δ+1) E (fun i => pair (y (e i) (j i))
        (if j i=0 then nil else rack (y (e i)) (j i-1))) :=
      old.eq (by intro i; cases j i <;> simp [rack])
    have q := (v.atCtx a).merge ((v.left.time.atCtx a).natSub c)
      (fun i => by have := l i; omega) (fun _ => Nat.sub_le ..) prior.left
    exact (q.both (old.weaken q.pos)).eq (by
      intro i; simp only [rack,y,suffix,Nat.sub_sub])
  · intro i j h
    have g : r i j = r i (j+1)+1 := by unfold r; omega
    rw [g,portion_succ _ (Nat.zero_le _),Nat.add_comm]
    exact Nat.le_refl _

def Desk.open (v : Desk δ D m P b H h j d e a n t) {price : I → Nat}
    (rows : Fast δ D (fun i => stockData (P i) (b i) (t i))) (c : Word δ D (fun i => k i))
    (s : ∀ i, 1 ≤ k i) (u : ∀ i, k i ≤ (t i).keep)
    (paid : ∀ i, (t i).invoice (P i) (b i) (k i) ≤ price i) :
    ActiveBench (δ+1) D price P b (fun i => (t i).before (k i))
      (fun i => (t i).after (P i) (b i) (k i)) (fun i => (t i).toll (k i)) := by
  have q := v.step c s u (Nat.le_refl _) paid
  have g := loadRack (n:=fun i => (t i).keep-1)
    (f:=fun i => suffix (P i) (b i) (t i))
    rows (v.left.time.natSub (m:=fun _ => 1) (Word.int D 1))
    (v.count.mono (fun _ => Nat.sub_le ..)) (v.left.time.natSub c)
    (fun i => Nat.sub_le_sub_left (s i) (t i).keep)
  have x : SetRead (δ+1) D (fun i => (t i).passOn (P i) (b i) (k i)) := by
    simp only [suffix,Nat.sub_sub_self (u _)] at g
    exact g
  have y := v.per.next.list x (fun i => ((v.done i).capped (s i) (u i)).1)
    (Budget.le fun i => Nat.le_trans ((v.done i).capped (s i) (u i)).2 (paid i)) q.pos
  exact q.activate (y.raiseTo _ (by omega)) (fun i => Transition.resulting _ _ (s i) (u i))

def Test.eitherBatch {x : I → Keys} {u : I → Prop} (p : Period δ D P)
    (v : ∀ i, Inside (P i) (x i)) (z : ∀ i, 1 ≤ m i) (q : Test δ D u)
    (yes : ∀ {J : Type} {E : Context J} {e : J → I}, Access E D e →
      (∀ j, u (e j)) → Batch δ E (fun j => m (e j)) (fun j => x (e j)))
    (no : ∀ {J : Type} {E : Context J} {e : J → I}, Access E D e →
      (∀ j, ¬u (e j)) → Batch δ E (fun j => m (e j)) (fun j => x (e j))) :
    Batch δ D m x := by
  refine q.batch p v ?_ z yes no
  obtain ⟨g,r⟩ := (yes (Access.pull D (@Subtype.val I u)) (fun i => i.property)).size
  obtain ⟨l,w⟩ := (no (Access.pull D (@Subtype.val I (fun i => ¬u i))) (fun i => i.property)).size
  refine ⟨g+l,fun i => ?_⟩
  by_cases e : u i
  · exact Nat.le_trans (r ⟨i,e⟩) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right g l)))
  exact Nat.le_trans (w ⟨i,e⟩) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_left l g)))

def Desk.before (v : Desk δ D m P b H h j d e a n t)
    {price : I → Nat} (pos : ∀ i, 1≤price i)
    (paid : ∀ i, (t i).invoice (P i) (b i) (k i) ≤ price i)
    (rows : Fast δ D (fun i => stockData (P i) (b i) (t i))) (c : Word δ D (fun i => k i)) (u : ∀ i, k i ≤ (t i).keep) :
    Batch (δ+1) D price (fun i => ((t i).sites (P i) (b i) (k i)).shadow.diff
      ((t i).prior.site (k i)).shadow) := by
  have f (i : I) := ((v.done i).older (b:=b i) (u i)).1
  have g (i : I) (l : k i=0) :
      ((t i).sites (P i) (b i) (k i)).shadow.diff ((t i).prior.site (k i)).shadow = empty := by
    rw [l,Transition.start,(v.done i).old.state.unit,voidDiff]
  apply ((c.eqNat (m:=fun _ => 0) (Word.int _ 0)).raiseTo (δ+1) (by omega)).eitherBatch
    (v.per.raiseTo _ (by omega))
    (fun i => (f i).shadow.diff _) pos
  · intro J E e r h
    exact ((Batch.empty E).adjust (Budget.le (fun i => pos (e i)))).eq
      (fun i => (g _ (h i)).symm)
  · intro J E e r h
    exact ((v.atCtx r).open (rows.atCtx r) (c.atCtx r)
      (fun i => Nat.pos_of_ne_zero (h i)) (fun _ => u _) (fun _ => paid _)).shadow

end Two.Machine
