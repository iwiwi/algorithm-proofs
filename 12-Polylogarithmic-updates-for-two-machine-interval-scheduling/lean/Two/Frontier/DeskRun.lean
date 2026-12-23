module
public import Two.Frontier.DeskCollect

@[expose] public section

variable {δ : Nat}
namespace Two.Machine
open Keys Cell Duo Agenda

variable {I : Type} {D : Context I} {P : I → Int} {b : I → Bool}
  {d e : I → Agenda} {m H h j n a k : I → Nat} {t : I → Transition}

/-- At an already repaired position the clamp is absent. Read the
preceding answer directly from its two children and its activation set. -/
def Desk.answered (v : Desk δ D m P b H h j d e a n t)
    (c : Word δ D (fun i => k i)) (u : ∀ i, k i ≤ (t i).keep)
    (cell : Fast (δ+1) D (fun i => packedSite (P i) (b i) ((t i).sites (P i) (b i) (k i)))) :
    Fibre (δ+1) D P (fun i => ((t i).sites (P i) (b i) (k i)).base.light (P i) (b i)) := by
  have r (i : I) := (v.done i).older (u i)
  have f : Interrogate (δ+1) D P (fun i => Triple.mk
      ((t i).sites (P i) (b i) (k i)).base.duo ((t i).sites (P i) (b i) (k i)).base.raw) := by
    have h (i : I) : k i ≤ (e i).len := by rw [(v.done i).next.len]; exact Nat.le_succ_of_le (u i)
    have g (i : I) : Triple.mk ((t i).sites (P i) (b i) (k i)).base.duo
        ((t i).sites (P i) (b i) (k i)).base.raw =
        ((t i).newL.face (k i)).product ((t i).newR.face (k i)) := by
      rw [(r i).2.1.duo,(r i).2.1.raw]
    rw [funext g]
    exact (v.left.stop.view c h).ask.product (v.right.stop.view c h).ask v.per.pos
  apply lampFibre (x:=fun i => ((t i).sites (P i) (b i) (k i)).base)
    (v.per.raiseTo _ (Nat.le_succ _)) f cell.right.right.right.left
    (v.test.raiseTo _ (Nat.le_succ _)) (fun i => (r i).1.base)
  simp only [fun i => (r i).2.2.1,clamp]
  exact Fibre.identity v.per.pos

def Desk.preceding (v : Desk δ D m P b H h j d e a n t)
    (c : Word δ D (fun i => k i)) (s : ∀ i, 1≤k i) (u : ∀ i, k i ≤ (t i).keep)
    (cell : Fast (δ+1) D (fun i => packedSite (P i) (b i) ((t i).sites (P i) (b i) (k i-1))))
    (msg : Fast (δ+1) D (fun i => ((t i).notes (P i) (b i) (k i-1)).changed.index)) :
    Preceding (δ+1) D (fun i => (t i).pairedFee (P i) (b i) (k i)) P b
      (fun i => (t i).before (k i)) (fun i => (t i).after (P i) (b i) (k i)) := by
  have l (i : I) := Nat.le_trans (Nat.sub_le (k i) 1) (u i)
  have h (i : I) := (v.done i).sound (l i)
  have per := v.per.raiseTo (δ+1) (Nat.le_succ _)
  refine ⟨(v.answered (c.natSub (m:=fun _ => 1) (Word.int D 1)) l cell).forward,
    fun i => ((t i).notes (P i) (b i) (k i-1)).changed,?_,fun i => (h i).last,
    fun i => ((v.done i).old.state.peer (k i) (s i) (Nat.le_trans (u i) (v.done i).next.stop)).kept⟩
  apply per.list msg (fun i => (h i).last.safe) (Budget.le ?_)
    (v.step c s u (Nat.le_refl _) (fun _ => Nat.le_add_right ..)).pos
  intro i
  apply Nat.le_trans _ (Nat.le_add_left ..)
  by_cases y : k i-1=0
  · rw [y]; exact Nat.zero_le _
  rw [Transition.notes,ite_eq_right y]
  apply Nat.le_trans _ (Transition.basicFee (Nat.pos_of_ne_zero y))
  have q := ((v.done i).step (Nat.pos_of_ne_zero y) (l i)).volume (per.pos i)
  unfold Transition.fee
  omega

def topOfRack {f : I → Nat → Cell} (z : Fast δ D (fun i => rack (f i) (k i))) :
    Fast δ D (fun i => f i (k i)) :=
  (z.eq (b:=fun i => pair (f i (k i))
    (if k i=0 then nil else rack (f i) (k i-1))) (by intro i; cases k i <;> simp [rack])).left

def Desk.entry (v : Desk δ D m P b H h j d e a n t)
    (rows : Fast δ D (fun i => stockData (P i) (b i) (t i))) (c : Word δ D (fun i => k i))
    (s : ∀ i, 1 ≤ k i) (u : ∀ i, k i ≤ (t i).keep)
    (prior : Preceding (δ+1) D (fun i => (t i).pairedFee (P i) (b i) (k i)) P b
      (fun i => (t i).before (k i)) (fun i => (t i).after (P i) (b i) (k i))) :
    Work (δ+1) D (fun i => (t i).pairedFee (P i) (b i) (k i)) (fun i => siteRepair (P i) (b i) ((t i).before (k i))
      ((t i).after (P i) (b i) (k i)) ((t i).toll (k i))) :=
  by
    let z := fun i => (t i).pairedFee (P i) (b i) (k i)
    have pay (i : I) : (t i).invoice (P i) (b i) (k i) ≤ z i := Nat.le_add_right ..
    have y := v.step c s u (Nat.le_refl _) pay
    have prev := v.before y.pos (fun i => Nat.le_add_left ..) rows (c.natSub (m:=fun _ => 1) (Word.int D 1))
      (fun i => Nat.le_trans (Nat.sub_le ..) (u i))
    apply prev.save (δ+1)
    intro E e first
    apply ((v.open rows c s u pay).added.atCtx e).save (δ+1)
    intro F r second
    have y := y.atCtx (e.comp r)
    apply y.data.save
    intro G i data
    apply (y.raw.atCtx i).save
    intro H u raw
    have v := i.comp u
    exact ActiveBench.solve ⟨y.atCtx v,second.atCtx v,data.atCtx u,raw⟩
      (prior.atCtx ((e.comp r).comp v)) (first.atCtx (r.comp v))

def Desk.final (v : Desk δ D m P b H h j d e a n t)
    (w : ∀ i, 0<(t i).volume (d i) (a i))
    (last : Fast δ D (fun i => atSite (P i) (b i)
      ((t i).update (P i) (b i) (d i) (a i)) (t i).keep))
    (g : ∀ i, (t i).finalMarks (P i) (b i)) :
    Work (δ+1) D m (fun i => atSite (P i) (b i) ((t i).update (P i) (b i) (d i) (a i)) ((t i).keep+1)) := by
  have p := v.per.next
  have l := last.right.raiseTo (δ+1) (by omega)
  have k (i : I) := ((v.done i).older (Nat.le_refl _)).1.shadow
  have a := p.list (s:=fun i => ((t i).sites (P i) (b i) (t i).keep).shadow)
    l.right.right.right.right.right.right k
    (Budget.le fun i => Nat.le_trans ((v.done i).prepayment (w i) (g i)) (v.pay i)) v.left.pos
  apply v.born.start (z:=fun i => (t i).sites (P i) (b i) (t i).keep)
    (x:=fun i => (t i).sites (P i) (b i) ((t i).keep+1)) _ _
      (v.answered v.left.time (fun _ => Nat.le_refl _) (last.raiseTo _ (Nat.le_succ _))).forward a
  · exact fun i => Transition.build ..
  exact fun i => ((v.done i).all (g i) (Nat.succ_pos _) (Nat.le_refl _)).1.own

def spendRow (P : Int) (b : Bool) (d e : Agenda) (a : Nat) (t : Transition) :=
  let y := t.send P b d a
  pair (row P b e y) (mail (t.prior.ribbon P b) (y.ribbon P b) (t.flash P b d a) t.keep)

/-- Compute the repaired slot and its outgoing notice together. The
next slot is initialized after the loop and has no outgoing notice. -/
def Desk.output (v : Desk δ D m P b H h j d e a n t)
    (w : ∀ i, 0<(t i).volume (d i) (a i))
    (rows : Fast δ D (fun i => stockData (P i) (b i) (t i))) (g : ∀ i, (t i).finalMarks (P i) (b i)) :
    Work (δ+1) D m (fun i => spendRow (P i) (b i) (d i) (e i) (a i) (t i)) := by
  let f := fun i => atSite (P i) (b i) ((t i).update (P i) (b i) (d i) (a i))
  let h := fun i => mailItem ((t i).prior.ribbon (P i) (b i))
    (((t i).send (P i) (b i) (d i) (a i)).ribbon (P i) (b i))
    ((t i).flash (P i) (b i) (d i) (a i))
  let st := fun i k => pair (rack (f i) k) (rack (h i) k)
  have u : Work (δ+1) D m (fun i => st i (t i).keep) := by
    apply scanBy v.left.time v.count (γ:=δ+1) (by omega)
      (fun i j => (t i).pairedFee (P i) (b i) (j+1))
      (fun i j => portion j ((t i).pairedFee (P i) (b i)) (t i).keep)
      (v.sum w) (fun _ _ h => Nat.le_of_eq (portion_cons _ h).symm) st
    · have a₀ : Fast (δ+1) D (fun i => f i 0) :=
        (unitSite D P b).eq (by intro i; simp only [f,atSite,Transition.update,Transition.start])
      have b₀ : Fast (δ+1) D (fun i => h i 0) :=
        (stillPacket D (fun i => Site.unit.face (P i) (b i))).eq
          (by intro i
              simp only [h,mailItem,Deck.ribbon,Transition.send,Transition.flash,
                ite_eq_right (Nat.ne_of_gt (w i)),Transition.update,Transition.notes,
                ite_true,Transition.start,(v.done i).old.state.unit]; rfl)
      exact ((a₀.both (Fast.nil _)).both (b₀.both (Fast.nil _))).weaken v.left.pos
    intro J E e r j l c z
    have prior := (v.atCtx r).preceding (k:=fun i => j i+1)
      c.succ (fun _ => Nat.succ_pos _) l
      ((topOfRack (f:=fun i => f (e i)) (k:=j) z.left).raiseTo _ (by omega))
      (by
        have recd := topOfRack (f:=fun i => h (e i)) (k:=j) z.right
        apply recd.right.left.eq
        intro i
        simp only [Transition.flash,ite_eq_right (Nat.ne_of_gt (w (e i))),Nat.add_sub_cancel])
    have x := (v.atCtx r).entry (rows.atCtx r) (k:=fun i => j i+1)
      c.succ (fun _ => Nat.succ_pos _) l prior
    have y : Work (δ+1) E (fun i => (t (e i)).pairedFee (P (e i)) (b (e i)) (j i+1))
        (fun i => pair (f (e i) (j i+1)) (h (e i) (j i+1))) := by
      apply x.eq
      intro i
      simp only [siteRepair,f,atSite,h,mailItem,Deck.ribbon,Transition.send,Transition.flash,
        ite_eq_right (Nat.ne_of_gt (w (e i))),Transition.update,Transition.notes,
        ite_eq_right (Nat.ne_of_gt (Nat.succ_pos _))]
      rfl
    apply y.save (δ+1)
    intro F k p
    have z := z.atCtx k
    exact ((p.left.both z.left).both (p.right.both z.right)).weaken y.pos
  apply u.save δ
  intro E r x
  have last := (x.left.eq (b:=fun i => pair (f i (t i).keep)
    (if (t i).keep=0 then nil else rack (f i) ((t i).keep-1)))
    (by intro i; cases (t i).keep <;> simp [rack])).left
  apply (((v.atCtx r).final w last g).both
    ((x.left.raiseTo _ (by omega)).weaken u.pos) |>.both
    ((x.right.raiseTo _ (by omega)).weaken u.pos)).eq
  intro i
  change pair (pair _ _) _ = pair (row _ _ _ _) _
  congr 1
  rw [row,Transition.trim (v.done i).next,ite_eq_right (Nat.ne_of_gt (w i)),
    (v.done i).next.len,Transition.send,ite_eq_right (Nat.ne_of_gt (w i)),rack]
  rfl

def Desk.run (v : Desk δ D m P b H h j d e a n t)
    (hot : Test (δ+1) D (fun i => (t i).volume (d i) (a i)=0))
    (g : ∀ i, 0<(t i).volume (d i) (a i) → (t i).finalMarks (P i) (b i)) :
    Work (δ+1) D m (fun i => spendRow (P i) (b i) (d i) (e i) (a i) (t i)) := by
  apply (hot.raiseTo (δ+1) (by omega)).choose
  · intro J E ee r u
    have k := v.atCtx r
    have z := k.prev.skip (H:=fun i => H (ee i)) (a:=fun i => a (ee i))
      (t:=fun i => t (ee i)) (y:=fun i => e (ee i)) (fun i => (k.done i).next) u
    apply Work.weaken _ k.left.pos
    apply (z.raiseTo (δ+1) (by omega)).both
    apply Work.raiseTo (d:=δ+1) _ _ (by omega)
    apply quietMail k.left.time k.count
    intro i j h
    simp only [Deck.ribbon,Transition.flash,Transition.send,ite_eq_left (u i),Transition.skip,
      ite_eq_left h,true_and]
  intro J E e r u
  have q (i : J) := Nat.pos_of_ne_zero (u i)
  apply ((v.atCtx r).suffixes q).save δ
  intro F l z
  exact (v.atCtx (r.comp l)).output q z (fun i => g _ (q i))

end Two.Machine
