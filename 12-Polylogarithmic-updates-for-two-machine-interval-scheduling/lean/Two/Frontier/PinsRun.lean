module
public import Two.Frontier.Pin

@[expose] public section

variable {δ : Nat}
namespace Two.Machine
open Keys Cell Agenda Change Duo

variable {I : Type} {D : Context I} {P : I → Int} {s r : I → List Job} {d e : I → Agenda}
  {H k n a m u : I → Nat} {t : I → Token}

theorem Pin.payment {P : Int} {d e : Agenda} {t : Token} {a n k u : Nat}
    (r : List Job) (h : u ≤ k) :
    reportFee ⟨(t.tape P d).face u,((t.edit P d k a n r).tape P e).face u⟩
      (t.events P n u) ≤ 2 := by
  simp only [reportFee,Token.tape,Token.edit,Token.record,Token.events,
    ite_eq_left h,Face.book,BookGrowth,voidDelta,voidDiff]
  split
  · exact Nat.zero_le _
  have g := Token.size P (t.job u)
  simp only [Token.flag,Token.stamp,Book.blank,Book.weight]
  change _+0+0+_+(0+0+0)+0+(0+0+0) ≤ 2
  omega

def Pin.notice (v : Pin δ D P H d s t) (r : I → List Job) (e : I → Agenda) (a : I → Nat)
    (z : Test δ D (fun i => n i=0)) (w : Word δ D (fun i => u i))
    (l : ∀ i, u i ≤ (d i).len) (y : ∀ i, u i ≤ k i) :
    Fast (δ+1) D (fun i => mailItem ((t i).tape (P i) (d i))
      (((t i).edit (P i) (d i) (k i) (a i) (n i) (r i)).tape (P i) (e i))
      ((t i).events (P i) (n i)) (u i)) := by
  simp only [mailItem,message,faceDelta,map,Token.tape,Token.edit,Token.record,Token.events,
    ite_eq_left (y _),Face.book,voidDelta,voidDiff]
  have h := nilIndex (δ:=δ+1) D
  have g := (nilBook D).both (h.both (nilBook D))
  apply (z.raiseTo _ (Nat.le_succ _)).choose
  · intro J E f c l₀
    simp only [ite_eq_left (l₀ _)]
    exact ((nilBook D).both (h.both g)).atCtx c
  · intro J E f c l₀
    simp only [ite_eq_right (l₀ _)]
    have j := (v.spot w l).peg v.per.next
    exact ((j.both (h.both h)).both (j.both g)).atCtx c

def Pin.mail (v : Pin δ D P H d s t) (r : I → List Job) (e : I → Agenda) (a : I → Nat)
    (z : Test δ D (fun i => n i=0)) (w : Word δ D (fun i => k i)) (l : ∀ i, k i ≤ (d i).len) :
    Fast (δ+2) D (fun i => Machine.mail ((t i).tape (P i) (d i))
      (((t i).edit (P i) (d i) (k i) (a i) (n i) (r i)).tape (P i) (e i))
      ((t i).events (P i) (n i)) (k i)) := by
  apply fillRack w (v.len.mono l) (Nat.le_succ _)
  · exact v.notice r e a z (u:=fun _ => 0) (Word.int _ 0)
      (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _)
  intro J E f c j y _ b
  exact (v.atCtx c).notice (fun i => r (f i)) (fun i => e (f i)) (fun i => a (f i))
    (z.atCtx c) y (fun i => Nat.le_trans (b i) (l _)) b

def Pin.change (v : Pin δ D P H d s t) (q : Spot δ D P r)
    (z : Test δ D (fun i => n i=0)) (w : Word δ D (fun i => k i))
    (clock : ∀ i, Next (H i) (d i) (e i) (k i))
    (b : ∀ i, 0<(d i).arrive (t i).width (k i) (a i)) :
    Fast (δ+2) D (fun i => pins (e i) ((t i).edit (P i) (d i) (k i) (a i) (n i) (r i))) := by
  let f := fun i => pin ((t i).edit (P i) (d i) (k i) (a i) (n i) (r i))
  have get : Fetch δ (δ+1) D k f := by
    intro J E e' c j y l
    have x := (v.atCtx c).get y (fun i => Nat.le_trans (l i) (clock _).stop)
    apply ((((z.atCtx c).raiseTo _ (Nat.le_succ _)).ite x.left (Fast.nil E)).both x.right).eq
    intro i
    simp only [f,pin,Token.edit,ite_eq_left (l i)]
    split <;> rfl
  have u : Fast (δ+2) D (fun i => rack (f i) (k i)) :=
    fillRack w (v.len.mono (fun i => (clock i).stop)) (Nat.le_succ _)
      (get (Access.refl D) (j:=fun _ => 0) (Word.int D 0) (fun _ => Nat.zero_le _))
      (fun c _ y _ l => get c y l)
  apply (((q.read.both (q.peg v.per)).raiseTo _ (by omega)).both u).eq
  intro i
  rw [pins,show ((t i).edit (P i) (d i) (k i) (a i) (n i) (r i)).width =
      (d i).renew (t i).width (k i) (a i) from rfl,
    (clock i).count,ite_eq_right (Nat.ne_of_gt (b i)),(clock i).len,rack]
  simp only [f,pin,Token.edit,ite_eq_right (Nat.not_succ_le_self _),
    ite_eq_right (Nat.ne_of_gt (b i))]

end Two.Machine
