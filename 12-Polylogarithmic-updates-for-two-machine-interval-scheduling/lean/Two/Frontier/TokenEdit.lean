module
public import Two.Frontier.TokenState

@[expose] public section
namespace Two.Token
open Agenda Keys Duo

/-- Erase a slot from surviving snapshots before introducing a new job. -/
def edit (P : Int) (d : Agenda) (k a n : Nat) (t : Token) (s : List Job) : Token :=
  ⟨fun i => if i ≤ k then if n=0 then t.job i else [] else s,
    fun i => if i ≤ k then t.key i else if d.arrive t.width k a=0 then empty else peg P s,
    d.renew t.width k a⟩
def events (P : Int) (n : Nat) (t : Token) (i : Nat) :=
  if n=0 then Notice.quiet else flag P (t.job i)

variable {P : Int} {s r : List Job} {t : Token} {d e : Agenda} {H n k a i : Nat}

theorem Live.latestAt (v : t.Live P H d s) (h : d.Valid H)
    (q : d.arrive t.width k a = 0) (l : k ≤ d.len) : t.job k=s := by
  have y : d.after t.width k = 0 := by unfold arrive at q; omega
  suffices ∀ i, k ≤ i → i ≤ d.len → t.job k=t.job i from
    (this _ l (Nat.le_refl _)).trans v.latest
  intro i m r
  induction i with
  | zero => rw [show k=0 by omega]
  | succ i ih =>
    by_cases b : i+1=k
    · rw [b]
    have u := h.zeroTail y (by omega) r
    have z := v.copy _ (by omega) r (Nat.eq_zero_of_le_zero (Nat.le_trans (d.width_le _ _) (Nat.le_of_eq u)))
    rw [ih (by omega) (by omega)]
    rcases v.start _ (by omega) r with w|⟨w,g⟩
    · exact w
    rw [z] at g
    rw [show t.job i=[] from w]
    cases f : t.job (i+1) with
    | nil => rfl
    | cons j l => simp [f,peg,Keys.empty,Keys.one] at g

theorem Live.update (hp : 0<P) (v : t.Live P H d s) (g : Next H d e k)
    (m : n ≤ a) (x : n=0 → r=s) (wide : a=0 ∨ H ≤ a) :
    (t.edit P d k a n r).Live P H e r := by
  have w := g.len
  have c := g.stop
  have l : k+1 > k := Nat.lt_succ_self _
  have b (i : Nat) (u : i ≤ k) : (t.edit P d k a n r).job i =
      (if n=0 then t.job i else []) := ite_eq_left u
  have z (i : Nat) (u : i ≤ k) : (t.edit P d k a n r).key i = t.key i := ite_eq_left u
  have f : (t.edit P d k a n r).job (k+1) = r := ite_eq_right (by omega)
  have y : (t.edit P d k a n r).key (k+1) =
      if d.arrive t.width k a=0 then Keys.empty else peg P r := ite_eq_right (by omega)
  refine ⟨by rw [b 0 (Nat.zero_le _),v.zero,ite_self],(z _ (Nat.zero_le _)).trans v.empty,
    by rw [w,f],?_,?_,?_,?_,?_,?_⟩
  · intro i p
    by_cases u : i≤k
    · rw [b i u]; split
      next h => rw [x h]; exact v.sub _ (by omega)
      exact .inl rfl
    exact .inr (by rw [show i=k+1 by omega,f])
  · intro i h p
    by_cases u : i≤k
    · rw [b _ u,b _ (by omega),z _ u]; split
      · exact v.start i h (by omega)
      exact .inl rfl
    rw [show i=k+1 by omega,f,y,Nat.add_sub_cancel,b _ (Nat.le_refl k)]
    by_cases o : d.arrive t.width k a = 0
    · have r₀ : n=0 := by unfold arrive at o; omega
      exact .inl (by rw [ite_eq_left r₀,v.latestAt g.old o c,x r₀])
    rw [ite_eq_right o]
    split
    next l => rw [x l]; exact (v.sub k c).symm.imp (fun h => h) (fun h => ⟨h,rfl⟩)
    exact .inr ⟨rfl,rfl⟩
  · intro i p
    by_cases u : i≤k
    · rw [z _ u]; exact v.ok _ (by omega)
    rw [show i=k+1 by omega,y]; split
    · exact fun _ m => (not_mem _ m).elim
    exact peg_ok hp _
  · intro i h p
    by_cases u : i≤k
    · rw [z _ u]
      exact Nat.le_trans (v.amount i h (by omega)) (Nat.le_of_eq (renew_at _ _ _ u).symm)
    rw [show i=k+1 by omega,y]
    change _ ≤ d.renew t.width k a (k+1)
    rw [renew_end]
    split
    · exact Nat.zero_le _
    next u => exact Nat.le_trans (size ..) (Nat.pos_of_ne_zero u)
  · intro i h p j
    change d.renew t.width k a i=0 at j
    by_cases u : i≤k
    · rw [renew_at _ _ _ u] at j
      rw [z _ u]; exact v.copy _ h (by omega) j
    rw [show i=k+1 by omega] at j ⊢
    rw [renew_end] at j
    rw [y,ite_eq_left j]

  · intro i h p
    change _ ≤ d.renew t.width k a i ∧ (d.renew t.width k a i=0 ∨ H ≤ d.renew t.width k a i)
    by_cases u : i≤k
    · rw [z _ u,renew_at _ _ _ u]; exact v.wide i h (by omega)
    rw [show i=k+1 by omega,y,renew_end]
    by_cases o : d.arrive t.width k a=0
    · rw [ite_eq_left o,o]
      exact ⟨by change H*0≤0; simp,.inl rfl⟩
    have g₀ : H ≤ d.arrive t.width k a := by
      apply Nat.le_of_not_gt
      intro bad
      have small : d.after t.width k = 0 := by
        have e₀ : ∀ j, k<j → j≤d.len → t.width j=0 := by
          intro j h r
          have := (v.wide j (Nat.lt_of_le_of_lt g.start h) r).2
          have := portion_mem t.width h r
          unfold arrive after at bad
          omega
        exact (portion_eq (g:=fun _ => 0) e₀).trans (portion_zero ..)
      unfold arrive at o bad
      omega
    rw [ite_eq_right o]
    exact ⟨Nat.le_trans (Nat.mul_le_mul_left H (size ..)) (by rwa [Nat.mul_one]),.inr g₀⟩

theorem Live.alter (hp : 0<P) (v : t.Live P H d s) (g : Next H d e k)
    (f : Two.Valid s) (l : s.length ≤ 1) (u : n ≤ a) (r : List Job) :
    (t.tape P d).Alter P H 1 d k a n ((t.edit P d k a n r).tape P e) (t.events P n) := by
  have t₀ := g.stop
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · intro i h
    have z := v.each f l (i:=i) (by omega)
    simp only [tape,edit,events,ite_eq_left h]
    split
    · exact Notice.still (nice hp z.1 z.2 (v.ok _ (by omega))).1
    exact gone hp z.1 z.2 (v.ok _ (by omega))
  · intro i _
    rw [events]; split
    · exact Notice.calm ..
    next z => exact ⟨Nat.le_trans (size ..) (Nat.pos_of_ne_zero z),Nat.zero_le _,Nat.zero_le _⟩
  · intro i _ h
    have y : (t.events P n i).changed.size ≤ a := by
      rw [events]; split
      · exact Nat.zero_le _
      next z =>
        exact Nat.le_trans (size ..) (Nat.le_trans (Nat.pos_of_ne_zero z) u)
    change d.after t.width i + _ ≤ e.after (d.renew t.width k a) i
    rw [g.added _ _ h]
    exact Nat.add_le_add_left y _
  · intro q i h
    change d.arrive t.width k a=0 at q
    have m : n=0 := by unfold arrive at q; omega
    simp only [tape,edit,events,ite_eq_left h,ite_eq_left m,g.added _ _ h,show a=0 by unfold arrive at q; omega]
    simp

  · intro i _ h
    simp only [tape,edit,ite_eq_left h]
    apply Nat.add_le_add_left
    refine Nat.le_trans (Keys.card_diff ..) ?_
    rw [events]; split
    · exact Nat.zero_le _
    next m => exact Nat.le_trans (size ..) (Nat.pos_of_ne_zero m)

end Two.Token
