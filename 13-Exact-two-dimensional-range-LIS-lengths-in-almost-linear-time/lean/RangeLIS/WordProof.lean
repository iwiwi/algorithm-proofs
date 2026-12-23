module

public import RangeLIS.WordMachine

@[expose] public section

/-!
Prefix safety, the execution relation for whole expressions, and its time rules.
-/

/-! Basic safety properties of code references and stored data. -/

namespace RangeLIS.CPU

variable {w i x y : Nat} {p f g q r : Expr} {s t : State} {h : Pool}
  {l : List Nat} {B C : List Expr} {k : List Frame} {a : Frame}

def Closed (B : List Expr) := ∀ p ∈ B, text p ⊆ B

theorem text_self (p : Expr) : p ∈ text p := by cases p <;> simp [text]

theorem Closed.union (h : Closed B) (j : Closed C) : Closed (B++C) := by
  intro p hp
  rcases List.mem_append.mp hp with a|a
  · exact (h p a).trans (List.subset_append_left ..)
  · exact (j p a).trans (List.subset_append_right ..)

theorem Closed.insert (h : Closed B) (e : text p = p::B) : Closed (text p) := by
  intro q hq
  rw [e] at hq
  rcases List.mem_cons.mp hq with rfl|u
  · exact List.Subset.refl _
  · rw [e]
    exact (h q u).trans (List.subset_cons_of_subset _ (List.Subset.refl _))

theorem text_closed (p : Expr) : Closed (text p) := by
  have z : Closed [] := by intro q h; contradiction
  induction p with
  | val | slot | width | get | take | again => exact z.insert rfl
  | one _ _ a => exact a.insert rfl
  | two _ _ _ a b | bind _ _ a b | scope _ _ a b => exact (a.union b).insert rfl
  | test _ _ _ a b c => exact ((a.union b).union c).insert rfl

theorem Fits.cons (a : x < 2^w) (b : Fits w l) : Fits w (x::l) := by
  intro z h
  rcases List.mem_cons.mp h with rfl|d
  · exact a
  · exact b _ d

theorem Fits.tail (a : Fits w (x::l)) : Fits w l :=
  fun z h => a z (List.mem_cons_of_mem _ h)

theorem Fits.slot (a : Fits w l) (i : Nat) : l[i]?.getD 0 < 2^w := by
  cases e : l[i]? with
  | none => exact Nat.pow_pos (by decide)
  | some v => exact a _ (List.mem_of_getElem? e)

theorem valid_empty (w : Nat) : Pool.empty.Valid w :=
  ⟨Nat.pow_pos (by decide), rfl, fun _ _ => rfl, fun _ => ⟨Nat.pow_pos (by decide),Nat.pow_pos (by decide)⟩⟩

theorem Pool.Valid.push (a : h.Valid w) (u : x < 2^w) (v : y < 2^w) (addr : h.size+1 < 2^w) :
    (h.push x y).Valid w := by
  refine ⟨addr,by simp [Pool.push,a.zero],?_,?_⟩
  · intro i lt
    change h.size+1 < i at lt
    simp [Pool.push,show i ≠ h.size+1 by omega,a.unused i (by omega)]
  intro i
  simp only [Pool.push]
  split
  · exact ⟨u,v⟩
  · exact a.small _

theorem Pool.Valid.read (a : h.Valid w) (i : Nat) :
    (h.read i).1 < 2^w ∧ (h.read i).2 < 2^w := by
  unfold Pool.read
  split
  · exact a.small _
  · exact ⟨Nat.pow_pos (by decide),Nat.pow_pos (by decide)⟩

variable {P : Pages} {D : Board}

theorem valid_board (w : Nat) : Board.empty.Valid w := by
  have z : 0 < 2^w := Nat.pow_pos (by decide)
  refine ⟨valid_empty _,z,z,z,⟨fun _ _ => z,by intro e h; contradiction⟩,?_,?_⟩
  · exact fun _ _ ne => False.elim (ne rfl)
  · intro e h
    contradiction

theorem Pages.Resident.grow {r s r' s' : Nat} (a : P.Resident r s)
    (nr : r ≤ r') (ns : s ≤ s') : P.Resident r' s' := by
  constructor
  · intro p j ne
    obtain ⟨pos,le,lt⟩ := a.cell p j ne
    exact ⟨pos,Nat.le_trans le nr,Nat.lt_of_lt_of_le lt ns⟩
  · intro e h
    obtain ⟨pos,le,lt⟩ := a.edit e h
    exact ⟨pos,Nat.le_trans le nr,Nat.lt_of_lt_of_le lt ns⟩

theorem Pages.Resident.set {r s p j z : Nat} (a : P.Resident r s)
    (live : 0 < p ∧ p ≤ r ∧ j < s) : (P.set p j z).Resident r s := by
  constructor
  · intro q k ne
    simp only [Pages.set] at ne
    split at ne
    · rename_i same
      obtain ⟨rfl,rfl⟩ := same
      exact live
    · exact a.cell q k ne
  · intro e h
    rcases List.mem_cons.mp h with rfl|old
    · exact live
    · exact a.edit e old

/-- A valid address fits in the row array. -/
theorem within_rows {r s p j : Nat} (live : 0 < p ∧ p ≤ r ∧ j < s) :
    (p-1)*s+j < s*r := by
  obtain ⟨pos,le,lt⟩ := live
  rw [Nat.mul_comm s r]
  have a := Nat.mul_le_mul_right s le
  rw [←Nat.sub_add_cancel (show 1 ≤ p from pos), Nat.succ_mul] at a
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt _) a

theorem Pages.Valid.set (a : P.Valid w) (row : x < 2^w) (pos : i < 2^w) (value : y < 2^w) :
    (P.set x i y).Valid w := by
  constructor
  · intro p j
    simp only [Pages.set]
    split
    · exact value
    · exact a.words ..
  · intro e h
    rcases List.mem_cons.mp h with rfl|old
    · exact ⟨row,pos,a.words ..⟩
    · exact a.records _ old

theorem Board.Valid.setup (a : D.Valid w) (u : x < 2^w) (v : y < 2^w) :
    (D.setup x y).Valid w := by
  unfold Board.setup
  split
  · exact ⟨a.pool,show max D.base x < 2^w by have := a.base; omega,v,a.pin,a.pages,
      a.resident.grow (Nat.le_refl _) (Nat.le_max_left ..)⟩
  · exact a

theorem Board.Valid.write (a : D.Valid w) (u : x < 2^w) (v : y < 2^w) :
    (D.write x D.pin y).Valid w := by
  simp only [Board.write]
  split
  · rename_i live
    exact ⟨a.pool,a.base,a.rounds,Nat.pow_pos (by decide),a.pages.set u a.pin v,
      a.resident.set live⟩
  · exact ⟨a.pool,a.base,a.rounds,Nat.pow_pos (by decide),a.pages,a.resident⟩

theorem State.Valid.bank (a : s.Valid w) (k : Bank) : (s.pool k).Valid w := by
  cases k
  · exact a.a
  · exact a.b.pool

theorem State.Valid.put (a : s.Valid w) (u : x < 2^w) (r : Reg) : (s.set r x).Valid w := by
  refine ⟨a.a,a.b,?_,a.tape,a.out⟩
  intro j
  simp only [State.set]
  split
  · exact u
  · exact a.reg _

theorem State.Valid.unary (a : s.Valid w) (u : x < 2^w) (o : Unary) :
    (unary s x o).2 < 2^w ∧ (unary s x o).1.Valid w := by
  cases o with
  | left k => exact ⟨((a.bank k).read x).1,a⟩
  | right k => exact ⟨((a.bank k).read x).2,a⟩
  | put r => exact ⟨u,a.put u r⟩
  | emit => exact ⟨u,a.a,a.b,a.reg,a.tape,Fits.cons u a.out⟩
  | base => exact ⟨a.b.base,a⟩
  | rounds => exact ⟨a.b.rounds,a⟩
  | pin => exact ⟨u,a.a,⟨a.b.pool,a.b.base,a.b.rounds,u,a.b.pages,a.b.resident⟩,a.reg,a.tape,a.out⟩

theorem State.Valid.binary (a : s.Valid w) (u : x < 2^w) (v : y < 2^w) (o : Binary)
    (h : (binary s x y o).2 < 2^w) : (binary s x y o).1.Valid w := by
  cases o with
  | alloc k =>
    cases k
    · exact ⟨a.a.push u v h,a.b,a.reg,a.tape,a.out⟩
    · exact ⟨a.a,⟨a.b.pool.push u v h,a.b.base,a.b.rounds,a.b.pin,a.b.pages,
        a.b.resident.grow (Nat.le_succ _) (Nat.le_refl _)⟩,a.reg,a.tape,a.out⟩
  | configure => exact ⟨a.a,a.b.setup u v,a.reg,a.tape,a.out⟩
  | write => exact ⟨a.a,a.b.write u v,a.reg,a.tape,a.out⟩
  | _ => exact a

theorem frames_cons (aok : a.Valid w B) (ks : ∀ b ∈ k, Frame.Valid w B b) :
    ∀ b ∈ a::k, Frame.Valid w B b := by
  intro b h
  rcases List.mem_cons.mp h with rfl|u
  · exact aok
  · exact ks _ u

end RangeLIS.CPU

/-! Relate the inductive accounting to an actual execution. Every
expression is entered once and every internal edge returns once. -/

namespace RangeLIS.CPU

variable {w i j x y : Nat} {s t u : State} {c d e : Snapshot} {l : List Nat} {f p : Expr}

def Walk (w : Nat) (c d : Snapshot) (i : Nat) := advance w i c = some d

theorem advance_add (w i j : Nat) (c : Snapshot) :
    advance w (i+j) c = (advance w i c).bind (advance w j) := by
  induction i generalizing c with
  | zero => rw [Nat.zero_add,advance]; rfl
  | succ i ih =>
    rw [Nat.succ_add,advance,advance,Option.bind_assoc]
    cases step w c
    · rfl
    · exact ih _

theorem Walk.join (a : Walk w c d i) (b : Walk w d e j) : Walk w c e (i+j) := by
  unfold Walk at *
  rw [advance_add,a]; exact b

theorem Walk.one (h : step w c = some d) : Walk w c d 1 := by
  unfold Walk; rw [advance,h]; rfl

theorem Walk.before (a : Walk w d e i) (h : step w c = some d) : Walk w c e (i+1) := by
  rw [Nat.add_comm]; exact (one h).join a

theorem Walk.after (a : Walk w c d i) (h : step w d = some e) : Walk w c e (i+1) :=
  a.join (one h)

theorem Halts.unique (a : Halts w p s x t i) (b : Halts w p s y u j) :
    x = y ∧ t = u ∧ i = j := by
  unfold Halts at *
  have eq : i = j := by
    rcases Nat.lt_trichotomy i j with h|h|h
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
      rw [hk,Nat.succ_add,←Nat.add_succ,advance_add,a] at b
      simp [advance,step,final] at b
    · exact h
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
      rw [hk,Nat.succ_add,←Nat.add_succ,advance_add,b] at a
      simp [advance,step,final] at a
  subst j
  have := a.symm.trans b
  simp [final] at this
  exact ⟨this.1,this.2,rfl⟩

theorem Runs.positive (h : Runs w f p l s x t i) : 0 < i := by cases h <;> omega

theorem Runs.walk (h : Runs w f p l s x t i) (k : List Frame) :
    Walk w ⟨.enter f p,k,l,s⟩ ⟨.leave x,k,l,t⟩ (2*i-1) := by
  induction h generalizing k with
  | val h => exact Walk.one (by simp [step,h])
  | slot | get | width => exact Walk.one rfl
  | take e h => exact Walk.one (by simp [step,e,h])
  | @one f p l s x t i o u y hp e ih =>
    rw [show 2*(i+1)-1=(2*i-1)+1+1 by have := hp.positive; omega]
    apply Walk.before (d := ⟨.enter f p,.apply o::k,l,s⟩) _ rfl
    exact (ih _).after (by simp [step,e])
  | @two f p l s x t i q y u j o v z hp hq e fit a b =>
    rw [show 2*(i+j+1)-1=(2*i-1+1)+(2*j-1+1)+1 by
      have := hp.positive; have := hq.positive; omega]
    apply Walk.before (d := ⟨.enter f p,.next o f q::k,l,s⟩) _ rfl
    exact ((a _).after (e := ⟨.enter f q,.combine o x::k,l,t⟩) rfl).join
      ((b _).after (by simp [step,e,fit]))
  | @bind f p l s x t i q y u j hp hq a b =>
    rw [show 2*(i+j+1)-1=(2*i-1+1)+(2*j-1+1)+1 by
      have := hp.positive; have := hq.positive; omega]
    apply Walk.before (d := ⟨.enter f p,.save f q::k,l,s⟩) _ rfl
    exact ((a _).after (e := ⟨.enter f q,.drop::k,x::l,t⟩) rfl).join ((b _).after rfl)
  | @yes f p l s x t i q y u j r hp nz hq a b =>
    rw [show 2*(i+j+1)-1=(2*i-1+1)+(2*j-1+1)+1 by
      have := hp.positive; have := hq.positive; omega]
    apply Walk.before (d := ⟨.enter f p,.choose f q r::k,l,s⟩) _ rfl
    exact ((a _).after (e := ⟨.enter f q,.pass::k,l,t⟩) (by simp [step,nz])).join
      ((b _).after rfl)
  | @no f p l s t i r y u j q hp hq a b =>
    rw [show 2*(i+j+1)-1=(2*i-1+1)+(2*j-1+1)+1 by
      have := hp.positive; have := hq.positive; omega]
    apply Walk.before (d := ⟨.enter f p,.choose f q r::k,l,s⟩) _ rfl
    exact ((a _).after (e := ⟨.enter f r,.pass::k,l,t⟩) rfl).join ((b _).after rfl)
  | @scope g p l s x t i f hp a =>
    rw [show 2*(i+1)-1=(2*i-1)+1+1 by have := hp.positive; omega]
    apply Walk.before (d := ⟨.enter g p,.pass::k,l,s⟩) _ rfl
    exact (a _).after rfl
  | @again f l s x t i hp a =>
    rw [show 2*(i+1)-1=(2*i-1)+1+1 by have := hp.positive; omega]
    apply Walk.before (d := ⟨.enter f f,.pass::k,l,s⟩) _ rfl
    exact (a _).after rfl

theorem Runs.halts (h : Runs w p p [] s x t i) : Halts w p s x t (2*i-1) := h.walk []

end RangeLIS.CPU

namespace RangeLIS.CPU

variable {w x y i j : Nat} {l : List Nat} {s t : State} {c d : Snapshot} {B : List Expr}
  {f p : Expr} {k : List Frame}

theorem enter_valid (closed : Closed B) (body : f ∈ B) (ptr : p ∈ B)
    (frames : ∀ a ∈ k, Frame.Valid w B a) (locals : Fits w l) (ok : s.Valid w)
    (h : step w ⟨.enter f p,k,l,s⟩ = some d) : d.Valid w B := by
  have kids := closed p ptr
  cases p with
  | val x =>
    simp only [step] at h
    split at h
    · rename_i u
      cases h; exact ⟨u,frames,locals,ok⟩
    · contradiction
  | slot j => cases h; exact ⟨locals.slot j,frames,locals,ok⟩
  | width => cases h; exact ⟨Nat.lt_two_pow_self,frames,locals,ok⟩
  | take =>
    cases eq : s.tape with
    | nil => simp [step,eq] at h
    | cons x xs =>
      have small := ok.tape
      rw [eq] at small
      have fit := small _ (List.mem_cons_self ..)
      simp [step,eq,fit] at h
      subst d
      exact ⟨fit,frames,locals,ok.a,ok.b,ok.reg,small.tail,ok.out⟩
  | get r => cases h; exact ⟨ok.reg r,frames,locals,ok⟩
  | one o p =>
    cases h
    exact ⟨⟨body,kids (by simp [text,text_self])⟩,frames_cons trivial frames,locals,ok⟩
  | two o p q | bind p q =>
    cases h
    exact ⟨⟨body,kids (by simp [text,text_self])⟩,
      frames_cons ⟨body,kids (by simp [text,text_self])⟩ frames,locals,ok⟩
  | test p q r =>
    cases h
    exact ⟨⟨body,kids (by simp [text,text_self])⟩,
      frames_cons ⟨body,kids (by simp [text,text_self]),kids (by simp [text,text_self])⟩ frames,
      locals,ok⟩
  | scope g p =>
    cases h
    exact ⟨⟨kids (by simp [text,text_self]),kids (by simp [text,text_self])⟩,
      frames_cons trivial frames,locals,ok⟩
  | again =>
    cases h
    exact ⟨⟨body,body⟩,frames_cons trivial frames,locals,ok⟩

theorem leave_valid (u : x < 2^w)
    (frames : ∀ a ∈ k, Frame.Valid w B a) (locals : Fits w l) (ok : s.Valid w)
    (h : step w ⟨.leave x,k,l,s⟩ = some d) : d.Valid w B := by
  cases k with
  | nil => contradiction
  | cons a k =>
    have valid := frames a (List.mem_cons_self ..)
    have ks : ∀ b ∈ k, Frame.Valid w B b := fun b h => frames b (List.mem_cons_of_mem _ h)
    cases a with
    | apply o =>
      cases h
      exact ⟨(ok.unary u o).1,ks,locals,(ok.unary u o).2⟩
    | next o f q =>
      cases h
      exact ⟨valid,frames_cons u ks,locals,ok⟩
    | combine o y =>
      simp only [step] at h
      split at h
      · rename_i fit
        cases h
        exact ⟨fit,ks,locals,ok.binary valid u o fit⟩
      · contradiction
    | save f q =>
      cases h
      exact ⟨valid,frames_cons trivial ks,Fits.cons u locals,ok⟩
    | drop =>
      cases l
      · contradiction
      · cases h; exact ⟨u,ks,locals.tail,ok⟩
    | choose f q r =>
      cases h
      exact ⟨⟨valid.1,by split; exact valid.2.2; exact valid.2.1⟩,
        frames_cons trivial ks,locals,ok⟩
    | pass =>
      cases h
      exact ⟨u,ks,locals,ok⟩

theorem Snapshot.Valid.step (a : c.Valid w B) (closed : Closed B)
    (go : step w c = some d) : d.Valid w B := by
  obtain ⟨e,k,l,s⟩ := c
  cases e with
  | enter f p => exact enter_valid closed a.pc.1 a.pc.2 a.frames a.locals a.state go
  | leave x => exact leave_valid a.pc a.frames a.locals a.state go

end RangeLIS.CPU

/-! A frame refers to at most three code locations. An allocation
appends exactly one record. Auxiliary edits can be reversed. -/

namespace RangeLIS.CPU

variable {i j w x y code limit : Nat} {p : Expr} {s t : State} {c d : Snapshot}
  {a b e : Pool} {B : List Expr}

theorem Pool.Intact.refl (a : Pool) : a.Intact a := ⟨Nat.le_refl _,fun _ _ => rfl⟩

theorem Pool.Intact.push (a : Pool) (x y : Nat) : a.Intact (a.push x y) := by
  refine ⟨Nat.le_succ _,?_⟩
  intro i h
  simp [Pool.push,show i ≠ a.size+1 by omega]

theorem Pool.Intact.chain (h : a.Intact b) (g : b.Intact e) : a.Intact e :=
  ⟨Nat.le_trans h.1 g.1,fun i k => (h.2 i k).trans (g.2 i (Nat.le_trans k h.1))⟩

theorem Pages.pop_set (P : Pages) (x i y : Nat) : (P.set x i y).pop = P := by
  cases P
  simp only [Pages.set,Pages.pop,Pages.mk.injEq,and_true]
  funext q j
  split
  · next h => rw [h.1,h.2]
  · rfl

theorem Pages.undo_add (P : Pages) (i j : Nat) : P.undo (i+j) = (P.undo i).undo j := by
  induction i generalizing P with
  | zero => rw [Nat.zero_add,Pages.undo]
  | succ i ih => simp only [Nat.succ_add,Pages.undo,ih]

theorem State.Intact.chain {u : State} (a : s.Intact t 1) (b : t.Intact u i) :
    s.Intact u (i+1) := by
  obtain ⟨j,l,r⟩ := b.edits
  obtain ⟨m,p,q⟩ := a.edits
  refine ⟨a.a.chain b.a,a.b.chain b.b,Nat.le_trans a.base b.base,
    by have := a.rows; have := b.rows; omega,j+m,by omega,?_⟩
  rw [Pages.undo_add,r,q]

theorem step_space (go : step w c = some d) :
    c.data.Intact d.data 1 ∧ storage d ≤ storage c + 8 := by
  obtain ⟨z,k,l,s⟩ := c
  cases z with
  | enter f p =>
    cases p with
    | val =>
      simp only [step] at go
      split at go
      · cases go; exact ⟨⟨.refl _,.refl _,Nat.le_refl _,Nat.le_succ _,0,Nat.zero_le _,rfl⟩,Nat.le_add_right ..⟩
      · contradiction
    | take =>
      simp only [step] at go
      split at go
      · contradiction
      split at go
      · cases go; exact ⟨⟨.refl _,.refl _,Nat.le_refl _,Nat.le_succ _,0,Nat.zero_le _,rfl⟩,Nat.le_add_right ..⟩
      · contradiction
    | _ =>
      cases go
      refine ⟨⟨.refl _,.refl _,Nat.le_refl _,Nat.le_succ _,0,Nat.zero_le _,rfl⟩,?_⟩
      simp only [storage,List.length_cons]; omega
  | leave x =>
    cases k with
    | nil => contradiction
    | cons next k =>
      cases next with
      | apply o =>
        cases go
        cases o <;> refine ⟨⟨.refl _,.refl _,Nat.le_refl _,Nat.le_succ _,0,Nat.zero_le _,rfl⟩,?_⟩ <;>
          simp only [storage,unary,State.set,List.length_cons] <;> omega
      | combine o y =>
        simp only [step] at go
        split at go
        · cases go
          cases o with
          | alloc bank =>
            cases bank
            · refine ⟨⟨.push ..,.refl _,Nat.le_refl _,Nat.le_succ _,0,Nat.zero_le _,rfl⟩,?_⟩
              simp only [storage,binary,Pool.push,List.length_cons]; omega
            · refine ⟨⟨.refl _,.push ..,Nat.le_refl _,Nat.le_refl _,0,Nat.zero_le _,rfl⟩,?_⟩
              simp only [storage,binary,Board.add,Pool.push,List.length_cons]; omega
          | configure =>
            simp only [binary,Board.setup]
            split
            · refine ⟨⟨.refl _,.refl _,Nat.le_max_left ..,Nat.le_succ _,0,Nat.zero_le _,rfl⟩,?_⟩
              simp only [storage,List.length_cons]; omega
            · refine ⟨⟨.refl _,.refl _,Nat.le_refl _,Nat.le_succ _,0,Nat.zero_le _,rfl⟩,?_⟩
              simp only [storage,List.length_cons]; omega
          | write =>
            simp only [binary,Board.write]
            split
            · refine ⟨⟨.refl _,.refl _,Nat.le_refl _,Nat.le_succ _,1,Nat.le_refl _,Pages.pop_set ..⟩,?_⟩
              simp only [storage,Pages.set,List.length_cons]; omega
            · refine ⟨⟨.refl _,.refl _,Nat.le_refl _,Nat.le_succ _,0,Nat.zero_le _,rfl⟩,?_⟩
              simp only [storage,List.length_cons]; omega
          | _ =>
            refine ⟨⟨.refl _,.refl _,Nat.le_refl _,Nat.le_succ _,0,Nat.zero_le _,rfl⟩,?_⟩
            simp only [storage,binary,List.length_cons]; omega
        · contradiction
      | drop =>
        cases l
        · contradiction
        · cases go
          refine ⟨⟨.refl _,.refl _,Nat.le_refl _,Nat.le_succ _,0,Nat.zero_le _,rfl⟩,?_⟩
          simp only [storage,List.length_cons]; omega
      | _ =>
        cases go
        refine ⟨⟨.refl _,.refl _,Nat.le_refl _,Nat.le_succ _,0,Nat.zero_le _,rfl⟩,?_⟩
        simp only [storage,List.length_cons]; omega

theorem advance_valid (h : c.Valid w B) (closed : Closed B)
    (a : advance w i c = some d) :
    d.Valid w B ∧ c.data.Intact d.data i ∧ storage d ≤ storage c + 8*i := by
  induction i generalizing c with
  | zero =>
    cases a; exact ⟨h,⟨.refl _,.refl _,Nat.le_refl _,Nat.le_refl _,0,Nat.zero_le _,rfl⟩,Nat.le_add_right ..⟩
  | succ i ih =>
    rw [advance] at a
    cases e : step w c with
    | none => simp [e] at a
    | some m =>
      rw [e] at a
      obtain ⟨ok,stores,usage⟩ := ih (h.step closed e) a
      obtain ⟨pair,bound⟩ := step_space e
      exact ⟨ok,pair.chain stores,by omega⟩

theorem Halts.safe (run : Halts w p s x t j) (h : s.Valid w)
    (room : code + s.tape.length + storage (boot p s) + 8*j + t.b.base*(s.b.size+j) ≤ limit) :
    Safe w code p s j limit := by
  intro i le
  have ok : (boot p s).Valid w (text p) :=
    ⟨⟨text_self _,text_self _⟩,by intro a h; contradiction,by intro a h; contradiction,h⟩
  cases e : advance w i (boot p s) with
  | none =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    unfold Halts at run
    rw [advance_add,e] at run
    contradiction
  | some c =>
    obtain ⟨v,pair,usage⟩ := advance_valid ok (text_closed p) e
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le le
    unfold Halts at run
    rw [hk,advance_add,e] at run
    have b : c.data.b.base ≤ t.b.base :=
      (advance_valid (i := k) (d := final x t) v (text_closed p) run).2.1.base
    have g := Nat.mul_le_mul b (Nat.le_trans pair.rows (Nat.add_le_add_left le _))
    simp only [boot] at g
    exact ⟨c,rfl,v,pair,by omega,usage⟩

theorem Halts.valid (run : Halts w p s x t i) (h : s.Valid w) :
    t.Valid w ∧ t.b.size ≤ s.b.size+i ∧ storage (final x t) ≤ storage (boot p s) + 8*i := by
  have ok : (boot p s).Valid w (text p) :=
    ⟨⟨text_self _,text_self _⟩,by intro a h; contradiction,by intro a h; contradiction,h⟩
  obtain ⟨v,pair,usage⟩ := advance_valid ok (text_closed p) run
  exact ⟨v.state,pair.rows,usage⟩

end RangeLIS.CPU

/-! Direct cost rules for compiling code on top of the word RAM. -/

namespace RangeLIS.CPU

variable {w i j k x y z : Nat} {l : List Nat} {s t u v : State} {f g p q r : Expr}

theorem Runs.unique (h : Runs w f p l s x t i) (a : Runs w f p l s y u j) :
    x = y ∧ t = u ∧ i = j := by
  induction h generalizing y u j with
  | val | slot | width | get => cases a; exact ⟨rfl,rfl,rfl⟩
  | take h =>
    cases a with
    | take e =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj (h.symm.trans e)
      exact ⟨rfl,rfl,rfl⟩
  | one _ e ih =>
    cases a with
    | one h d =>
      obtain ⟨rfl,rfl,rfl⟩ := ih h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (e.symm.trans d)
      exact ⟨rfl,rfl,rfl⟩
  | two _ _ e _ left right =>
    cases a with
    | two h d r =>
      obtain ⟨rfl,rfl,rfl⟩ := left h
      obtain ⟨rfl,rfl,rfl⟩ := right d
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (e.symm.trans r)
      exact ⟨rfl,rfl,rfl⟩
  | bind _ _ left right =>
    cases a with
    | bind h d =>
      obtain ⟨rfl,rfl,rfl⟩ := left h
      obtain ⟨rfl,rfl,rfl⟩ := right d
      exact ⟨rfl,rfl,rfl⟩
  | yes _ nz _ left right =>
    cases a with
    | yes h _ d =>
      obtain ⟨rfl,rfl,rfl⟩ := left h
      obtain ⟨rfl,rfl,rfl⟩ := right d
      exact ⟨rfl,rfl,rfl⟩
    | no h => exact False.elim (nz (left h).1)
  | no _ _ left right =>
    cases a with
    | no h d =>
      obtain ⟨_,rfl,rfl⟩ := left h
      obtain ⟨rfl,rfl,rfl⟩ := right d
      exact ⟨rfl,rfl,rfl⟩
    | yes h nz => exact False.elim (nz (left h).1.symm)
  | scope _ ih =>
    cases a with
    | scope h =>
      obtain ⟨rfl,rfl,rfl⟩ := ih h
      exact ⟨rfl,rfl,rfl⟩
  | again _ ih =>
    cases a with
    | again h =>
      obtain ⟨rfl,rfl,rfl⟩ := ih h
      exact ⟨rfl,rfl,rfl⟩

def Pay (w : Nat) (f p : Expr) (l : List Nat) (s : State) (x : Nat) (t : State) (i : Nat) :=
  ∃ j, Runs w f p l s x t j ∧ j ≤ i

namespace Pay

theorem weaken (a : Pay w f p l s x t i) (b : i ≤ j) : Pay w f p l s x t j := by
  obtain ⟨c,h,d⟩ := a
  exact ⟨c,h,Nat.le_trans d b⟩

theorem out (a : Pay w f p l s x t i) (b : x = y) : Pay w f p l s y t i := b ▸ a
theorem val (fit : x < 2^w) : Pay w f (.val x) l s x s 1 := ⟨_,.val fit,Nat.le_refl _⟩
theorem zero : Pay w f (.val 0) l s 0 s 1 := val (Nat.pow_pos (by decide))
theorem slot (i : Nat) : Pay w f (.slot i) l s (l[i]?.getD 0) s 1 := ⟨_,.slot,Nat.le_refl _⟩
theorem get (r : Reg) : Pay w f (.get r) l s (s.reg r) s 1 := ⟨_,.get,Nat.le_refl _⟩
theorem width : Pay w f .width l s w s 1 := ⟨_,.width,Nat.le_refl _⟩
theorem take {xs : List Nat} (eq : s.tape = x::xs) (fit : x < 2^w) :
    Pay w f .take l s x {s with tape := xs} 1 := ⟨_,.take eq fit,Nat.le_refl _⟩

theorem one (a : Pay w f p l s x t i) (o : Unary) :
    Pay w f (.one o p) l s (unary t x o).2 (unary t x o).1 (i+1) := by
  obtain ⟨_,h,d⟩ := a
  exact ⟨_,.one h rfl,Nat.succ_le_succ d⟩

theorem two (a : Pay w f p l s x t i) (b : Pay w f q l t y u j) (o : Binary)
    (fit : (binary u x y o).2 < 2^w) :
    Pay w f (.two o p q) l s (binary u x y o).2 (binary u x y o).1 (i+j+1) := by
  obtain ⟨_,h,d⟩ := a
  obtain ⟨_,m,e⟩ := b
  exact ⟨_,.two h m rfl fit,Nat.succ_le_succ (Nat.add_le_add d e)⟩

theorem bind (a : Pay w f p l s x t i) (b : Pay w f q (x::l) t y u j) :
    Pay w f (.bind p q) l s y u (i+j+1) := by
  obtain ⟨_,h,d⟩ := a
  obtain ⟨_,m,e⟩ := b
  exact ⟨_,.bind h m,Nat.succ_le_succ (Nat.add_le_add d e)⟩

theorem yes (a : Pay w f p l s x t i) (nz : x ≠ 0) (b : Pay w f q l t y u j) :
    Pay w f (.test p q r) l s y u (i+j+1) := by
  obtain ⟨_,h,d⟩ := a
  obtain ⟨_,m,e⟩ := b
  exact ⟨_,.yes h nz m,Nat.succ_le_succ (Nat.add_le_add d e)⟩

theorem no (a : Pay w f p l s 0 t i) (b : Pay w f r l t y u j) :
    Pay w f (.test p q r) l s y u (i+j+1) := by
  obtain ⟨_,h,d⟩ := a
  obtain ⟨_,m,e⟩ := b
  exact ⟨_,.no h m,Nat.succ_le_succ (Nat.add_le_add d e)⟩

theorem scope (a : Pay w g p l s x t i) : Pay w f (.scope g p) l s x t (i+1) := by
  obtain ⟨_,h,d⟩ := a
  exact ⟨_,.scope h,Nat.succ_le_succ d⟩

theorem again (a : Pay w f f l s x t i) : Pay w f .again l s x t (i+1) := by
  obtain ⟨_,h,d⟩ := a
  exact ⟨_,.again h,Nat.succ_le_succ d⟩

end Pay
end RangeLIS.CPU
