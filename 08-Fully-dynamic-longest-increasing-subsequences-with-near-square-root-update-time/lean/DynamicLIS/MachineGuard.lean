module

public import DynamicLIS.MachineROM

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace DynamicLIS.Machine

variable {K : Type} {x y z : Value K} {p q r : Ref K}
  {i j k n m W t u : Nat} {self a b c : Code}
  {h g : Heap K} {s s' s'' : State K} {l : List (Cont K)} {rom : List Code}

variable [LT K] [DecidableLT K]

def Guard (W : Nat) (s : State K) :=
  match s.ctrl with
  | .run _ (.op o) x => Sized W s.mem.used (o.register s.mem x)
  | _ => True

theorem Valid.preserve (hs : Valid W rom s) (hg : Guard W s) : Valid W rom (step s) := by
  rcases s with ⟨h,l,c⟩
  obtain ⟨hh,hl,hc⟩ := hs
  cases c with
  | run self a p =>
    obtain ⟨hf,ha,hp⟩ := hc
    cases a with
    | op o => rw [step]; exact ⟨hh,hl,hg⟩
    | thenDo a b =>
      rw [step]
      have he := ha.next
      exact ⟨hh,hl.cons (f:=.next self b) ⟨hf,he.2⟩,hf,he.1,hp⟩
    | pair a b =>
      rw [step]
      have he := ha.both
      exact ⟨hh,hl.cons (f:=.right self b p) ⟨hf,he.2,hp⟩,hf,he.1,hp⟩
    | branch a b c =>
      rw [step]
      have he := ha.test
      exact ⟨hh,hl.cons (f:=.branch self b c p) ⟨hf,he.2.1,he.2.2,hp⟩,hf,he.1,hp⟩
    | fix a => rw [step]; exact ⟨hh,hl,ha.fix,ha.fix,hp⟩
    | again => rw [step]; exact ⟨hh,hl,hf,hf,hp⟩
  | ret p =>
    cases l with
    | nil => exact ⟨hh,hl,hc⟩
    | cons f l =>
      have h₁ := hl.split
      cases f with
      | next s a => exact ⟨hh,h₁.2,h₁.1.1,h₁.1.2,hc⟩
      | right s a q =>
        exact ⟨hh,h₁.2.cons (f:=.collect p) hc,h₁.1.1,h₁.1.2.1,h₁.1.2.2⟩
      | collect q =>
        exact ⟨hh.push (p:=q) (q:=p) h₁.1 hc,h₁.2.mono (Nat.le_succ _),Nat.lt_succ_self _⟩
      | branch s a b q =>
        have hcode : Known rom (if p.truth then a else b) := by
          split
          · exact h₁.1.2.1
          · exact h₁.1.2.2.1
        exact ⟨hh,h₁.2,h₁.1.1,hcode,h₁.1.2.2.2⟩

structure Prefix (W : Nat) (s : State K) (n : Nat) : Prop where
  good : ∀ i,i<n → (advance s i).done=false ∧ Guard W (advance s i)

theorem Prefix.enter (hd : s.done=false) (hg : Guard W s) (hp : Prefix W (step s) t) :
    Prefix W s (t+1) := by
  constructor
  intro i hi
  cases i with
  | zero => exact ⟨hd,hg⟩
  | succ i => exact hp.good i (by omega)

theorem Prefix.one (hd : s.done=false) (hg : Guard W s) : Prefix W s 1 :=
  enter hd hg ⟨fun i hi => False.elim (Nat.not_lt_zero i hi)⟩

theorem Prefix.comp (ha : Prefix W s t) (he : advance s t=s') (hb : Prefix W s' u) :
    Prefix W s (t+u) := by
  constructor
  intro i hi
  by_cases h : i<t
  · exact ha.good _ h
  rw [show i=t+(i-t) by omega,advance_add,he]
  exact hb.good _ (by omega)

theorem Prefix.clean (hp : Prefix W s t) (hs : Valid W rom s) (hi : i≤t) :
    Valid W rom (advance s i) := by
  induction i with
  | zero => exact hs
  | succ i ih =>
    rw [advance_add]
    exact (ih (by omega)).preserve (hp.good _ hi).2

end DynamicLIS.Machine
