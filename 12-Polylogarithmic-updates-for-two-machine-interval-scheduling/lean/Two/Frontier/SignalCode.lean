module
public import Two.Frontier.Bundle

@[expose] public section

variable {δ : Nat}
namespace Two

def normal (P : Int) (p : Signal) := p.map (·%P)
def clean (P : Int) (p : Signal) := 0 ≤ p.getD 0 ∧ p.getD 0 < P

theorem clean_normal {P : Int} (hp : 0<P) (p : Signal) : clean P (normal P p) := by
  cases p with
  | none => exact ⟨Int.le_refl _,hp⟩
  | some x => exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hp⟩

theorem norm_signal {P : Int} {s : List Job} (hp : 0<P) (h : Valid s) (p : Signal) :
    intended P s (normal P p) = intended P s p := by
  cases p with
  | none => rfl
  | some x => exact funext (fun z => second_congr hp h (Int.emod_emod x _) z)

namespace Machine
open Cell Keys Duo Change

def beacon (p : Signal) := pair (bit p.isSome) (num (p.getD 0))
structure SignalRead (δ : Nat) (D : Context I) (p : I → Signal) where
  live : Test δ D (fun i => (p i).isSome = true)
  value : Word δ D (fun i => (p i).getD 0)

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {P a c z : I → Int} {p : I → Signal} {f : I → Int → Int} {b : I → Bool}

def SignalRead.raiseTo (v : SignalRead δ D p) (j : Nat) (le : δ ≤ j := by decide) :
    SignalRead j D p := ⟨v.live.raiseTo j le,v.value.raiseTo j le⟩

def SignalRead.next (v : SignalRead δ D p) : SignalRead (δ+1) D p :=
  v.raiseTo _ (Nat.le_succ _)

def SignalRead.read (v : SignalRead δ D p) : Fast δ D (fun i => beacon (p i)) :=
  v.live.bit.both v.value.read

def SignalRead.atCtx (v : SignalRead δ D p) (r : Access E D e) :
    SignalRead δ E (fun j => p (e j)) := ⟨v.live.atCtx r,v.value.atCtx r⟩

def SignalRead.ofRead (q : Period δ D P) (s : ∀ i, clean (P i) (p i))
    (v : Fast δ D (fun i => beacon (p i))) : SignalRead δ D p :=
  ⟨Fast.bitTest v.left,⟨v.right,q.short (fun i => (s i).1) (fun i => (s i).2)⟩⟩

def SignalRead.empty (D : Context I) : SignalRead δ D (fun _ => none) :=
  ⟨Fast.bitTest (Fast.bitConst _ false),Word.int _ 0⟩

def SignalRead.constant (v : Word δ D a) : SignalRead δ D (fun i => some (a i)) :=
  ⟨Fast.bitTest (Fast.bitConst _ true),v⟩

def SignalRead.option {u v : I → Signal} {q : I → Prop} [DecidablePred q] (h : Test δ D q)
    (m : SignalRead δ D u) (n : SignalRead δ D v) :
    SignalRead δ D (fun i => if q i then u i else v i) := by
  have y : Fast δ D (fun i => beacon (if q i then u i else v i)) :=
    (h.ite m.read n.read).eq (by intro i; split <;> rfl)
  exact ⟨Fast.bitTest y.left,(h.word m.value n.value).eq (by intro i; split <;> rfl)⟩

def SignalRead.eq {q : I → Signal} (v : SignalRead δ D p) (h : ∀ i, p i=q i) :
    SignalRead δ D q := by rw [←funext h]; exact v

def SignalRead.active (v : SignalRead δ D p) (t : Test δ D (fun i => b i=true)) :
    SignalRead δ D (fun i => Two.active (b i) (p i)) := option t v (.empty _)

def SignalRead.pass (v : SignalRead δ D p) (q : Query δ D f) :
    SignalRead δ D (fun i => Two.pass (p i) (f i)) :=
  (option v.live (.constant (q.direct v.value)) (.empty _)).eq
    (by intro i; cases p i <;> rfl)

def SignalRead.norm (v : SignalRead δ D p) (q : Period δ D P) :
    SignalRead δ D (fun i => normal (P i) (p i)) :=
  (option v.live (.constant (v.value.mod q.read)) (.empty _)).eq
    (by intro i; cases p i <;> rfl)

def SignalRead.pulse (v : SignalRead δ D p) (q : Period δ D P)
    (r : Query δ D f) : Batch δ D (fun _ => 1) (fun i => Two.pulse (P i) (f i) (p i)) := by
  have a := (r.direct v.value).mod q.read
  apply (Batch.one a).select
  · intro i x; cases p i <;> simp [Two.pulse]
  intro J E e k z m w
  exact ((v.live.atCtx k).and (w.test (a.atCtx k))).iff
    (by intro i; cases p (e i) <;> simp [Two.pulse])

def Word.doGate (q : Period δ D P) (u : Word δ D a) (v : Word δ D c) (w : Word δ D z) :
    Word δ D (fun i => gate (P i) (a i) (c i) (z i)) :=
  let t := v.sub ((v.sub w).mod q.read)
  (t.min u).add (w.sub t)

def SignalRead.threshold (v : SignalRead δ D p) (r : Fibre δ D P f) :
    Word δ D (fun i => tip (P i) (f i) ((p i).getD 0)) :=
  r.upper (Access.refl D) (r.forward (Access.refl D) v.value)

def SignalRead.capped (v : SignalRead δ D p) (q : Period δ D P)
    (a : Word δ D (fun i => tip (P i) (f i) ((p i).getD 0))) :
    Query δ D (fun i => clamp (P i) (f i) (p i)) := by
  intro J E e h x w
  have z := Word.doGate (q.atCtx h) (v.value.atCtx h) (a.atCtx h) w
  exact ((v.live.atCtx h).word z w).eq (by intro j; dsimp only; cases p (e j) <;> rfl)

def SignalRead.capFibre (v : SignalRead δ D p) (q : Period δ D P)
    (k : ∀ i, Circle (P i) (f i))
    (a : Word δ D (fun i => tip (P i) (f i) ((p i).getD 0))) :
    Fibre δ D P (fun i => clamp (P i) (f i) (p i)) := by
  apply Fibre.fromAdj (fun i => (clamp_lift (q.pos i) (k i) _).circle) (v.capped q a)
  intro J E e h x w
  have z := Word.doGateAdj (q.atCtx h) (v.value.atCtx h) (a.atCtx h)
    (fun i => clamp_low (q.pos _) (k _) _) w
  apply ((v.live.atCtx h).word z w).eq
  intro i
  dsimp only
  cases p (e i) with
  | none => exact (adjIdentity (q.pos _) _).symm
  | some _ => rfl

def SignalRead.choose (v : SignalRead δ D p) (q : Period δ D P)
    (r : Query δ D f) (k : ∀ i, Circle (P i) (f i)) (t : Test δ D (fun i => b i=true)) :
    SignalRead (δ+1) D (fun i => chooseSignal (P i) (f i) (b i) (p i)) := by
  have y := r.direct (Word.int D 0)
  have l := Query.adjoint q.read q.pos k r (Access.refl D) y.next
  have u : Test (δ+1) D (fun i => synced (P i) (f i)) :=
    ((Query.direct r.next (l.add (Word.int _ 1))).mod q.read.next).test (y.mod q.read).next
  exact option (t.raiseTo _ (Nat.le_succ _)) (option u (.constant l) (.empty _)) v.next

end Machine
end Two
