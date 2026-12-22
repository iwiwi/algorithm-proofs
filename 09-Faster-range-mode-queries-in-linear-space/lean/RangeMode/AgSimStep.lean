module

public import RangeMode.AgSimRead

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe

namespace Monitor

variable {I : Type} {e : Env I} {s : I → State} {q : Program} {h U w x : I → Nat}

theorem Visible.after (p : Visible e q s) (a : Limits e q h U w)
    (π : I → State → Nat) (old : Know e (fun i => π i (s i)))
    (step : ∀ ins∈q, Know e (fun i => π i (exec (w i) (s i) ins))) :
    Know e (fun i => π i (tick q (h i) (U i) (w i) (s i))) := by
  let u (i : I) (z : Option Instr) :=
    match z with
    | none => π i (s i)
    | some ins => π i (turn (h i) (U i) (w i) (s i) ins)
  apply (p.pc.fetch a.room q u old _).congr
  · intro i; unfold tick u; cases q[(s i).pc]? <;> rfl
  intro ins hi
  apply ((p.allowed a hi).choose (step ins hi) old).congr
  intro i; dsimp only [u,turn]; split <;> rfl

theorem Visible.counter (p : Visible e q s) (a : Limits e q h U w) :
    Know e (fun i => (tick q (h i) (U i) (w i) (s i)).pc) := by
  apply p.after a (fun _ => State.pc) p.pc
  have hv := p.pc.add a.room.one (a.words.le (by intro i; have := p.bound i; omega))
  intro ins hi
  have hn := member hi
  cases ins with
  | branchLE j k t =>
    simp only [footprint] at hn
    exact (p.reg a j (by omega)).leIf (p.reg a k (by omega)) (a.lit t (by omega)) hv
  | halt => exact p.pc
  | _ => exact hv

theorem Visible.change (p : Visible e q s) (a : Limits e q h U w)
    (hx : Know e x) (hi : ∀ i, x i<extent q) :
    Know e (fun i => (tick q (h i) (U i) (w i) (s i)).reg (x i)) := by
  have hr := p.registers.get (Refines.refl e) hx hi
  apply p.after a (fun i z => z.reg (x i)) hr
  intro ins hs
  have hn := member hs
  cases ins with
  | const j v =>
    simp only [footprint] at hn
    exact hx.eqIf (a.lit j (by omega))
      ((Know.literalMod e v).congr (fun i => by rw [a.width i])) hr
  | binary op j k r =>
    simp only [footprint] at hn
    exact hx.eqIf (a.lit j (by omega)) ((p.reg a k (by omega)).op
      (p.reg a r (by omega)) op (fun i _ _ => by rw [a.width i])) hr
  | load j k =>
    simp only [footprint] at hn
    exact hx.eqIf (a.lit j (by omega)) (p.memory.atKey (p.reg a k (by omega))) hr
  | _ => exact hr

theorem Visible.cell (p : Visible e q s) (a : Limits e q h U w)
    (hx : Know e x) :
    Know e (fun i => (tick q (h i) (U i) (w i) (s i)).mem (x i)) := by
  have hr := p.memory.atKey hx
  apply p.after a (fun i z => z.mem (x i)) hr
  intro ins hs
  have hn := member hs
  cases ins with
  | store j k =>
    simp only [footprint] at hn
    exact hx.eqIf (p.reg a j (by omega)) (p.reg a k (by omega)) hr
  | _ => exact hr

theorem Visible.step (p : Visible e q s) (a : Limits e q h U w) :
    Visible e q (fun i => tick q (h i) (U i) (w i) (s i)) :=
  ⟨p.counter a,⟨fun hf hx hi => (p.pull hf).change (a.pull hf) hx hi⟩,
    ⟨fun hf hx => (p.pull hf).cell (a.pull hf) hx⟩, fun i => extent_pc (p.bound i)⟩

def haltBit (q : Program) (s : State) := decide (q[s.pc]?=some .halt)

theorem Visible.halt (p : Visible e q s) (he : Room e) :
    Flag e (fun i => haltBit q (s i)) := by
  apply p.pc.fetch he q (fun _ op => bit (decide (op=some .halt))) (Know.zero e)
  intro i _
  cases i with
  | halt => exact he.one
  | _ => exact Know.zero _

end Monitor

end RangeMode.AG
