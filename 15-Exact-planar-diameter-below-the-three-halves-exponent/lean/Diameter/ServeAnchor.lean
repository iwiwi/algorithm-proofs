module

public import Diameter.PlanPrice

@[expose] public section

/-!
# The two-phase interface to the prepared anchor test
-/

namespace Diameter.Cuts.Frame

open Envelope Names Meter Growth

structure Inputs (X U : Type) {b m n : Nat} (c : Cuts b m) (d : Cuts b n) where
  cuts : Frame c d
  roots : X → Rope
  deck : Deck X
  fine : Sheets U n
  bonus : Reward X
  want : U → Nat
  H : Nat
  k : Nat

namespace Inputs

variable {X U : Type} {b m n P L time price Y : Nat} {c : Cuts b m} {d : Cuts b n}
  {w : U → Fin b → Int} {f : X → Fin b → Int} {l : Sheets X n}
  {B : Book} (a : Inputs X U c d) (i : Fin m)

abbrev layout := a.cuts.shared i a.fine a.deck a.k
abbrev records (y : Targets X) := input a.roots a.deck y a.bonus (2*(Reward.span a.H : Int))

structure OK (a : Inputs X U c d) (B : Book) (l : Sheets X n) (f : X → Fin b → Int)
    (w : U → Fin b → Int) (L P : Nat) : Prop where
  st : Stored B a.k a.roots f
  left : Full d f L l
  right : Full d w P a.fine
  pairs : Ready d l a.fine a.deck
  geo : Angular f
  localBound : Small f a.H
  weightBound : Small w a.H
  bonus : a.bonus.Bounds a.H
  room : 5*Reward.span a.H < 2^a.k

abbrev Search (U : Type) := U → Int → List Question → Meter Bool

def implement (s : Shared) (r : SheetRows) (want : U → Nat) (prog : Program U) : Meter (Search U) :=
  let z := prog.plan.compile s r
  ⟨fun u => Choice.invoke s r (prog.plan.choose z.out (prog.offer u)) prog.groups (want u),
    z.work+5⟩

def Handles (a : Inputs X U c d) (i : Fin m) (f : X → Fin b → Int)
    (w : U → Fin b → Int) (xs : List X) (search : Search U) (G : Nat) :=
  ∀ u z es zs, Sorted a.cuts es i zs → ¬Adj es i.val i.val →
    let q := search u z (a.cuts.list i a.fine u zs)
    (q.out = true ↔ Hit c i xs f (w u) (a.bonus.atLabel (a.want u)) es z) ∧
    q.work ≤ Growth.base a.k ^ 52 * (1+G+zs.length)

def cost (k Y P slots n : Nat) :=
  1024 * Growth.base (k+Y)^4 + Growth.base k^56*((1+P)*(1+slots))*n+5

variable {a i} {xs : List X} {y : Targets X} {prog : Program U} (o : a.OK B l f w L P)
  (listOk : Listed c i f xs y)

include o listOk

theorem OK.points : Points c i f y (a.layout i).out (a.records y) a.H :=
  Frame.points a.cuts a.fine o.geo listOk o.room o.localBound o.bonus

theorem serve (cap : y.size < 2^a.k)
    (q : Real c i f w y (a.layout i).out (a.records y) prog time price)
    (fit : prog.plan.bins ≤ 2^a.k) (bins : prog.plan.bins ≤ Y)
    (req : Scalar (a.k+Y) prog.plan.ids 2) (slots : prog.plan.slots ≤ Y)
    (tm : TermBound (a.k+Y) time 200 1) (rate : price+24 ≤ 1024) :
    let z := implement (a.layout i).out (a.records y) a.want prog
    a.Handles i f w xs z.out prog.groups ∧
      z.work ≤ cost a.k Y P prog.plan.slots y.size := by
  have data := a.cuts.shared_spec i o.st.sound o.st.room o.right o.pairs
  have bs := a.cuts.base i o.st o.left o.pairs (Nat.le_of_lt cap) a.bonus (2*(Reward.span a.H : Int))
  have sz : (a.layout i).out.width < 2^a.k := by
    change c.rest i < _
    have := o.st.room
    have := c.pos
    have := c.size
    have := c.arity i
    omega
  constructor
  · intro u z es zs h e
    obtain ⟨p,score,u₀⟩ := q.query u
    obtain ⟨ans,bill⟩ := trial o.st o.left o.pairs o.right cap u o.geo listOk score
      (Plan.choices q.complete u₀) h e (a.want u) z
    exact ⟨ans,Nat.le_trans bill (trial_rate (s:=(a.layout i).out) rfl sz rfl rfl cap rate)⟩
  exact Nat.add_le_add_right (Nat.le_trans (Plan.work q.complete data bs fit)
    (Plan.charge (s:=(a.layout i).out) rfl sz rfl rfl bins req slots tm)) _

end Inputs
end Diameter.Cuts.Frame
