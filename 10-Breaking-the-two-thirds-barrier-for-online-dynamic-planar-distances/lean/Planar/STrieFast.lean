module
public import Planar.STrie

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell Trie

universe u
variable {I : Type u} {G : Ctx I} {t w : I → Cell} {a : I → Nat}

theorem Idx.parent (p : G.Idx a) : G.Idx (fun i => Trie.parent (a i)) :=
  (p.sub (Idx.const _ 1)).div (Idx.const _ 2)

theorem Idx.even (p : G.Idx a) : G.Test (fun i => Trie.right (a i)) :=
  (p.rem (Idx.const _ 2)).eq (Idx.const _ 0)

theorem Fast.child (h : G.Fast t) (p : G.Idx a) : G.Fast (fun i => Trie.child (t i) (a i)) :=
  cond p.even h.right.right h.right.left

theorem Fast.replace (h : G.Fast t) (p : G.Idx a) (x : G.Fast w) :
    G.Fast (fun i => Trie.replace (t i) (a i) (w i)) :=
  h.left.pair (cond p.even (h.right.left.pair x) (x.pair h.right.right))

theorem Count.depth (h : G.Count a) : G.Small (fun i => Trie.depth (a i)) :=
  Small.le (h.add (Count.const _ 1)) (by intro i; simp only [bits,Trie.depth,Int.natAbs_natCast]; omega)

/-- A full path of transient calls. Arbitrary subtrees allowed at every
    intermediate address. -/
structure Descent (a : I → Nat) where
  origin : I
  key : Nat
  le : key ≤ a origin
  data : Cell

namespace Descent
variable (G a w)

def keys (v : Descent a) := decide (v.key ≠ 0)
def input (a : I → Nat) (w : I → Cell) (v : Descent a) := pair v.data (pair (nat v.key) (w v.origin))
def ctx (G : Ctx I) (a : I → Nat) (w : I → Cell) : Ctx (Descent a) := ⟨fun v => G.size v.origin,input a w⟩
def advance (j : {v : Descent a // keys a v = true}) : Descent a :=
  ⟨j.val.origin,Trie.parent j.val.key, Nat.le_trans
      (Nat.le_of_lt (Trie.smaller (of_decide_eq_true j.property))) j.val.le,
    Trie.child j.val.data j.val.key⟩

variable {G a w}

theorem key_ok (h : G.Count a) (w : I → Cell) :
    (ctx G a w).Idx Descent.key :=
  ⟨(ctx G a w).here.right.left, (Count.use h (Descent.origin (a:=a))).mono
    (fun i => i.le)⟩

theorem test (h : G.Count a) (w : I → Cell) :
    (ctx G a w).Test (keys a) :=
  ((key_ok h w).eq (Idx.const _ 0)).neg.same (by intro i; simp [keys])

abbrev More (a : I → Nat) := {v : Descent a // keys a v = true}
abbrev moving (G : Ctx I) (a : I → Nat) (w : I → Cell) :=
  (ctx G a w).on (fun v => keys a v = true)

theorem move (h : G.Count a) (w : I → Cell) :
    (moving G a w).Fast (fun v => input a w (advance a v)) := by
  have p := (key_ok h w).use (Subtype.val : More a → Descent a)
  let H := moving G a w
  exact (H.here.left.child p).pair (p.parent.1.pair H.here.right.right)

def initial (t : I → Cell) (a : I → Nat) (i : I) : Descent a :=
  ⟨i,a i,Nat.le_refl _,t i⟩

theorem start (h : G.Fast t) (p : G.Idx a) (x : G.Fast w) :
    Access (ctx G a w) G (initial t a) := ⟨fun _ => rfl,h.pair (p.1.pair x)⟩

theorem less (v : More a) :
    Trie.depth (advance a v).key < Trie.depth v.val.key :=
  Trie.drop (of_decide_eq_true v.property)

theorem nonzero (v : More a) : v.val.key ≠ 0 := of_decide_eq_true v.property

theorem last (v : {v : Descent a // keys a v = false}) : v.val.key = 0 :=
  Classical.byContradiction fun p => Bool.noConfusion
    (v.property.symm.trans (decide_eq_true p))

theorem reading (h : G.Count a) (w : I → Cell) :
    (ctx G a w).Fast (fun i => get i.data i.key) := by
  refine Paid.quick (whileFast (test h w) (advance a) (move h w) ?_ ?_ ?_ less)
    (key_ok h w).2.depth
  · exact (here _).left.left.same (by intro i;dsimp only [on,use,ctx,input]; rw [last i,get_zero,hd])
  · intro i;exact get_ne (nonzero i) _
  · intro; rfl

theorem writing (h : G.Count a) (w : I → Cell) :
    (ctx G a w).Fast (fun i => Trie.set i.data i.key (w i.origin)) := by
  refine Paid.quick (unrollFast (test h w) (advance a) (move h w) ?_ ?_ ?_ less)
    (key_ok h w).2.depth
  · let H := (ctx G a w).on (fun v => keys a v = false)
    apply Fast.same (H.here.right.right.pair H.here.left.right)
    intro i; dsimp only [H,on,use,ctx,input]; rw [last i];simp
  · let X := fun i : More a =>
      Trie.set (advance a i).data (advance a i).key (w (advance a i).origin)
    let H := (moving G a w).extend X
    have p := ((key_ok h w).use (Subtype.val : More a → Descent a)).ext X
    apply Fast.same (H.here.left.left.replace p H.here.right)
    intro i
    exact (set_ne (nonzero i) _ _).symm
  · intro; rfl

end Descent

theorem Fast.get (h : G.Fast t) (p : G.Idx a) :
    G.Fast (fun i => Trie.get (t i) (a i)) :=
  (Descent.reading p.2 _).pull (Descent.start h p G.null)

theorem Fast.put (h : G.Fast t) (p : G.Idx a) (x : G.Fast w) :
    G.Fast (fun i => Trie.set (t i) (a i) (w i)) :=
  (Descent.writing p.2 _).pull (Descent.start h p x)

end Planar.SCPU.Ctx
