module

public import Two.Amort

@[expose] public section

variable {δ : Nat}

namespace Two.Machine

open Cell

variable {I : Type} {D : Context I} {n : I → Nat}

structure Round (n : I → Nat) where
  i : I
  j : Nat
  le : j ≤ n i

def iterLoop (D : Context I) (n : I → Nat) (st : I → Nat → Cell) : Loop D (Round n) where
  root r := r.i
  initial i := ⟨i,0,Nat.zero_le _⟩
  same _ := rfl
  state r := st r.i r.j
  potential r := n r.i - r.j + 1
  bill _ := 1

def iterate (n : I → Nat) (st : I → Nat → Cell)
    (init : Fast δ D (fun i => st i 0))
    (test : ∀ {J : Type} {E : Context J} {e : J → I}, Access E D e →
      ∀ {j : J → Nat}, (∀ t, j t ≤ n (e t)) → Fast δ E (fun t => st (e t) (j t)) →
        Test δ E (fun t => j t < n (e t)))
    (step : ∀ {J : Type} {E : Context J} {e : J → I}, Access E D e →
      ∀ {j : J → Nat}, (∀ t, j t < n (e t)) → Fast δ E (fun t => st (e t) (j t)) →
        Fast δ E (fun t => st (e t) (j t+1))) :
    Work δ D (fun i => n i+1) (fun i => st i (n i)) := by
  let L := iterLoop D n st
  let out := fun r : Round n =>
    if r.j < n r.i then more (D.input r.i) (st r.i (r.j+1)) else stop (st r.i r.j)
  have a := Access.loop L
  apply L.run (out:=out) (init.weaken (fun _ => Nat.succ_pos _)) (fun _ => Nat.le_refl _)
  · apply (test a (j:=Round.j) Round.le L.stateFast).choose
    · intro J E e k h
      have w := step (a.comp k) (j:=fun j => (e j).j) h (L.stateFast.atCtx k)
      exact ((Word.int _ 1).read.both ((L.base.atCtx k).both w)).eq
        (by intro j; exact (ite_eq_left (h j)).symm)
    · intro J E e k h
      exact (L.stateFast.atCtx k).stop.eq (by intro j; exact (ite_eq_right (h j)).symm)
  · intro r
    unfold out
    split
    next e =>
      right
      exact ⟨⟨r.i,r.j+1,e⟩,rfl,rfl,by simp [L,iterLoop]; omega⟩
    next e =>
      left
      have u : r.j = n r.i := Nat.le_antisymm r.le (Nat.le_of_not_gt e)
      simp [L,iterLoop,u]

def forNat (w : Word δ D (fun i => n i)) (st : I → Nat → Cell)
    (init : Fast δ D (fun i => st i 0))
    (step : ∀ {J : Type} {E : Context J} {e : J → I}, Access E D e →
      ∀ {j : J → Nat}, (∀ t, j t < n (e t)) → Word δ E (fun t => j t) →
        Fast δ E (fun t => st (e t) (j t)) → Fast δ E (fun t => st (e t) (j t+1))) :
    Work δ D (fun i => n i+1) (fun i => st i (n i)) := by
  apply Work.right (a:=fun i => num (n i))
  apply iterate n (fun i j => pair (num j) (st i j)) ((Word.int _ 0).read.both init)
  · intro J E e k j u v
    have a : Word δ E (fun t => j t) :=
      ⟨v.left,(w.small.atCtx k).mono (fun t => by simp; exact u _)⟩
    exact (a.lt (w.atCtx k)).iff (by simp)
  · intro J E e k j u v
    have a : Word δ E (fun t => j t) :=
      ⟨v.left,(w.small.atCtx k).mono (fun t => by simp; exact Nat.le_of_lt (u _))⟩
    exact ((a.add (Word.int _ 1)).read.both (step k u a v.right)).eq (by simp)

def Word.power (w : Word δ D (fun i => n i)) (h : Poly D n) :
    Word (δ+1) D (fun i => 2^n i) := by
  refine ⟨Work.fast (m:=fun i => n i+1) ?_ (h.add (.const _ 1)),h.powTwo⟩
  apply forNat w (fun _ j => num (2^j)) (Word.int _ 1).read
  intro J E e k j u _ v
  have a : Word δ E (fun t => 2^j t) :=
    ⟨v,((h.atCtx k).mono (fun t => Nat.le_of_lt (u t))).powTwo⟩
  exact (a.mul (Word.int _ 2)).read.eq (by simp [Int.pow_succ])

def rangeStream (w : Word δ D (fun i => n i)) :
    Stream δ D (fun i => n i+1) (fun i => List.range (n i)) (fun _ x => num x) := by
  have a : Stream δ D (fun i => n i+1) (fun i => (List.range (n i)).reverse)
      (fun _ x => num x) := by
    refine ⟨?_,.le (by simp)⟩
    apply forNat w (fun _ j => serial (fun x : Nat => num x) (List.range j).reverse) (Fast.nil _)
    intro J E e k j u x v
    exact (x.read.both v).eq (by intro t; simp [List.range_succ])
  simpa using a.reverse

end Two.Machine
