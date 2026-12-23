module

public import Two.Iterate

@[expose] public section

variable {δ : Nat}

namespace Two.Machine

open Cell

variable {I : Type} {D : Context I} {n m : I → Nat} {x y : I → Int}

def Word.natAbs (h : Word δ D x) : Word δ D (fun i => (x i).natAbs) :=
  (h.max ((Word.int D 0).sub h)).eq (by intro i; omega)

def Word.toNat (h : Word δ D x) : Word δ D (fun i => (x i).toNat) :=
  (h.max (.int D 0)).eq (by intro i; omega)

def Word.succ (h : Word δ D (fun i => n i)) : Word δ D (fun i => (n i+1 : Nat)) :=
  (h.add (.int D 1)).eq (by simp)

def Word.natAdd (h : Word δ D (fun i => n i)) (a : Word δ D (fun i => m i)) :
    Word δ D (fun i => (n i + m i : Nat)) := (h.add a).eq (by simp)

def Word.natSub (h : Word δ D (fun i => n i)) (a : Word δ D (fun i => m i)) :
    Word δ D (fun i => (n i - m i : Nat)) := (h.sub a).toNat.eq (by intro; omega)

def Word.natMul (h : Word δ D (fun i => n i)) (a : Word δ D (fun i => m i)) :
    Word δ D (fun i => (n i * m i : Nat)) := (h.mul a).eq (by simp)

def Word.natDiv (h : Word δ D (fun i => n i)) (a : Word δ D (fun i => m i)) :
    Word δ D (fun i => (n i / m i : Nat)) := (h.div a).eq (by simp [Int.natCast_ediv])

def Word.natMod (h : Word δ D (fun i => n i)) (a : Word δ D (fun i => m i)) :
    Word δ D (fun i => (n i % m i : Nat)) := (h.mod a).eq (by simp [Int.natCast_emod])

def Word.ltNat (h : Word δ D (fun i => n i)) (a : Word δ D (fun i => m i)) :
    Test δ D (fun i => n i < m i) := (h.lt a).iff (by simp)

def Word.leNat (h : Word δ D (fun i => n i)) (a : Word δ D (fun i => m i)) :
    Test δ D (fun i => n i ≤ m i) := (h.le a).iff (by simp)

def Word.eqNat (h : Word δ D (fun i => n i)) (a : Word δ D (fun i => m i)) :
    Test δ D (fun i => n i = m i) := (h.test a).iff (by intro; omega)

theorem log2_test (m k : Nat) :
    k < m.log2 ↔ (2:Int)^(k+1) ≤ m := by
  by_cases e : m = 0
  · simp [e,Int.pow_pos]
  have h := Nat.log2_lt (k:=k+1) e
  have a : (2:Int)^(k+1) ≤ m ↔ 2^(k+1) ≤ m := by
    rw [← Int.ofNat_le]; simp
  rw [a]
  omega

theorem Short.log (h : Short D (fun i => n i)) : Poly D (fun i => (n i).log2) :=
  Poly.mono h (by intro; simp [bits])

def Word.log (h : Word δ D (fun i => n i)) : Word (δ+1) D (fun i => (n i).log2) := by
  have u := Short.log h.small
  let st := fun (_ : I) (k : Nat) => pair (num k) (num (2^(k+1)))
  refine ⟨?_,Short.nat u⟩
  refine Work.left (b:=fun i => num (2^((n i).log2+1))) (Work.fast (m:=fun i => (n i).log2+1)
    ?_ (u.add (.const D 1)))
  apply iterate (fun i => (n i).log2) st ((Word.int _ 0).read.both (Word.int _ 2).read)
  · intro J E e k j b r
    have p := (u.atCtx k).mono (n:=j) b
    have w : Word δ E (fun t => 2^(j t+1)) :=
      ⟨Work.right (a:=fun t => num (j t)) r,(p.add (.const _ 1)).powTwo⟩
    exact (w.le (h.atCtx k)).iff (fun _ => (log2_test ..).symm)
  · intro J E e k j b r
    have p := (u.atCtx k).mono (n:=j) (fun t => Nat.le_of_lt (b t))
    have a : Word δ E (fun t => j t) :=
      ⟨Work.left (b:=fun t => num (2^(j t+1))) r,Short.nat p⟩
    have w : Word δ E (fun t => 2^(j t+1)) :=
      ⟨Work.right (a:=fun t => num (j t)) r,(p.add (.const _ 1)).powTwo⟩
    exact (a.succ.read.both ((w.mul (Word.int _ 2)).read)).eq
      (fun t => by unfold st; rw [Int.pow_succ _ (j t+1)])

def Word.bits (h : Word δ D x) : Word (δ+1) D (fun i => Machine.bits (x i)) :=
  ((Word.int D 2).add h.natAbs.log).eq (by simp [Machine.bits])

end Two.Machine
