module

public import Diameter.Trie

@[expose] public section

/-!
# Assigning canonical names

Keys encode a constant number of polynomially bounded integers.
Fresh names are consecutive, starting at one. All old names survive,
including those used in older versions of a string.
-/

namespace Diameter

/-- Disjoint intervals beginning at consecutive squares. -/
def pair (x y : Nat) := (x+y)*(x+y)+x

theorem pair_lt {x y a b : Nat} (h : x+y < a+b) : pair x y < pair a b := by
  have t := Nat.mul_le_mul h h
  rw [Nat.succ_mul,Nat.mul_succ] at t
  unfold pair
  omega

theorem pair_injective {x y a b : Nat} (h : pair x y = pair a b) : x = a ∧ y = b := by
  have e : x+y = a+b := by
    rcases Nat.lt_trichotomy (x+y) (a+b) with lt|eq|gt
    · have := pair_lt lt; omega
    · exact eq
    · have := pair_lt gt; omega
  unfold pair at h
  rw [e] at h
  omega

theorem pair_le {x y a b : Nat} (u : x ≤ a) (v : y ≤ b) : pair x y ≤ pair a b :=
  Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add u v) (Nat.add_le_add u v)) u

def tuple (x y : Nat) (z : Int) := pair (pair x y) (signedKey z)

theorem tuple_injective {x y a b : Nat} {z w : Int} (e : tuple x y z = tuple a b w) :
    x = a ∧ y = b ∧ z = w := by
  obtain ⟨p,q⟩ := pair_injective e
  obtain ⟨x,y⟩ := pair_injective p
  exact ⟨x,y,signedKey_injective q⟩

def maxTuple (names mag : Nat) := pair (pair names names) (2*mag)

theorem tuple_le {x y names mag : Nat} {z : Int} (hx : x ≤ names) (hy : y ≤ names)
    (hz : z.natAbs ≤ mag) : tuple x y z ≤ maxTuple names mag :=
  pair_le (pair_le hx hy) (Nat.le_trans (signedKey_small z) (Nat.mul_le_mul_left 2 hz))

structure Book where
  size : Nat
  dict : Trie Nat

namespace Book

def empty : Book := ⟨0,.empty⟩

def name (b : Book) (k : Nat) := (b.dict.key k).out

structure Sound (b : Book) : Prop where
  range : ∀ k, b.name k ≤ b.size
  injective : ∀ i j, 0 < b.name i → b.name i = b.name j → i = j

structure Extends (a b : Book) : Prop where
  size : a.size ≤ b.size
  keep : ∀ i, 0 < a.name i → b.name i = a.name i

theorem initial : empty.Sound where
  range i := by simp [empty,name,Trie.key_empty]
  injective i j h := by simp [empty,name,Trie.key_empty] at h

variable {a b c : Book} {i j h : Nat}

theorem Extends.refl (a : Book) : a.Extends a := ⟨Nat.le_refl _,fun _ _ => rfl⟩

theorem Extends.trans (ab : a.Extends b) (bc : b.Extends c) : a.Extends c where
  size := Nat.le_trans ab.size bc.size
  keep i pos := by
    have x := ab.keep i pos
    exact (bc.keep i (by omega)).trans x

def intern (a : Book) (k : Nat) : Meter (Book × Nat) :=
  let old := a.dict.key k
  if old.out = 0 then
    let new := a.dict.put k (a.size+1)
    ⟨(⟨a.size+1,new.out⟩,a.size+1),old.work+new.work+1⟩
  else ⟨(a,old.out),old.work+1⟩

structure Result (a : Book) (i : Nat) (z : Book × Nat) : Prop where
  sound : z.1.Sound
  extendsBook : a.Extends z.1
  limit : z.1.size ≤ a.size+1
  positive : 0 < z.2
  names : z.1.name i = z.2

theorem intern_ok (ok : a.Sound) (i : Nat) : Result a i (a.intern i).out := by
  by_cases old : a.name i = 0
  · let b : Book := ⟨a.size+1,(a.dict.put i (a.size+1)).out⟩
    have nv (j) : b.name j = if j = i then a.size+1 else a.name j := Trie.key_put ..
    have id : (a.intern i).out = (b,a.size+1) := by
      change (a.dict.key i).out = 0 at old
      simp [intern,old,b]
    rw [id]
    refine ⟨⟨?_,?_⟩,⟨Nat.le_succ _,?_⟩,Nat.le_refl _,Nat.succ_pos _,by simpa using nv i⟩
    · intro j
      change b.name j ≤ a.size+1
      rw [nv]
      split
      · exact Nat.le_refl _
      · exact Nat.le_trans (ok.range _) (Nat.le_succ _)
    · intro u v pos eq
      change 0 < b.name u at pos
      change b.name u = b.name v at eq
      rw [nv] at pos
      rw [nv,nv] at eq
      have := ok.range u
      have := ok.range v
      by_cases ui : u = i <;> by_cases vi : v = i
      · omega
      · simp only [ui,vi,ite_true,ite_false] at eq; omega
      · simp only [ui,vi,ite_true,ite_false] at eq; omega
      · simp only [ui,vi,ite_false] at pos eq
        exact ok.injective _ _ pos eq
    · intro j p
      have ne : j ≠ i := by intro e; subst j; omega
      change b.name j = _
      simp [nv,ne]
  · have id : (a.intern i).out = (a,a.name i) := by
      unfold name at *
      simp [intern,old]
    rw [id]
    exact ⟨ok,.refl _,Nat.le_succ _,Nat.pos_of_ne_zero old,rfl⟩

theorem intern_work (a : Book) (small : i < 2^h) : (a.intern i).work ≤ 2*h+3 := by
  have r := a.dict.key_cost small
  have w := a.dict.put_cost (a.size+1) small
  dsimp only [intern]
  split <;> dsimp only <;> omega

end Book
end Diameter
