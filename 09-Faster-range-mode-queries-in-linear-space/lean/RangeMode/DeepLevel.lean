module

public import RangeMode.DeepRescue

@[expose] public section

namespace RangeMode.Deep
open Probe Packed Thin Digits

/-- Inactive lanes become zero in both tuples for the dictionary.
In the full comparison they become zero and one respectively. -/
def fill (s c : Nat) (x : Vec) : Vec := fun i => if marked s i then x i else c

def restr (s : Nat) (Y : Book) : Book := fun j => fill s 0 (Y j)

def prune (t s : Nat) (x y : Vec) :=
  maskWord t (fun i => marked s i && decide (x i = y i))

def dist (t s : Nat) (x y : Vec) := distance t (fill s 0 x) (fill s 0 y)

def leftSize (t w : Nat) := dictSize (addrBits t) + (compareSize t + w)
def rightSize (w : Nat) := 1+w

def levelLeft (l G t w s : Nat) (x : Vec) (Y : Book) :=
  append (dictSize (addrBits t))
    (nearTable l G t w (restr s Y) (fill s 0 x) (fun i => prune t s x (Y i)))
    (append (compareSize t) (compareTable t w) (rescueSide t w (fill s 0 x)))

def levelRight (G t w s : Nat) (Y : Book) (j : Nat) :=
  append 1 (fun _ => name G t (restr s Y) (fill s 0 (Y j)))
    (rescueSide t w (fill s 1 (Y j)))

def checkLevel (l t w : Nat) (a b : Mem) : Work Nat :=
  match nearRead l t a (b 0).toNat with
  | some z => ⟨z,256⟩
  | none =>
    let tab := view a (dictSize (addrBits t))
    ⟨rescue t w tab (view tab (compareSize t)) (view b 1),256+64*w⟩

theorem filled {t w c : Nat} {x : Vec} (hx : Bounded t w x)
    (hc : c < 2^w) (s : Nat) : Bounded t w (fill s c x) := by
  intro i hi; unfold fill; split
  · exact hx i hi
  · exact hc

theorem repr_prune {G j : Nat} (hj : j < G) (t s : Nat) (x : Vec) (Y : Book) :
    prune t s x (Y (name G t (restr s Y) (fill s 0 (Y j)))) = prune t s x (Y j) := by
  apply maskWord_congr
  intro i hi
  have he := name_spec hj t (restr s Y) i hi
  cases h : marked s i with
  | false => rfl
  | true =>
    change fill s 0 (Y (name G t (restr s Y) (fill s 0 (Y j)))) i = fill s 0 (Y j) i at he
    rw [fill,fill,ite_eq_left h,ite_eq_left h] at he
    rw [he]

theorem rescue_prune (t s : Nat) (x y : Vec) :
    equalWord t (fill s 0 x) (fill s 1 y) = prune t s x y := by
  apply maskWord_congr
  intro i _
  cases e : marked s i <;> simp [fill,e]

theorem level_spec {l G t w j : Nat} {x : Vec} {Y : Book} {a b : Mem}
    (hl : addrBits t ≤ l) (hg : G ≤ 2^l) (hw : 0 < w) (ht : w*(t/w) = t)
    (hj : j < G) (hx : Bounded t w x) (hy : Bounded t w (Y j)) (s : Nat)
    (ha : Agrees (leftSize t w) a (levelLeft l G t w s x Y))
    (hb : Agrees (rightSize w) b (levelRight G t w s Y j)) :
    let res := checkLevel l t w a b
    res.val = prune t s x (Y j) ∧
    res.time*t ≤ 256*t + (64*w*w)*dist t s x (Y j) := by
  have hp : 0 < 2^w := Nat.pow_pos (by decide)
  have h1 : 1 < 2^w := Nat.one_lt_pow (by omega) (by decide)
  have he := nearRead_spec hl hg hw (left_part ha) hj (filled hy hp s)
  have hid : (b 0).toNat = name G t (restr s Y) (fill s 0 (Y j)) := by
    rw [left_part hb 0 (by decide)]; rfl
  unfold checkLevel
  rw [hid]
  split
  · rename_i h
    dsimp only [restr] at he
    rw [h] at he
    exact ⟨he.trans (repr_prune hj _ _ _ _),Nat.le_add_right _ _⟩
  · rename_i h
    dsimp only [restr] at he
    rw [h] at he
    have hd : t < dist t s x (Y j)*w := (Nat.div_lt_iff_lt_mul hw).mp he
    have hv := rescue_spec ht (filled hx hp s) (filled hy h1 s)
      (left_part (right_part ha)) (right_part (right_part ha)) (right_part hb)
    refine ⟨hv.trans (rescue_prune _ _ _ _),?_⟩
    dsimp only
    rw [Nat.add_mul]
    apply Nat.add_le_add_left
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt hd)) (Nat.le_of_eq (by ac_rfl))

end RangeMode.Deep
