module

public import Diameter.PrefixCount

@[expose] public section

/-!
# Realizing the cache transition at a handle

Retain the first absolute price, the relative list in reverse settlement
order, and its code. A new input only extends the list at the head.
No traversal is needed to recover the offset at a hit.
-/

namespace Diameter.Search.Memo

open Bid

structure Cursor where
  code : Nat
  bias : Int
  path : List Bid

instance : Inhabited Cursor := ⟨⟨0,0,[]⟩⟩

def base (c : Cursor) (x : Bid) := if c.path.isEmpty then x.cost else c.bias

def visit (b : Block) (s : Cache) (c : Cursor) (x : Bid) :
    Meter (Cache × Cursor × Option Bid) :=
  let a := base c x
  let u := shift (-a) x
  let z := learn b s c.code c.path u
  ⟨(z.out.1,⟨z.out.2.1,a,u::c.path⟩,z.out.2.2.map (shift a)),z.work+5⟩

structure Live (b : Block) (allowed : List (List Bid)) (xs : List Bid)
    (s : Cache) (c : Cursor) : Prop where
  sound : Sound b allowed s
  path : c.path = relative (restrict b xs)
  full : Complete s.book c.path
  code : number s.book c.path = c.code
  bias : restrict b xs ≠ [] → c.bias = firstPrice (restrict b xs)

variable {b : Block} {allowed : List (List Bid)} {xs : List Bid} {x : Bid}
  {s : Cache} {c : Cursor} {n w m K W : Nat} {d : Nat → Int}

theorem start (ok : Sound b allowed s) : Live b allowed [] s default :=
  ⟨ok,rfl,trivial,rfl,by simp [restrict]⟩

theorem idle (old : Live b allowed xs s c) (no : ¬Touch b x.dst) :
    Live b allowed (x::xs) s c := by
  exact ⟨old.sound,by rw [restrict_same no,old.path],old.full,old.code,
    by rw [restrict_same no]; exact old.bias⟩

theorem base_eq (old : Live b allowed xs s c) (yes : Touch b x.dst) :
    base c x = firstPrice (restrict b (x::xs)) := by
  rw [restrict_more yes,base,old.path]
  by_cases e : restrict b xs = []
  · rw [e]; rfl
  rw [first_keep _ _ e,old.bias e]
  simp [relative,e]

theorem more (old : Live b allowed xs s c) (yes : Touch b x.dst) :
    shift (-(base c x)) x :: c.path = relative (restrict b (x::xs)) := by
  rw [base_eq old yes,restrict_more yes,old.path]
  by_cases e : restrict b xs = []
  · rw [e]; rfl
  rw [relative,relative,first_keep _ _ e]
  rfl

theorem first_mem (xs : List Bid) (ne : xs ≠ []) :
    ∃ y ∈ xs, firstPrice xs = y.cost := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases e : xs = []
    · subst xs; exact ⟨x,by simp,rfl⟩
    obtain ⟨y,m,k⟩ := ih e
    exact ⟨y,List.mem_cons_of_mem _ m,(first_keep _ _ e).trans k⟩

def Room (n w K W : Nat) := K+1 < 2^w ∧ maxTuple (K+n) (W+W) < 2^w

theorem small (old : Live b allowed xs s c) (yes : Touch b x.dst)
    (hist : History d n (x::xs)) (prices : ∀ v, v ≤ n → (d v).natAbs ≤ W)
    (size : allowed.length ≤ K) (space : Room n w K W) :
    tag c.code (shift (-(base c x)) x) < 2^w := by
  have len := old.sound.count
  have id : c.code ≤ s.size := old.code ▸ number_le old.sound.book c.path
  obtain ⟨xn,xe⟩ := hist.1.2.2.1 x (by simp)
  have seen : restrict b (x::xs) ≠ [] := by rw [restrict_more yes]; simp
  obtain ⟨y,m,cost⟩ := first_mem _ seen
  obtain ⟨yn,ye⟩ := hist.1.2.2.1 y (inside.mp m).1
  have u := prices _ xn
  have v := prices _ yn
  apply Nat.lt_of_le_of_lt _ space.2
  apply tuple_le (by omega) (show x.dst ≤ K+n by omega)
  dsimp only [shift]
  rw [base_eq old yes,cost]
  omega

def missPrice (m : Nat) := solveFee m (2*m)

theorem visit_spec (old : Live b allowed xs s c) (yes : Touch b x.dst)
    (hist : History d n (x::xs)) (prices : ∀ v, v ≤ n → (d v).natAbs ≤ W)
    (size : allowed.length ≤ K) (space : Room n w K W)
    (bound : b.length ≤ m) (family : Allowed b n d allowed) :
    let z := visit b s c x
    Live b allowed (x::xs) z.out.1 z.out.2.1 ∧
    Bid.Best (Offer b (x::xs)) z.out.2.2 ∧
    z.work + funds (missPrice m) s ≤ overhead w+5 + funds (missPrice m) z.out.1 := by
  have path := more old yes
  have member := family _ hist
  rw [←path] at member
  have unique : ((shift (-(base c x)) x::c.path).map Bid.dst).Nodup := by
    rw [path,dst_relative]
    exact restrict_unique hist.1.1 _
  have cap : solveFee b.length (shift (-(base c x)) x::c.path).length ≤ missPrice m := by
    rw [path,relative,List.length_map]
    exact solveFee_mono bound (Nat.le_trans (restrict_length hist.1.1 b)
      (Nat.mul_le_mul_left 2 bound))
  have address := small old yes hist prices size space
  have r := learn_spec old.sound old.full old.code member unique cap
    (Nat.lt_of_le_of_lt (Nat.succ_le_succ size) space.1) address
  have t := r.best.translate (base c x)
  have u := t.change (q:=Offer b ((shift (-(base c x)) x::c.path).map (shift (base c x))))
    (fun z => (shift_offer _ _ _ z).symm)
  have restored : (shift (-(base c x)) x::c.path).map (shift (base c x)) =
      restrict b (x::xs) := by rw [path,base_eq old yes,restore]
  rw [restored] at u
  refine ⟨⟨r.safe,path,r.full,r.code,fun _ => base_eq old yes⟩,
    u.change (restrict_offer _ _),?_⟩
  have := r.price
  dsimp only [visit]
  omega

end Diameter.Search.Memo
