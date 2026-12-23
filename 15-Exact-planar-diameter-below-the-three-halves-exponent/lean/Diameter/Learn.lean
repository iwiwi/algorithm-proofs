module

public import Diameter.Memo

@[expose] public section

/-!
# One cached relaxation

The replacement path looks up a single transition. A new number incurs
the direct scan plus one dictionary update. Hits incur only dictionary
accesses. The difference of the two bank values pays for the scan.
-/

namespace Diameter.Search.Memo

open Bid Meter

def learn (l : Block) (s : Cache) (i : Nat) (xs : List Bid) (x : Bid) :
    Meter (Cache × Nat × Option Bid) :=
  let r := s.book.intern (tag i x)
  let j := r.out.2
  if j ≤ s.size then
    let a := s.answers.key j
    ⟨(⟨r.out.1,s.answers⟩,j,a.out),r.work+a.work+2⟩
  else
    let a := solve l (x::xs)
    let z := s.answers.put j a.out
    ⟨(⟨r.out.1,z.out⟩,j,a.out),r.work+a.work+z.work+2⟩

def funds (cost : Nat) (s : Cache) := cost*s.size

def overhead (w : Nat) := 3*w+6

variable {l : Block} {allowed : List (List Bid)} {s : Cache} {i w c : Nat}
  {xs : List Bid} {x : Bid}

theorem intern_cases (a : Book) (j : Nat) :
    let q := a.intern j
    q.out.2 ≤ a.size → q.out.1.size = a.size := by
  dsimp only [Book.intern]
  split <;> simp

structure Transition (l : Block) (allowed : List (List Bid)) (s : Cache) (w c : Nat)
    (xs : List Bid) (z : Meter (Cache × Nat × Option Bid)) : Prop where
  safe : Sound l allowed z.out.1
  full : Complete z.out.1.book xs
  code : number z.out.1.book xs = z.out.2.1
  best : Bid.Best (Offer l xs) z.out.2.2
  price : z.work + funds c s ≤ overhead w + funds c z.out.1

theorem learn_spec (ok : Sound l allowed s) (prefixOK : Complete s.book xs)
    (prev : number s.book xs = i) (allow : x::xs ∈ allowed)
    (unique : ((x::xs).map Bid.dst).Nodup)
    (cap : solveFee l.length (x::xs).length ≤ c)
    (room : allowed.length+1 < 2^w) (small : tag i x < 2^w) :
    Transition l allowed s w c (x::xs) (learn l s i xs x) := by
  let r := s.book.intern (tag i x)
  have b : Book.Result s.book (tag i x) r.out := Book.intern_ok ok.book _
  have bound := ok.count
  obtain ⟨more,old⟩ := complete_extend b.extendsBook prefixOK
  have num : number r.out.1 (x::xs) = r.out.2 := by rw [number,old,prev,b.names]
  have yes : Complete r.out.1 (x::xs) := ⟨more,num ▸ b.positive⟩
  have id : r.out.2 ≤ r.out.1.size := b.names ▸ b.sound.range _
  have lim : r.out.1.size ≤ s.size+1 := b.limit
  have address : r.out.2 < 2^w := by omega
  have work : r.work ≤ 2*w+3 := Book.intern_work s.book small
  rw [learn]
  dsimp only
  split
  next hit =>
    have same : r.out.1.size = s.size := intern_cases _ _ hit
    have safe := ok.retain b.sound b.extendsBook same
    have bid := safe.read yes (by rw [num]; exact b.positive)
    rw [num] at bid
    have use := s.answers.key_cost address
    refine ⟨safe,yes,num,bid,?_⟩
    change r.work+(s.answers.key r.out.2).work+2+funds c s ≤ overhead w + c*r.out.1.size
    rw [same,funds,overhead]
    omega
  next miss =>
    change ¬r.out.2 ≤ s.size at miss
    have same : r.out.1.size = s.size+1 := by omega
    have key : r.out.2 = r.out.1.size := by omega
    obtain ⟨bid,scan⟩ := solve_spec l unique
    have safe := ok.grow b.sound b.extendsBook same key allow yes num bid
    have use := s.answers.put_cost (solve l (x::xs)).out address
    refine ⟨safe,yes,num,bid,?_⟩
    change r.work+(solve l (x::xs)).work+
      (s.answers.put r.out.2 (solve l (x::xs)).out).work+2+funds c s ≤
      overhead w + c*r.out.1.size
    rw [same,Nat.mul_succ,funds,overhead]
    omega

end Diameter.Search.Memo
