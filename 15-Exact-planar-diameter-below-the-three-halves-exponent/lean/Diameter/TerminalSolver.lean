module

public import Diameter.SeedRequests
public import Diameter.PlanarImage

@[expose] public section

/-!
# The complete terminal-search stage given local distance blocks

Construct the only incidence index, prepare each short seed list,
then run the cache through the whole list of requests. The graph
for this stage is G in the intended search direction. No global
distance data is supplied to the algorithm.
-/

namespace Diameter.Search.SeedArray

open Engine Planar.QCircuit Planar.Credit

def solveAll (a : Array Block) (n h : Nat) (high : Int) (xs : List Request) :
    Meter (List (List Bid)) :=
  let r := Incidence.make n (skeleton a n)
  let s := buildAll a n high r.out xs
  let z := Memo.execute a.size n h s.out
  ⟨z.out.results,4+a.size+4*n+r.work+s.work+z.work⟩

def perQuery (n h w k b : Nat) :=
  1+5*(n+1)+Law.notifyFee h (Memo.fee w)*(k*b+2*n)+2

def fullBill (n h w k m R L b e t : Nat) :=
  5+b+4*n+Incidence.budget n h (b+n) (e+n) + buildFee n h b L t +
  perQuery n h w k b*t + b*(Memo.missPrice m*Memo.maxEntries m k R)

variable {V I D F : Type} {A : Layout V D} {face : D → F} {v H' f : Nat}
  {G : Graph V} {H : I → Graph V} {z : Division G H}
  {n h k m R L W w : Nat} {a : Array Block} {jobs : Jobs}
  {high : Int} {xs : List Request} {ys : List (List Bid)}
  {Q : Diameter.Quotient z n} {δ : V → V → Int} {goal : Nat → V}

inductive Correct (Q : Diameter.Quotient z n) (δ : V → V → Int) (goal : Nat → V) :
    List Request → List (List Bid) → Prop
  | nil : Correct Q δ goal [] []
  | cons {x y xs ys} : (y.map Bid.dst).Perm (List.range (n+1)) →
      (∀ u, z.port u → ∃ p ∈ y, p.dst = Q.label u ∧ p.cost-1 = δ (goal x.id) u) →
      Correct Q δ goal xs ys → Correct Q δ goal (x::xs) (y::ys)

theorem convert (dist : Realizes G δ)
    (res : Memo.Answers n (Memo.distances Q δ (fun q => goal q.goal))
      (buildAll a n high jobs xs).out ys) : Correct Q δ goal xs ys := by
  rw [makeList] at res
  induction xs generalizing ys with
  | nil => cases res; exact .nil
  | cons q qs ih =>
    rw [List.map_cons] at res
    cases res with
    | cons h r => exact .cons h.1 (fun _ p => Memo.answer h dist p) (ih r)

theorem solveAll_spec
    (pict : PlanarImage δ) (dist : Realizes G δ)
    (pos : ∀ x y a, G x y a → 0 ≤ a)
    (bound : ∀ x y, (δ x y).natAbs ≤ W)
    (good : Common Q a k m R) (seeds : ∀ q ∈ xs, Lists Q (goal q.id) q.start)
    (seedCount : ∀ q ∈ xs, q.start.length ≤ L) (high : Int) (above : (W : Int) < high)
    (top : n < 2^h) (space : a.size+n ≤ 2^h)
    (room : Memo.Room n w (Memo.maxEntries m k R) (W+1)) :
    let r := solveAll a n h high xs
    Correct Q δ goal xs r.out ∧
    r.work ≤ fullBill n h w k m R L a.size (Incidence.arcs a.toList) xs.length := by
  have cap : (skeleton a n).size ≤ 2^h := by rw [skeleton,extend_size]; exact space
  let index := Incidence.make n (skeleton a n)
  obtain ⟨indexed,_,buildCost⟩ := Incidence.make_spec top cap (valid good.valid _)
  have se := listed good indexed dist pos (high:=high)
    (fun x y => by have := bound x y; omega) seeds
  obtain ⟨res,work⟩ := Memo.planar_batch pict.S pict.metric pict.draw
    (pict.batch (se.data dist pos bound)) room
  have init := all_work top (fun q m => (seeds q m).bound) seedCount a high index.out
  let inputs := buildAll a n high index.out xs
  have trial : total (Memo.expense n h w) inputs.out ≤ perQuery n h w k a.size*xs.length := by
    have c := charge indexed good.sparse w
    have len : inputs.out.length = xs.length := by simp [inputs]
    rw [←len]
    apply total_bound
    intro q m
    rw [show inputs.out = _ from makeList a n high index.out xs] at m
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp m
    exact Nat.add_le_add_right c _
  have t : index.work ≤ Incidence.budget n h (a.size+n) (Incidence.arcs a.toList+n) := by
    simpa only [index,skeleton,extend_size,size] using buildCost
  refine ⟨convert dist res,?_⟩
  dsimp only [solveAll,fullBill,index,inputs] at work trial init t ⊢
  omega

end Diameter.Search.SeedArray
