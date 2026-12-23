module

public import Diameter.Short.Views

@[expose] public section

/-!
# Compression and naming on one block

Charges for constructing an explicit comparison table are multiplied by
the number of realized profiles. The number of source occurrences pays
only for access to an implicit row and for binary searches.
-/

namespace Diameter.Tiny

open Meter Planar.QCircuit Names

variable {V : Type} {δ : V → V → Int} {G : Graph V} {xs : List (Data V)}
  {n B U R t z v k w : Nat} {b : Labels V} {site : Nat → V} {α : V → Nat → Int}

def compressBlock (I : Index V v) (b : Labels V) (xs : List (Data V)) (n _U _R : Nat)
    (α : V → Nat → Int) : Meter (Sheet V) :=
  let a := library b α n
  let e := Short.allViews I a.out n xs
  (Short.sheet I (Short.resolver a.out.rows n e.out) n).add
    (a.work+e.work+7)

def blockPrice (v k N w z t R _U B : Nat) :=
  libraryPrice (t*N) w B k + Short.viewsFee v w z t k N + 7 +
    Short.namingFee v w t (Short.groupsLimit t R) B B k

set_option maxRecDepth 6000 in
theorem blockGrow {K N : Nat} (le : K ≤ t*N) (l : n ≤ w) :
    libraryPrice K n B k + Short.viewsFee v n z t k N + 7 +
    Short.namingFee v n t (Short.groupsLimit t R) B B k ≤ blockPrice v k N w z t R U B := by
  have := depth_mono le
  have := depth_mono l
  unfold blockPrice libraryPrice fee plainCost perRep
    Short.viewsFee Short.assembleFee Short.setupFee Short.listRate Columns.bill
    Runs.bill Sort.budget Short.namingFee Short.sheetFee Short.visitFee Short.query
    Short.judgeFee Short.mismatchFee Short.checkFee Short.sumFee Short.rankFee
    Short.markFee Short.strokeFee perRep
  dsimp only
  extend_count

variable [Inhabited V]

theorem compressBlock_spec (I : Index V v) (room : v < 2^k)
    (A : World G xs) (metric : Realizes G δ) (pict : PlanarImage δ)
    (small : ∀ d ∈ xs, d.Size z t R)
    (rank : Ranked xs b) (short : b.n ≤ v) (num : b.n ≤ t*xs.length)
    (goals : ∀ i, i < n → terminal xs (site i)) (ne : 0 < n) (wide : n ≤ w)
    (lim : Counts (fun x i => δ x (site i)) n B)
    (width : ∀ x i, i < n → (δ x (site i) - δ x (site 0)).natAbs ≤ U)
    (exact : ∀ x, terminal xs x → ∀ i, i < n → α x i = δ x (site i)) :
    let r := compressBlock I b xs n U R α
    r.out.Right n (fun x i => δ x (site i)) ∧ r.out.count ≤ B ∧
      r.work ≤ blockPrice v k xs.length w z t R U B := by
  obtain ⟨ok,y⟩ := library_spec rank (Nat.lt_of_le_of_lt short room) ne lim width exact
  obtain ⟨express,u⟩ := Short.allViews_spec A metric pict ok goals ne small I (Nat.le_of_lt room)
  obtain ⟨right,number,price⟩ := Short.naming (I:=I) (f:=fun x i => δ x (site i))
    express ok.number ne room lim
  dsimp only [compressBlock,add_out,add_work]
  have start := Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add y u) 7) price
  have finish := blockGrow (v:=v) (k:=k) (B:=B) (z:=z) (R:=R) (U:=U) num wide
  exact ⟨right,number,Nat.le_trans start finish⟩

end Diameter.Tiny
