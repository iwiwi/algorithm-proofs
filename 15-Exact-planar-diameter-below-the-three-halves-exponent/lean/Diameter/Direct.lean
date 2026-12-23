module

public import Diameter.Relax

@[expose] public section

/-!
# A shortest-path algorithm on explicit arc lists

Handle sizes need not be uniform. With a single arc per handle the
per-incidence cost apart from data access is constant. All arguments
about work include incidences at destinations, not just tails.
-/

namespace Diameter.Search

open Engine Bid Meter

variable {b : Block} {xs : List Bid} {n h m : Nat} {a : Jobs}
  {d : Nat → Int} {g : Network}

def endpoints (b : Block) := b.map Arc.src ++ b.map Arc.dst

theorem touch_iff {v : Nat} : Touch b v ↔ v ∈ endpoints b := by
  simp [Touch,endpoints,exists_or,and_or_left]

theorem restrict_length (nd : (xs.map Bid.dst).Nodup) (b : Block) :
    (restrict b xs).length ≤ 2*b.length := by
  have sub : (restrict b xs).map Bid.dst ⊆ endpoints b := by
    intro v m
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
    exact touch_iff.mp (inside.mp mx).2
  have := (restrict_unique nd b).length_le_of_subset sub
  simpa [endpoints,Nat.two_mul] using this

theorem solveFee_mono {m r k l : Nat} (a : m ≤ k) (b : r ≤ l) :
    solveFee m r ≤ solveFee k l :=
  Nat.add_le_add_left (Nat.mul_le_mul (by omega) a) _

def load (a : Array Block) : Network := fun j => (read a j).out

def direct (blocks : Array Block) : Signal Unit (List Bid) :=
  fun j _ xs x =>
    let b := read blocks j
    let r := solve b.out (x::xs)
    ⟨((),x::xs,r.out),r.work+2⟩

def directFee (m : Nat) := solveFee m (2*m)+2

variable {blocks : Array Block}

def directLaw (h n : Nat) (d : Nat → Int) (sm : ∀ j, j < 2^h → (load blocks j).length ≤ m) :
    Law (load blocks) n h d (direct blocks) (fun _ _ => True) (fun _ _ => 0) (directFee m) where
  current j xs _ t := t = restrict (load blocks j) xs
  start _ _ _ _ := rfl
  idle j _ x xs _ t no e := by rw [restrict_same no]; exact e
  step j hj x xs _ t yes hist e := by
    subst t
    have bound := sm j hj
    let b := load blocks j
    have hnd := hist.1.1
    obtain ⟨best,c⟩ := solve_spec b (restrict_unique hnd b)
    have k := solveFee_mono bound (Nat.le_trans (restrict_length hnd b) (Nat.mul_le_mul_left 2 bound))
    have eq : restrict b (x::xs) = x :: restrict b xs := restrict_more yes _
    have real := best.change (restrict_offer b (x::xs))
    change x :: restrict b xs = restrict b (x::xs) ∧
      Bid.Best (Offer b (x::xs)) (solve b (x :: restrict b xs)).out ∧
      (solve b (x :: restrict b xs)).work+2+0 ≤ directFee m+0
    rw [←eq]
    exact ⟨rfl,real,Nat.add_le_add_right (Nat.le_trans c k) _⟩

@[simp] theorem free {C : Type} [Inhabited C] (s : Trie C) (k : Nat) :
    wealth (fun _ _ => 0) s k = 0 := by
  induction k <;> simp_all [wealth]

def shortestPaths (blocks : Array Block) (a : Jobs) (n h : Nat) :=
  run (direct blocks) h a n .empty

theorem shortestPaths_spec
    (index : Indexed (load blocks) a h n)
    (sm : ∀ j, j < 2^h → (load blocks j).length ≤ m)
    (short : ∀ v, v ≤ n → Shortest (relation (load blocks)) n v (d v))
    (ends : ∀ j, ∀ e ∈ load blocks j, e.src ≤ n ∧ e.dst ≤ n)
    (nonneg : ∀ j, ∀ e ∈ load blocks j, 0 ≤ e.cost)
    (order : ∀ j, ∀ e ∈ load blocks j, e.cost = 0 → e.src ≤ e.dst) :
    let z := shortestPaths blocks a n h
    (z.out.labels.map Bid.dst).Perm (List.range (n+1)) ∧
    (∀ x ∈ z.out.labels, Shortest (relation (load blocks)) n x.dst x.cost) ∧
    z.work ≤ Law.charge a n h (directFee m) := by
  let L := directLaw h n d sm
  obtain ⟨done,perm,hit,w⟩ := L.run_spec (c:=.empty) index
    (from_distances short ends nonneg order) (fun _ _ => trivial)
  refine ⟨perm,?_,by simpa [shortestPaths] using w⟩
  intro x mem
  have b := perm.subset (List.mem_map.mpr ⟨x,mem,rfl⟩)
  rw [hit x mem]
  exact short _ (Nat.le_of_lt_succ (List.mem_range.mp b))

end Diameter.Search
