module

public import Interval.CompactStack

@[expose] public section

/-! A sparse stream of addressed run starts. The address is the
reversed binary spatial path encoded as a natural. -/
namespace Interval.Compact
open Direct Retention
open OrderedKeys (Tree Token)

abbrev Cell := Nat × (Nat × Option Out)
abbrev Rows := List Cell

def takeAt (k : Nat) (r : Rows) : Code :=
  r.filterMap (fun e => if k = e.1 then some e.2 else none)

def here (c : Code) : Rows := c.map (fun e => (0,e))
def liftRows (i : Nat) (r : Rows) : Rows := r.map (fun e => (2*e.1+i,e.2))

theorem takeHere (k : Nat) (c : Code) :
    takeAt k (here c) = if k = 0 then c else [] := by
  induction c with
  | nil => simp [takeAt,here]
  | cons a c ih =>
    by_cases h : k = 0 <;> simp [takeAt,here,h] at ih ⊢ <;> exact ih

theorem takeLift (k i : Nat) (r : Rows) :
    takeAt (2*k+i) (liftRows i r) = takeAt k r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    have e : 2*k+i = 2*a.1+i ↔ k = a.1 := by omega
    simp only [takeAt,liftRows,List.map_cons,List.filterMap_cons,e] at ih ⊢
    rw [ih]

theorem takeMiss (k i : Nat) (r : Rows) (no : ∀ n, k ≠ 2*n+i) :
    takeAt k (liftRows i r) = [] := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    simp [takeAt,liftRows,no] at ih ⊢

@[simp] theorem takeSum (k : Nat) (r s : Rows) :
    takeAt k (r++s) = takeAt k r ++ takeAt k s := List.filterMap_append

variable {τ : Domain}

def rows (X : Times τ) (z : Fence τ) : Tree τ → Book τ → Rows
  | .empty,_ => []
  | .node _ x l r,u =>
    here (exportPage X u.top ((bound z).val X)) ++
    liftRows 1 (rows X z l u.left) ++ liftRows 2 (rows X (some x) r u.right)

variable {X : Times τ} {z : Fence τ} {t : Tree τ} {u : Book τ} {s : IndexTree τ}

theorem rows_price (X : Times τ) (z : Fence τ) (t : Tree τ) (u : Book τ) (s : IndexTree τ) :
    (rows X z t u).length ≤ treePrice X z t u s := by
  induction t generalizing z u s with
  | empty => exact Nat.le_refl _
  | node m x l r il ir =>
    have left := il z u.left s.left
    have right := ir (some x) u.right s.right
    have one := room X ((bound z).val X) s.top (exportPage X u.top ((bound z).val X))
    simp only [rows,treePrice,here,liftRows,List.length_append,List.length_map]
    omega

theorem small_key (X : Times τ) (z : Fence τ) (t : Tree τ) (u : Book τ) :
    ∀ e ∈ rows X z t u, e.1+1 < 2^t.height := by
  induction t generalizing z u with
  | empty => simp [rows]
  | node m x l r il ir =>
    have a := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_max_left l.height r.height)
    have b := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_max_right l.height r.height)
    have := Nat.pow_pos (a := 2) (by decide) (n := l.height)
    intro e he
    rw [Tree.height,Nat.add_comm 1,Nat.pow_succ]
    rw [rows,List.mem_append,List.mem_append] at he
    rcases he with (h|h)|h
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
      dsimp; omega
    · obtain ⟨v,mem,rfl⟩ := List.mem_map.mp h
      have := il _ _ _ mem
      dsimp; omega
    · obtain ⟨v,mem,rfl⟩ := List.mem_map.mp h
      have := ir _ _ _ mem
      dsimp; omega

/-- A route is independent of the temporal prefix. Include the
external gaps. The predicate on jobs selects the reached region. -/
inductive Route (X : Times τ) :
    Fence τ → Tree τ → Nat → Nat → (Job τ.T → Bool) → Prop
  | top {z : _} (t : _) : Route X z t 0 ((bound z).val X) (fun _ => true)
  | left {z : _} {l : _} {r : _} {m : _} {x : _} {k : _} {b : _} {test : _} :
      Route X z l k b test → Route X z (.node m x l r) (2*k+1) b
        (fun j => test j && leftOf x j)
  | right {z : _} {l : _} {r : _} {m : _} {x : _} {k : _} {b : _} {test : _} :
      Route X (some x) r k b test → Route X z (.node m x l r) (2*k+2) b
        (fun j => test j && !leftOf x j)

variable {f : Fresh} {A : List Nat} {c k b a : Nat} {p : Pool τ.T}
  {test : Job τ.T → Bool}

theorem routed (reg : Direct.Region X z t p) (lay : Direct.Layer X z t p f u A c)
    (route : Route X z t k b test) (le : a ≤ b) :
    (read (takeAt k (rows X z t u)) a).or
      (packed (scan (image X ((older X f p).filter test)) a)) =
      packed (scan (image X (p.filter test)) a) := by
  induction route generalizing p f u A c with
  | @top z t =>
    have eq : takeAt 0 (rows X z t u) = exportPage X u.top ((bound z).val X) := by
      cases t with
      | empty => exact (leaf_blank reg lay).symm
      | node =>
        simp only [rows,takeSum,takeHere,ite_true,takeMiss 0 1 _ (by intro; omega),
          takeMiss 0 2 _ (by intro; omega),List.append_nil]
    have all (v : Pool τ.T) : v.filter (fun _ => true) = v := List.filter_eq_self.mpr (fun _ _ => rfl)
    rw [eq,all,all,image_base]
    exact overlay lay.here.data reg.sorted le
  | @left z l r m x k b test _ ih =>
    obtain ⟨_,L,R,cl,cr,left,right,_⟩ := lay
    have h := ih reg.left left le
    rw [← older_lower] at h
    simp only [lower,List.filter_filter] at h
    simp only [rows,takeSum,takeHere,ite_eq_right (by omega : 2*k+1 ≠ 0),
      takeLift,takeMiss (2*k+1) 2 _ (by intro; omega),List.nil_append,List.append_nil]
    exact h
  | @right z l r m x k b test _ ih =>
    obtain ⟨_,L,R,cl,cr,left,right,_⟩ := lay
    have h := ih reg.right right le
    rw [← older_upper] at h
    simp only [upper,List.filter_filter] at h
    simp only [rows,takeSum,takeHere,ite_eq_right (by omega : 2*k+2 ≠ 0),
      takeLift,takeMiss (2*k+2) 1 _ (by intro; omega),List.nil_append,List.append_nil]
    exact h

end Interval.Compact
