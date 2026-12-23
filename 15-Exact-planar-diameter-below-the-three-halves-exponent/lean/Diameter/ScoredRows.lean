module

public import Diameter.AnchorSort

@[expose] public section

/-!
# Preparing an index for a subset of a sorted array of targets

Every rank is global within this array. An option prepares exactly
its own subset, retaining the ranks and sharing all string roots.
-/

namespace Diameter.Envelope

open Meter

structure SheetRows where
  count : Nat
  root : Nat → Rope
  names : Nat → Array Code
  bonus : Reward Nat
  pad : Int

namespace SheetRows

variable {s : Shared} {B : Book} {D : Array Dictionary} {p : Patterns}
  {r : SheetRows} {v : Nat → Nat → Int} {g : Nat → Int} {names : Nat} {js : List Nat}

def row (r : SheetRows) (g : Nat → Int) (j : Nat) : Row :=
  ⟨j,(r.bonus.value j (g j)+r.pad).toNat,r.bonus.label j,r.root j,g j,r.names j⟩

def rows (r : SheetRows) (g : Nat → Int) (js : List Nat) := js.map (r.row g)

def values (s : Shared) (r : SheetRows) (j k : Nat) := (r.root j).val 0 s.height (s.base+k)

def trial (r : SheetRows) (v : Nat → Nat → Int) (g : Nat → Int) (want : Nat) (t : Int) : Trial :=
  ⟨r.count,g,fun j => (r.bonus.atLabel want).value j (g j) - g j,v,t,r.pad⟩

structure Base (s : Shared) (B : Book) (D : Array Dictionary) (p : Patterns)
    (r : SheetRows) (v : Nat → Nat → Int) : Prop where
  count : r.count ≤ 2^s.rankBits
  root : ∀ j, j < r.count → Rope.Ok B s.height (r.root j)
  codes : ∀ j, j < r.count → ∀ b, p.allowed b →
    Coded D b p (read (r.names j) b.id).out (values s r j)
  eq : ∀ j, j < r.count → ∀ y, y < s.width → values s r j y = v j y

structure Usable (s : Shared) (r : SheetRows) (v : Nat → Nat → Int)
    (js : List Nat) (g : Nat → Int) : Prop where
  sub : js.Sublist (List.range r.count)
  key : ∀ j ∈ js, 0 ≤ r.bonus.value j (g j)+r.pad ∧ r.bonus.value j (g j)+r.pad < ((2^s.keyBits : Nat) : Int)
  label : ∀ j ∈ js, r.bonus.label j < 2^s.keyBits
  step : ∀ j ∈ js, ∀ k ∈ js, j < k →
    Step (fun j y => v j y - g j) s.width j k

variable (a : Base s B D p r v) (q : Usable s r v js g)

theorem Usable.lt (q : Usable s r v js g) {j} (m : j ∈ js) : j < r.count :=
  List.mem_range.mp (q.sub.subset m)

theorem Usable.value (q : Usable s r v js g) {j} (m : j ∈ js) :
    ((r.row g j).key : Int) = r.bonus.value j (g j)+r.pad :=
  Int.toNat_of_nonneg (q.key j m).1

include a

theorem Base.scaled {j} (h : j < r.count) {y} (l : y < s.width) (g : Nat → Int) :
    s.f (r.row g j) y = v j y - g j :=
  congrArg (fun t => t - g j) (a.eq j h y l)

include q

theorem layout : Shared.Layout s B D p (r.rows g js) where
  size := by
    have e := q.sub.length_le
    rw [List.length_range] at e
    simpa only [rows,List.length_map] using Nat.le_trans e a.count
  rank := by
    intro x h
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp h
    exact ⟨Nat.zero_le _,Nat.lt_of_lt_of_le (q.lt m) (Nat.le_trans a.count (Nat.le_add_left ..))⟩
  key := by
    intro x h
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp h
    refine ⟨Nat.zero_le _,?_⟩
    change (r.row g j).key < 0+2^s.keyBits
    rw [Nat.zero_add,←Int.ofNat_lt,q.value m]
    exact (q.key _ m).2
  label := by
    intro x h
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp h
    exact q.label j m
  ord := by
    rw [rows,List.pairwise_map]
    have ord : js.Pairwise (· < ·) := List.pairwise_lt_range.sublist q.sub
    apply ord.imp_of_mem
    intro i j hi hj ij y z yz top
    rw [a.scaled (q.lt hi) (Nat.lt_trans yz top),a.scaled (q.lt hj) (Nat.lt_trans yz top),
        a.scaled (q.lt hi) top,a.scaled (q.lt hj) top]
    exact q.step _ hi _ hj ij _ _ yz top
  root := by
    intro x h
    obtain ⟨_,m,rfl⟩ := List.mem_map.mp h
    exact a.root _ (q.lt m)
  codes := by
    intro x h
    obtain ⟨_,m,rfl⟩ := List.mem_map.mp h
    exact a.codes _ (q.lt m)

def make (s : Shared) (r : SheetRows) (g : Nat → Int) (js : List Nat) :=
  (s.prepare (r.rows g js)).add (1+20*js.length)

theorem work (data : Shared.Tables s B D p names) :
    (make s r g js).work ≤ 3+(20+s.buildRate names)*js.length := by
  have w := Shared.prepare_cost data (layout a q)
  simp only [rows,List.length_map] at w
  rw [make,Meter.add_work,rows,Nat.add_mul]
  omega

theorem serves (want : Nat) (t : Int) {l h : Nat} (lo : l ≤ h) (hi : h ≤ r.count)
    {g' : Nat → Int} {δ : Int} (eq : ∀ j, l ≤ j → j < h → j ∈ js ∧ g' j = g j + δ) :
    Slice.Serves s B D p (r.trial v g' want t)
      ⟨l,(make s r g js).out,δ,r.bonus.gain δ,want,r.bonus.penalty⟩ h (r.rows g js) where
  prepared := rfl
  valid := layout a q
  limits := ⟨lo,hi⟩
  ranks j l h := ⟨_,List.mem_map.mpr ⟨j,(eq j l h).1,rfl⟩,rfl⟩
  key := by
    intro x hx l₁ h₁
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp hx
    change ((r.row g j).key : Int) + r.bonus.gain δ - r.bonus.discount want j =
      g' j + ((r.bonus.atLabel want).value j (g' j) - g' j) + r.pad
    rw [Reward.at_value,q.value m,(eq j l₁ h₁).2,Int.add_comm (g j) δ,Reward.add]
    omega
  values := by
    intro x hx l₁ h₁ y hy
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp hx
    change s.f (r.row g j) y = v j y-g' j+δ
    rw [a.scaled (q.lt m) hy,(eq j l₁ h₁).2]
    omega

end SheetRows
end Diameter.Envelope
