module
public import Two.Frontier.Names
public import Two.Frontier.GroveCost

@[expose] public section
namespace Two.Label

/-- Capacity doubles every other level. The address space doubles at
every level, leaving room for future insertions between any two keys. -/
def capacity (h : Nat) := (if h%2=0 then 4 else 6)*2^(h/2)
def span (h : Nat) : Int := 4*2^h
def excess (h n : Nat) := 4*n-3*capacity h

theorem ratio (h : Nat) :
    4*capacity h ≤ 3*capacity (h+1) ∧ 2*capacity (h+1) ≤ 3*capacity h := by
  have a := Nat.mod_add_div h 2
  have b := Nat.mod_add_div (h+1) 2
  have j := Nat.mod_lt h (by decide : 0<2)
  have k := Nat.mod_lt (h+1) (by decide : 0<2)
  by_cases y : h%2=0
  · rw [capacity,capacity,ite_eq_left y,ite_eq_right (show (h+1)%2≠0 by omega),
      show (h+1)/2=h/2 by omega]
    omega
  rw [capacity,capacity,ite_eq_right y,ite_eq_left (show (h+1)%2=0 by omega),
    show (h+1)/2=h/2+1 by omega,Nat.pow_succ]
  omega

theorem balanced {h n : Nat} (u : n≤capacity (h+1)) :
    4*((n+1)/2) ≤ 3*capacity h := by
  have v := (ratio h).2
  have p : capacity (h+1)%2=0 := by
    unfold capacity
    split <;> omega
  omega

theorem cap_bound (h : Nat) : capacity h ≤ 6*2^h :=
  Nat.mul_le_mul (by split <;> decide) (Nat.pow_le_pow_right (by decide) (Nat.div_le_self ..))

theorem span_add (h : Nat) : span (h+1)=span h+span h := by
  simp only [span,Int.pow_succ,←Int.mul_assoc]; omega

theorem span_pos (h : Nat) : 0<span h := Int.mul_pos (by decide) (twoPos _)

def Rising (l : List Ticket) := l.Pairwise (fun x y => x.key < y.key)
def apart (l r : List Ticket) := ∀ x ∈ l, ∀ y ∈ r, x.key < y.key

theorem rising_cat {l r : List Ticket} :
    Rising (l++r) ↔ Rising l ∧ Rising r ∧ apart l r := List.pairwise_append

/-- Leaves hold sorted lists of up to four tickets. -/
inductive Shelf where
  | tray (l : List Ticket)
  | fork (a b : Shelf)

namespace Shelf

def height : Shelf → Nat
  | tray _ => 0
  | fork a _ => height a+1

def items : Shelf → List Ticket
  | tray l => l
  | fork a b => items a ++ items b

def count (s : Shelf) := s.items.length
def room (s : Shelf) := capacity s.height
def debt (s : Shelf) := excess s.height s.count
def reserve : Shelf → Nat
  | tray l => (tray l).debt
  | fork a b => (fork a b).debt+reserve a+reserve b

def Good : Shelf → Prop
  | tray l => Small l ∧ Rising l ∧ l.length ≤ 4
  | fork a b => Good a ∧ Good b ∧ a.height=b.height ∧ apart a.items b.items ∧
      (fork a b).count ≤ (fork a b).room

def balance : Nat → List Ticket → Shelf
  | 0,l => tray l
  | h+1,l =>
    let n := l.length/2
    fork (balance h (l.take n)) (balance h (l.drop n))

variable {s a b : Shelf} {l : List Ticket}

theorem Good.small (h : s.Good) : Small s.items := by
  induction s with
  | tray => rw [Good] at h; exact h.1
  | fork a b x y =>
    rw [Good] at h
    intro t m
    rw [items,List.mem_append] at m
    exact m.elim (x h.1 t) (y h.2.1 t)

theorem Good.order (h : s.Good) : Rising s.items := by
  induction s with
  | tray => rw [Good] at h; exact h.2.1
  | fork a b x y =>
    rw [Good] at h
    exact rising_cat.mpr ⟨x h.1,y h.2.1,h.2.2.2.1⟩

theorem Good.limit (h : s.Good) : s.count≤s.room := by
  cases s with
  | tray => rw [Good] at h; simpa [count,items,room,height,capacity] using h.2.2
  | fork => rw [Good] at h; exact h.2.2.2.2

theorem owes (s : Shelf) : s.debt≤s.reserve := by
  cases s <;> rw [reserve] <;> omega

theorem balanced_items (h : Nat) (l : List Ticket) : (balance h l).items=l := by
  induction h generalizing l with
  | zero => rfl
  | succ h ih =>
    simp only [balance,items,ih,List.take_append_drop]

theorem balanced_height (h : Nat) (l : List Ticket) : (balance h l).height=h := by
  induction h generalizing l <;> simp only [balance, height, *]

theorem balanced_count (h : Nat) (l : List Ticket) : (balance h l).count=l.length := by
  rw [count,balanced_items]

theorem balanced_good {h : Nat} (u : l.length ≤ capacity h) (v : Small l) (w : Rising l) :
    (balance h l).Good ∧ (balance h l).reserve=excess h l.length := by
  induction h generalizing l with
  | zero =>
    simp [capacity] at u
    exact ⟨⟨v,w,u⟩,rfl⟩
  | succ h ih =>
    let n := l.length/2
    have p : l.take n ++ l.drop n=l := List.take_append_drop _ _
    have m := rising_cat.mp (show Rising (l.take n ++ l.drop n) by rwa [p])
    have r := balanced u
    have rt : 4*(l.take n).length ≤ 3*capacity h := by rw [List.length_take]; unfold n; omega
    have rd : 4*(l.drop n).length ≤ 3*capacity h := by rw [List.length_drop]; unfold n; omega
    obtain ⟨x,hx⟩ := ih (l:=l.take n) (by omega)
      (fun _ t => v _ ((List.take_sublist ..).subset t)) m.1
    obtain ⟨y,hy⟩ := ih (l:=l.drop n) (by omega)
      (fun _ t => v _ ((List.drop_sublist ..).subset t)) m.2.1
    rw [balance]
    change Good (fork (balance h (l.take n)) (balance h (l.drop n))) ∧
      (fork (balance h (l.take n)) (balance h (l.drop n))).reserve=_
    rw [Good,reserve,hx,hy]
    simp only [x,y,height,balanced_height,balanced_items,debt,room,count,items,p,m.2.2,u,
      excess, true_and, and_true]
    omega

/-- The labels in a leaf have offsets one through four. -/
def lay (z : Int) : List Ticket → Data
  | [] => []
  | t::l => ⟨z+1,t⟩::lay (z+1) l

def data (z : Int) : Shelf → Data
  | tray l => lay z l
  | fork a b => data z a ++ data (z+span a.height) b

theorem lay_tags (z : Int) (l : List Ticket) : tags (lay z l)=l := by
  unfold tags
  induction l generalizing z <;> simp [lay, *]

theorem data_tags (z : Int) (s : Shelf) : tags (data z s)=s.items := by
  induction s generalizing z <;> simp [data,items,lay_tags, *]

theorem lay_bounds {z : Int} {a : Row} (m : a ∈ lay z l) :
    z<a.pos ∧ a.pos≤z+l.length := by
  induction l generalizing z with
  | nil => contradiction
  | cons t l ih =>
    rw [lay,List.mem_cons] at m
    rw [List.length_cons]
    rcases m with rfl|m
    · simp; omega
    · have := ih m; omega

theorem data_bounds {z : Int} {a : Row} (h : s.Good) (m : a ∈ data z s) :
    z<a.pos ∧ a.pos≤z+span s.height := by
  induction s generalizing z with
  | tray l =>
    rw [data] at m
    have := lay_bounds m
    rw [Good] at h
    simp [height,span]; omega
  | fork a b x y =>
    rw [Good] at h
    rw [data,List.mem_append] at m
    rw [height,span_add]
    have k := span_pos a.height
    rcases m with m|m
    · have := x h.1 m; omega
    · have e := y h.2.1 m; rw [← h.2.2.1] at e; omega

theorem lay_inc (z : Int) (l : List Ticket) : Increasing (lay z l) := by
  induction l generalizing z with
  | nil => exact .nil
  | cons t l ih =>
    rw [lay,Increasing,List.pairwise_cons]
    exact ⟨fun _ m => (lay_bounds m).1,ih _⟩

theorem Good.inc (h : s.Good) (z : Int) : Increasing (data z s) := by
  induction s generalizing z with
  | tray => exact lay_inc ..
  | fork a b x y =>
    rw [Good] at h
    rw [data,Increasing,List.pairwise_append]
    exact ⟨x h.1 _,y h.2.1 _,fun _ m _ n =>
      Int.lt_of_le_of_lt (data_bounds h.1 m).2 (data_bounds h.2.1 n).1⟩

theorem inc_order {d : Data} (h : Increasing d) (k : Rising (tags d)) :
    ∀ a ∈ d, ∀ b ∈ d, a.pos < b.pos ↔ a.key < b.key := by
  induction d with
  | nil => simp
  | cons t d ih =>
    rw [Increasing,List.pairwise_cons] at h
    rw [Rising,tags,List.map_cons,List.pairwise_cons] at k
    intro a m b n
    rw [List.mem_cons] at m n
    rcases m with rfl|m <;> rcases n with rfl|n
    · exact iff_of_false (Int.lt_irrefl _) (irrefl _)
    · exact iff_of_true (h.1 _ n) (k.1 _ (List.mem_map_of_mem n))
    · exact iff_of_false (Int.not_lt.mpr (Int.le_of_lt (h.1 _ m)))
        (fun e => irrefl _ (lt_trans e (k.1 _ (List.mem_map_of_mem m))))
    · exact ih h.2 k.2 a m b n

theorem Good.aligned {P : Int} (h : s.Good) (v : span s.height<P) :
    Aligned P (data 0 s) := by
  refine ⟨fun a m => ?_,inc_order (h.inc _) (by rw [data_tags]; exact h.order)⟩
  have := data_bounds h m
  omega

end Shelf
end Two.Label
