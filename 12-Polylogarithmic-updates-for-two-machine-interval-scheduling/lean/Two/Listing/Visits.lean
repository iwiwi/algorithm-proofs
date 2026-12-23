module
public import Two.Listing.Prune

@[expose] public section
namespace Two.Output

open Label

/-- Every expanded node will produce at least one occurrence. -/
def expanded (a : Acc) : Rope → Nat
  | .page _ => 0
  | .two l r =>
    if a.awake (l.items++r.items) then
      1+expanded a l+expanded (a.feed l.items) r else 0
  | .three l m r =>
    if a.awake (l.items++m.items++r.items) then
      1+expanded a l+expanded (a.feed l.items) m+expanded ((a.feed l.items).feed m.items) r
    else 0

theorem combine {d h w u y : Nat} (p : 0<y) (e : w≤u+min d h*y) :
    1+w ≤ (if d≤h then 1 else 0)+u + min d (h+1)*y := by
  split
  next g =>
    rw [Nat.min_eq_left g] at e
    rw [Nat.min_eq_left (by omega)]
    omega
  next g =>
    rw [Nat.min_eq_right (by omega)] at e
    rw [Nat.min_eq_right (by omega),Nat.succ_mul]
    omega

theorem expansions (d : Nat) {s : Rope} (lv : s.Level) (a : Acc) :
    expanded a s ≤ upper d s + min d s.rank * ((a.feed s.items).out.length-a.out.length) := by
  unfold Rope.Level at *
  induction s generalizing a with
  | page => rw [expanded]; omega
  | two l r ih jh =>
    rw [Rope.Good] at lv
    rw [expanded,upper,Rope.items,Rope.rank]
    split
    next hit =>
      have u := ih lv.2.1 a
      have v := jh lv.2.2 (a.feed l.items)
      rw [←lv.1] at v
      rw [Nat.add_assoc 1,Nat.add_assoc (if d ≤ l.rank then 1 else 0)]
      apply combine (Nat.sub_pos_of_lt (Acc.hit hit))
      let x := (a.feed l.items).out.length
      let z := ((a.feed l.items).feed r.items).out.length
      have y := a.gain l.items
      have h := (a.feed l.items).gain r.items
      have t : z - a.out.length = (x-a.out.length)+(z-x) := by unfold x z; omega
      rw [Acc.append,t,Nat.mul_add]
      unfold x z
      omega
    · omega
  | three l m r ih jh kh =>
    rw [Rope.Good] at lv
    rw [expanded,upper,Rope.items,Rope.rank]
    split
    next hit =>
      have u := ih lv.2.2.1 a
      have v := jh lv.2.2.2.1 (a.feed l.items)
      have w := kh lv.2.2.2.2 ((a.feed l.items).feed m.items)
      rw [←lv.1] at v
      rw [←lv.2.1] at w
      rw [Nat.add_assoc 1,Nat.add_assoc 1,Nat.add_assoc (if d ≤ l.rank then 1 else 0),
        Nat.add_assoc (if d ≤ l.rank then 1 else 0)]
      apply combine (Nat.sub_pos_of_lt (Acc.hit hit))
      let x := (a.feed l.items).out.length
      let y := ((a.feed l.items).feed m.items).out.length
      let z := (((a.feed l.items).feed m.items).feed r.items).out.length
      have p := a.gain l.items
      have q := (a.feed l.items).gain m.items
      have g := ((a.feed l.items).feed m.items).gain r.items
      have t : z - a.out.length = (x-a.out.length)+(y-x)+(z-y) := by unfold x y z; omega
      rw [Acc.append,Acc.append,t,Nat.mul_add,Nat.mul_add]
      unfold x y z
      omega
    · omega

/-- Up to three new stack entries for each expansion. -/
def visits (a : Acc) (s : Rope) := 1+3*expanded a s

theorem visits_bound (s : Rope) (v : Safe s) {n : Nat} (e : s.items.length=3*n) :
    visits Acc.start s + 1 ≤ 12 * listingSize n (Acc.start.feed s.items).out.length := by
  let a := (Acc.start.feed s.items).out.length
  let d := (n/(a+1)).log2+1
  have lv : s.Level := by
    rcases v with g|rfl
    · exact Rope.Good.level g
    trivial
  have u := expansions d lv Acc.start
  have b : Acc.start.out.length=0 := rfl
  rw [b,Nat.sub_zero] at u
  have t := Nat.le_trans u (Nat.add_le_add (coarse s v e a)
    (Nat.mul_le_mul_right a (Nat.min_le_left d s.rank)))
  change expanded Acc.start s ≤ 3*(a+1) + d*a at t
  rw [Nat.mul_comm d] at t
  have m : a + 1 ≤ 1+a*d := listing_min n a
  change 1+3*expanded Acc.start s + 1 ≤ 12 * (1+a*d)
  omega

def finish (a : Acc) : List Rope → Acc
  | [] => a
  | s::ss => finish (a.feed s.items) ss

def remaining (a : Acc) : List Rope → Nat
  | [] => 1
  | s::ss => visits a s + remaining (a.feed s.items) ss

end Two.Output
