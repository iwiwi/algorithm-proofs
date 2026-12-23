module

public import Diameter.RowPlan

@[expose] public section

namespace Diameter.RowPlan

open Planar.QCircuit Planar.Credit Cycles Probe Rope

variable {V : Type} {n k b M N : Nat} {I : Index V n} {a : Data V}
  {order : List V} {dist : V → Int} {f : V → Fin b → Int}

/-- Process the tail before the head. Every nonroot has its parent in
the tail. Persistent roots remove the need for explicit inverse edits. -/
def visit (I : Index V n) (a : Data V) (b k : Nat) : List V → Meter (State V)
  | [] =>
    let z := zero Book.empty k
    ⟨⟨z.out.1,z.out.2,.empty⟩,z.work+3⟩
  | x::xs =>
    let r := visit I a b k xs
    let u := source I r.out a x
    let v := applyEdits k r.out.book u.out (duplicate b (a.update x))
    let z := r.out.tab.put (code I x) v.out.2
    ⟨⟨v.out.1,r.out.zero,z.out⟩,
      r.work+u.work+v.work+z.work+5*(a.update x).length+6⟩

def budget (a : Data V) (k M N : Nat) (xs : List V) :=
  baseFee k M N + stepFee k*xs.length + perEdit k M N*count a xs

theorem visit_spec (lim : n ≤ 2^k) (I : Index V n) (valid : Valid a order f dist M N)
    (xs : List V) (sorted : xs.Pairwise (fun x y => dist y ≤ dist x)) (nd : xs.Nodup)
    (closed : Closed a xs) (room : count a xs ≤ N) :
    let z := visit I a b k xs
    Stable I z.out f k a xs ∧ z.work ≤ budget a k M N xs := by
  induction xs with
  | nil =>
    obtain ⟨v,mem⟩ := zero_ok Book.initial k
    have eq : Book.empty.size = 0 := rfl
    have q := zero_work Book.initial (h:=k) (cap:=cap k N)
      (by unfold cap capacity;rw [eq];omega) (maxValue M N)
    constructor
    · refine ⟨v.sound,v.good,fun i => zero_val ..,by simp,by simp,?_⟩
      simp only [cap,capacity,count,total,Nat.mul_zero,Nat.add_zero]
      simpa [eq,visit] using mem
    simpa [visit,budget,baseFee,count,total] using Nat.add_le_add_right q 3
  | cons x xs ih =>
    obtain ⟨top,sorted⟩ := List.pairwise_cons.mp sorted
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp nd
    have len : count a (x::xs) = (a.update x).length+count a xs := rfl
    have prior (u) (m : u ∈ x::xs) (y) (e : a.fromNode u = some y) : y ∈ xs := by
      rcases List.mem_cons.mp (closed u m y e) with rfl|q
      · have l := valid.pred _ _ e
        rcases List.mem_cons.mp m with rfl|w
        · omega
        exact (Int.not_lt.mpr (top _ w) l).elim
      exact q
    obtain ⟨st,c⟩ := ih sorted nd (fun u m => prior u (.tail _ m)) (by omega)
    let r := visit I a b k xs
    let u := source I r.out a x
    let v := applyEdits k r.out.book u.out (duplicate b (a.update x))
    have time := (previous_val st (prior x (.head _)) lim).2.2
    obtain ⟨ver,size,eval,w⟩ := apply_spec valid x k st (prior x (.head _)) lim room
    let z := r.out.tab.put (code I x) v.out.2
    let s := (visit I a b k (x::xs)).out
    have eq (y : V) : read I s y = if code I y = code I x then v.out.2 else read I r.out y :=
      Trie.key_put _ _ _ _
    have kept (y : V) (m : y ∈ xs) : read I s y = read I r.out y := by
      have ne : code I y ≠ code I x := fun e => absent (I.inj (Fin.ext e) ▸ m)
      rw [eq,ite_eq_right ne]
    constructor
    · refine ⟨ver.sound,st.empty.extend ver.extendsBook,st.zeros,?_,?_,size⟩
      · intro y m
        rcases List.mem_cons.mp m with h|h
        · rw [h,eq,ite_eq_left rfl];exact ver.good
        rw [kept y h];exact (st.ok _ h).extend ver.extendsBook
      intro y m i lt
      rcases List.mem_cons.mp m with h|h
      · rw [h,eq,ite_eq_left rfl];exact eval i lt
      rw [kept y h];exact st.eq _ h i lt
    have step : u.work+v.work+z.work+5*(a.update x).length+6 ≤
        stepFee k+perEdit k M N*(a.update x).length := by
      have tc : u.work ≤ k+2 := time
      have te : v.work ≤ 3+Probe.rate (cap k N) (maxValue M N) k*2*(a.update x).length := w
      have tz : z.work ≤ k+1 := Trie.put_cost _ _ ((codes I lim).size x)
      rw [stepFee,perEdit,Nat.add_mul]
      omega
    change r.work+u.work+v.work+z.work+5*(a.update x).length+6 ≤ _
    change r.work ≤ budget a k M N xs at c
    unfold budget at c ⊢
    rw [List.length_cons,Nat.mul_succ,len,Nat.mul_add]
    omega

def solve (I : Index V n) (a : Data V) (order : List V) (b k : Nat) :
    Meter (Book × (V → Rope)) :=
  let r := visit I a b k order.reverse
  let s := Slots.store I (fun x => r.out.tab.key (code I x))
  ⟨(r.out.book,Slots.atKey I s.out),r.work+s.work+2*order.length+3⟩

def fee (n k M N : Nat) :=
  baseFee k M N+stepFee k*n+perEdit k M N*N+(2+(k+1+4)*n)+2*n+3

structure Rows (B : Book) (z : V → Rope) (f : V → Fin b → Int) (k : Nat) : Prop where
  sound : B.Sound
  ok : ∀ x, Ok B k (z x)
  eq : ∀ x i, i < 2^k → (z x).val 0 k i = doubled b (f x) i

theorem spec (I : Index V n) (lim : n ≤ 2^k) (valid : Valid a order f dist M N)
    (perm : order.Perm I.list) :
    let z := solve I a order b k
    Rows z.out.1 z.out.2 f k ∧ z.out.1.size ≤ cap k N ∧ z.work ≤ fee n k M N := by
  have full (x) : x ∈ order.reverse := List.mem_reverse.mpr (perm.mem_iff.mpr (I.all x))
  have r : count a order.reverse ≤ N := by
    unfold count;rw [total_perm (List.reverse_perm order)];exact valid.size
  have s := visit_spec lim I valid order.reverse (List.pairwise_reverse.mpr valid.sorted)
    ((List.reverse_perm order).nodup_iff.mpr valid.nodup) (fun _ _ _ _ => full _) r
  let t := visit I a b k order.reverse
  have slots := Slots.cost I (g:=fun x => t.out.tab.key (code I x))
    (fun x => Trie.key_cost _ ((codes I lim).size x))
  have len := perm.length_eq.trans I.length
  refine ⟨⟨s.1.sound,?_,?_⟩,Nat.le_trans s.1.size (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ r)) _),?_⟩
  · intro x;dsimp only [solve];rw [Slots.load];exact s.1.ok _ (full x)
  · intro x i h;dsimp only [solve];rw [Slots.load];exact s.1.eq _ (full x) i h
  have time : t.work ≤ baseFee k M N+stepFee k*n+perEdit k M N*N := by
    apply Nat.le_trans s.2
    rw [budget,List.length_reverse,len]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ r) _
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add time slots)
    (Nat.le_of_eq (congrArg (2*·) len))) _

end Diameter.RowPlan
