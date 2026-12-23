module

public import Diameter.Short.Judge

@[expose] public section

/-!
# All implicit rows for a single site block
-/

namespace Diameter.Short

open Meter Columns Tiny Planar.QCircuit

def groupsLimit (t R : Nat) := (t*Profiles.length R+1)^3

variable {V : Type} {δ : V → V → Int}
  {G : Graph V} {xs : List (Data V)} {d : Data V}
  {a : Tiny.Library V} {n B U R t z v k : Nat} {site : Nat → V} {x : V}

def makeView (a : Tiny.Library V) (d : Data V) (p : Ports) (ps : List Part)
    (x : V) : Meter (V × View) :=
  let l := locals d x
  let q := raw a.rows p l.out 0
  ⟨(x,⟨p,l.out,ps,q.out⟩),l.work+q.work+5⟩

def assemble (a : Tiny.Library V) (n : Nat) (d : Data V) : Meter (List (V × View)) :=
  let p := codes a d
  let ps := organize a.rows p n
  (batch d.points (makeView a d p ps.out)).add (12*p.size+ps.work+4)

def viewFee (z t : Nat) := 1+(8+12*z+3)*t+evalFee t+5

def assembleFee (n z t : Nat) :=
  12*t+setupFee t n+4+(1+(2+viewFee z t)*z)

def selectView (ys : List (V × View)) : View :=
  match ys with
  | [] => default
  | y::_ => y.2

def allViews (I : Index V v) (a : Tiny.Library V) (n : Nat) (xs : List (Data V)) :
    Meter (V → View) :=
  let r := gatherAll xs (assemble a n)
  let t := Scatter.build I Prod.fst r.out
  ⟨selectView ∘ t.out,r.work+t.work+2⟩

def viewsFee (v n z t k N : Nat) :=
  1+(3+assembleFee n z t+z)*N+Scatter.fee v k (z*N)+2

variable [Inhabited V] (A : World G xs)
  (metric : Realizes G δ) (pict : PlanarImage δ)
  (ok : Stored xs a n B U (fun x i => δ x (site i)))
  (small : d.Size z t R) (goals : ∀ i, i < n → terminal xs (site i))
  (ne : 0 < n)
include A metric pict ok goals ne

include small in
theorem view_spec (m : d ∈ xs) (p : x ∈ d.points) :
    let q := codes a d
    let r := makeView a d q (organize a.rows q n).out x
    Describes a.rows r.out.2 (fun i => δ x (site i)) n t (groupsLimit t R) ∧
      r.work ≤ viewFee z t := by
  have e := (A.valid d m).nonempty x p
  have model := modeled m ok e
  have len : (codes a d).size ≤ t := by rw [code_size];exact small.ports
  have count := pict.count model (A.metric metric) (close A m small a e)
    (reps_spec a.rows (codes a d) n).1
  have bound : ((codes a d).size*Profiles.length R+1)^3 ≤ groupsLimit t R := by
    unfold groupsLimit
    extend_count
  have l : (locals d x).work ≤ 1+(8+12*z+3)*t :=
    Nat.le_trans (array_work (xs:=d.ports) (fun y _ => small.read x y))
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ small.ports) _)
  have val (i) (hi : i < n) :
      (raw a.rows (codes a d) (locals d x).out i).out = δ x (site i) := by
    have c := first_exit (A.metric metric) model (piece A m a p goals) hi
    dsimp only [raw]
    omega
  exact ⟨⟨model.good,len,val 0 ne,(organize_spec (Nat.le_trans count bound)).1,val⟩,
    Nat.add_le_add_right (Nat.add_le_add l (raw_work model.good len _ _)) _⟩

include small in
theorem assemble_spec (m : d ∈ xs) :
    let r := assemble a n d
    (∀ y ∈ r.out, Describes a.rows y.2 (fun i => δ y.1 (site i)) n t (groupsLimit t R)) ∧
    (∀ x ∈ d.points, ∃ o, (x,o) ∈ r.out) ∧
    r.out.length ≤ z ∧ r.work ≤ assembleFee n z t := by
  have q := fun x p => view_spec A metric pict ok small goals ne m (x:=x) p
  let g := makeView a d (codes a d) (organize a.rows (codes a d) n).out
  refine ⟨?_,?_,?_,?_⟩
  · intro y h
    obtain ⟨x,p,rfl⟩ := (batch_mem g).mp h
    exact (q x p).1
  · intro x p
    exact ⟨(g x).out.2,(batch_mem g).mpr ⟨x,p,rfl⟩⟩
  · exact Nat.le_trans (Nat.le_of_eq (batch_length g)) small.points
  have l : (codes a d).size ≤ t := by rw [code_size];exact small.ports
  have bill : setupFee (codes a d).size n ≤ setupFee t n := by
    unfold setupFee Columns.bill Runs.bill Sort.budget
    extend_count
  have cost := (organize_spec (Nat.le_refl (reps a.rows (codes a d) n).out.length)).2
  exact Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul_left _ l) (Nat.le_trans cost bill)) _)
    (Nat.le_trans (batch_cost (f:=g) (fun x p => (q x p).2))
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ small.points) _))

theorem allViews_spec (small : ∀ d ∈ xs, d.Size z t R) (I : Index V v) (cap : v ≤ 2^k) :
    let r := allViews I a n xs
    (∀ x, Describes a.rows (r.out x) (fun i => δ x (site i)) n t (groupsLimit t R)) ∧
      r.work ≤ viewsFee v n z t k xs.length := by
  let g := assemble a n
  let ys := (gatherAll xs g).out
  let u := (Scatter.build I Prod.fst ys).out
  have q := fun d m => assemble_spec A metric pict ok (small d m) goals ne m
  constructor
  · intro x
    obtain ⟨d,m,p⟩ := A.cover x
    obtain ⟨w,h⟩ := (q d m).2.1 _ p
    have occur : (x,w) ∈ u x :=
      Scatter.mem.mpr ⟨(gatherAll_mem g).mpr ⟨_,m,h⟩,rfl⟩
    have find : (x,selectView (u x)) ∈ u x := by
      suffices ∀ y ∈ u x, y.1 = x by
        cases eq : u x with
        | nil => rw [eq] at occur;contradiction
        | cons a l =>
          have e := this a (by rw [eq];exact List.mem_cons_self)
          rw [←e]
          exact List.mem_cons_self
      exact fun _ h => (Scatter.mem.mp h).2
    obtain ⟨e,j,r⟩ := (gatherAll_mem g).mp (Scatter.mem.mp find).1
    exact (q _ j).1 _ r
  obtain ⟨c,l⟩ := gatherAll_cost (f:=g) (fun d m => (q d m).2.2.2)
    (fun d m => (q d m).2.2.1)
  have u : Scatter.fee v k ys.length ≤ Scatter.fee v k (z*xs.length) := by
    unfold Scatter.fee
    change ys.length ≤ _ at l
    extend_count
  exact Nat.add_le_add_right (Nat.add_le_add c
    (Nat.le_trans (Scatter.cost cap I Prod.fst ys) u)) _

end Diameter.Short
