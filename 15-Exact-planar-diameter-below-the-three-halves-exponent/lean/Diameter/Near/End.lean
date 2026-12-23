module

public import Diameter.Near.Layer

@[expose] public section

/-!
# The final division suffices to answer all incident-pair queries
-/

namespace Diameter.Near

open Planar.QCircuit Planar.Credit Meter

open Analysis Opening Carve
variable {X Y F : Type} {G : Layout X Y} {v : Patch G} {face : Y → F}
  {B n h f k z t R N W M L : Nat} {o : Origin G} {δ : o.Point → o.Point → Int}
  {ht : X → Nat} {xs ds : List (Tiny.Data o.Point)} {g : Layer G}

variable (S : G.Sphere face n h f) (tri : G.Tri) (ok : G.Loopless) (start : Y)
  (I : Index o.Point N) (env : Environment B k W n h f N)
  [DecidableEq o.Point] [Inhabited o.Point]

def lastOnly (op : space n h f k) (gs : List (Layer G)) : Meter (Answers o.Point) :=
  match gs with
  | [] => ⟨[],1⟩
  | _::ls => match ls.getLast? with
    | none => ⟨[],2⟩
    | some last => (Wide.gather last (group S I op)).add (8*ls.length+25)

/-- Only parents at the last ordinary scale and their small children
are needed. Construct these two divisions directly on the padded map. -/
def duo (B : Nat) := [B^sizeExp low, B^tiny]

theorem shorter (B W : Nat) : (duo B).length ≤ (sizes B W).length := by
  rw [sizes_length]
  rw [duo,List.length_cons,List.length_singleton]
  scale_cases B W <;> decide

def rows :=
  let x := Start.hierarchy G S.vertices S.darts start (legalMap S tri ok)
    (duo B) (separator k) k env.scratch
  let z := lastOnly S I (thin_clear env.space env.size W).opening x.out.2
  z.add (x.work+5)

variable {root : Patch G} {gs : List (Layer G)}
    (faith : o.Exact) (metric : Realizes o.original δ) (grade : Graded o M ht)
include faith metric grade

theorem last_spec (full : ∀ x, root.inside x) (kept : ∀ i, root.kept i)
    (no : root.p.holes = 0)
    (q : Chain root (separator k) (allowance h (separator k)) k h 0 [root] (duo B) gs) :
    let z := lastOnly S I (thin_clear env.space env.size W).opening gs
    Complete δ z.out (neighbors o.original) ∧ Power B (expense z) (lastBudget+20) := by
  obtain ⟨g,ms,last,rfl,_,_,chain⟩ := form (rs:=[])
    (r:=target B low) (z:=B^tiny) q
  have len : ms.length = 0 := by
    have e := chain.length
    simp only [List.length_append,List.length_singleton,List.length_nil] at e
    omega
  have live' : height k+(0+1)*height k ≤ separator k := by
    have l := live B W k
    rw [sizes_length] at l
    scale_cases B W <;> simp only [high,low,Nat.reduceSub,Nat.reduceAdd] at l <;> omega
  have sep := separator_rank env.space.toBase
  have fam := chain.final
  obtain ⟨_,_,fin⟩ := price_list (i:=0) (o:=o) env.space env.weight S env.size sep no
    (by rw [Nat.add_zero]; exact firstFloor B W) live' chain
  have pad : h+h < 2^k := by have := env.scratch; omega
  have a := Tiny.world S faith pad full kept fam
  obtain ⟨c,t⟩ := level_spec env.space S env.size I env.capacity
    (thin_clear env.space env.size W).opening sep fin no env.num a faith metric grade kept fam
  simp only [lastOnly,List.getLast?_concat,add_out,expense_add]
  refine ⟨c,?_⟩
  have small : Power B (ms++[last]).length 1 := Power.cap (by
    rw [List.length_append,List.length_singleton,len];exact Nat.le_trans (by decide) env.space.big)
  power_setup env.space.toBase
  closed_cost

theorem finish_spec (x : Meter (Patch G × List (Layer G)))
    (q : Chain x.out.1 (separator k) (allowance h (separator k)) k h 0 [x.out.1] (duo B) x.out.2)
    (full : ∀ i, x.out.1.inside i) (kept : ∀ i, x.out.1.kept i) (no : x.out.1.p.holes = 0)
    (p : Power B x.work (E+4000)) :
    let z := lastOnly S I (thin_clear env.space env.size W).opening x.out.2
    let w := z.add (x.work+5)
    Complete δ w.out (neighbors o.original) ∧ Power B (expense w) (lastBudget+50) := by
  obtain ⟨a,t⟩ := last_spec S I env faith metric grade full kept no q
  refine ⟨a,?_⟩
  rw [expense_add]
  power_setup env.space.toBase
  closed_cost

theorem rows_spec (large : B^E ≤ h) :
    let w := rows S tri ok start I env
    Complete δ w.out (neighbors o.original) ∧ Power B (expense w) (lastBudget+50) := by
  let x := Start.hierarchy G S.vertices S.darts start (legalMap S tri ok)
    (duo B) (separator k) k env.scratch
  have legal : Decreases (separator k) h (duo B) := by
    refine ⟨Nat.le_trans (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide) env.space.two)
      (by decide : sizeExp low ≤ E)) large,suitable env.space.toBase (by decide : 7 ≤ low),?_⟩
    exact legal_tail env.space.toBase 0
  have a := Nat.mul_le_mul_right (height k) (shorter B W)
  have good := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ a) (live B W k)
  obtain ⟨q,full,kept,no,c⟩ := Start.hierarchy_spec (I:=S.vertices) (J:=S.darts)
    (d:=start) (p:=legalMap S tri ok) (room:=env.scratch) legal good
  apply finish_spec S I env faith metric grade x q full kept no
  apply Power.down (hierarchy_price (W:=W) env.space.toBase env.size).1
  exact Nat.le_trans c (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (shorter B W)) _) _) _)

end Diameter.Near
