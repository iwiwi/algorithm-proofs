module

public import Diameter.TinyBlocks
public import Diameter.StrongTables

@[expose] public section

/-!
# Reading the zero arcs of the reversed tiny cliques
-/

namespace Diameter.Tiny

open Planar.QCircuit Meter Search

variable {V : Type} {G : Graph V} {xs : List (Data V)} {b : Labels V} {z t R k : Nat}

def oneZero (n : Nat) (e : Arc) : Meter (List (Fin n × Fin n)) :=
  if h : e.src < n ∧ e.dst < n ∧ e.cost = 0 then
    ⟨[(⟨e.src,h.1⟩,⟨e.dst,h.2.1⟩)],4⟩
  else ⟨[],4⟩

theorem oneZero_spec {n : Nat} (e : Arc) (x y : Fin n) :
    (x,y) ∈ (oneZero n e).out ↔ Arc.mk x.val y.val 0 = e := by
  obtain ⟨u,v,c⟩ := e
  rw [oneZero]
  dsimp only
  split
  · simp [Fin.ext_iff];omega
  rename_i h
  simp
  omega

def links (b : Labels V) (xs : List (Data V)) :=
  let es := gatherAll xs (block b.no)
  (gatherAll es.out (oneZero b.n)).add (es.work+3)

def linkFee (z t N : Nat) :=
  1+(3+blockFee z t+t*t)*N+3+(1+(3+4+1)*(t*t*N))

theorem links_cost (small : ∀ d ∈ xs, d.Size z t R) (b : Labels V) :
    (links b xs).work ≤ linkFee z t xs.length ∧
    (links b xs).out.length ≤ t*t*xs.length := by
  obtain ⟨a,l⟩ := gatherAll_cost (xs:=xs) (f:=block b.no)
    (fun d m => (block_cost _ (small d m)).1) (fun d m => (block_cost _ (small d m)).2)
  obtain ⟨c,w⟩ := gatherAll_cost (xs:=(gatherAll xs (block b.no)).out)
    (f:=oneZero b.n) (p:=4) (q:=1) (by intros;unfold oneZero;split <;> simp)
      (by intros;unfold oneZero;split <;> simp)
  rw [Nat.one_mul] at w
  exact ⟨Nat.add_le_add (Nat.add_le_add_right a _) (Nat.le_trans c
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ l) _)),Nat.le_trans w l⟩

theorem links_spec (a : World G xs) (pos : ∀ x y c, G x y c → 0 ≤ c)
    (i j : Fin b.n) :
    (i,j) ∈ (links b xs).out ↔
      ∃ x y, a.division.edge x y 0 ∧ i.val = b.no x ∧ j.val = b.no y := by
  have hit := congrFun (congrFun (congrFun (all_edges b.no a pos) i.val) j.val) 0
  rw [Search.relation,someBlock] at hit
  rw [links,add_out,gatherAll_mem]
  simp only [oneZero_spec]
  exact Iff.trans (by simp [gatherAll_mem]) (iff_of_eq hit)

def zeroLabel (b : Labels V) (xs : List (Data V)) :=
  Strong.label (Index.fin b.n) (links b xs).out

def component (b : Labels V) (xs : List (Data V)) : Meter (Nat × (V → Nat)) :=
  let v := links b xs
  let l := Strong.label (Index.fin b.n) v.out
  let no (x : V) := if h : b.no x < b.n then l.out.2 ⟨b.no x,h⟩ else 0
  ⟨(l.out.1,no),v.work+l.work+3⟩

def componentFee (z t N k : Nat) := linkFee z t N+Strong.fee (t*N) k (t*t*N)+3

theorem component_cost (small : ∀ d ∈ xs, d.Size z t R)
    (n : b.n ≤ t*xs.length) (cap : b.n ≤ 2^k) :
    (component b xs).work ≤ componentFee z t xs.length k := by
  obtain ⟨a,l⟩ := links_cost small b
  have q := (Strong.label_spec (Index.fin b.n) (links b xs).out cap).2
  refine Nat.add_le_add_right (Nat.add_le_add a (Nat.le_trans q ?_)) _
  unfold Strong.fee Strong.adjCost Scatter.fee Strong.twoFee
  repeat' first | exact Nat.le_refl _ | exact n | exact l |
    apply Nat.add_le_add | apply Nat.mul_le_mul

end Diameter.Tiny
