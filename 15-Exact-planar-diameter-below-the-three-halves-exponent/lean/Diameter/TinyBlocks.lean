module

public import Diameter.Terminals

@[expose] public section

/-!
# One handle per padded tiny piece

The graph is used backwards. A pair from i to j in a handle is
priced by the local distance from j to i.
-/

namespace Diameter.Tiny

open Planar.QCircuit Planar.Credit Meter Search

variable {V : Type} {G : Graph V} {d : Data V} {z t R n : Nat}
  {xs : List (Data V)} (label : V → Nat)

def pair (d : Data V) (x y : V) : Meter Arc :=
  let v := d.get y x
  ⟨⟨label x,label y,v.out⟩,v.work+5⟩

def block (d : Data V) : Meter Block :=
  gatherAll d.ports (fun x => batch d.ports (pair label d x))

def blocks (xs : List (Data V)) := array xs (block label)

theorem inBlock (d : Data V) (e : Arc) :
    e ∈ (block label d).out ↔
    ∃ x ∈ d.ports, ∃ y ∈ d.ports, Arc.mk (label x) (label y) (d.value y x) = e := by
  simp only [block,gatherAll_mem,batch_mem,pair,Data.value]

def blockFee (z t : Nat) := 1+(3+(1+(2+(8+12*z+5))*t)+t)*t

theorem block_cost (h : d.Size z t R) :
    (block label d).work ≤ blockFee z t ∧ (block label d).out.length ≤ t*t := by
  have a (x : V) : (batch d.ports (pair label d x)).work ≤
      1+(2+(8+12*z+5))*t :=
    Nat.le_trans (batch_cost (f:=pair label d x)
      (fun y _ => Nat.add_le_add_right (h.read y x) 5))
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ h.ports) _)
  have l (x : V) : (batch d.ports (pair label d x)).out.length ≤ t := by
    rw [batch_length];exact h.ports
  obtain ⟨c,r⟩ := gatherAll_cost (xs:=d.ports) (fun x _ => a x) (fun x _ => l x)
  exact ⟨Nat.le_trans c (Nat.add_le_add_left (Nat.mul_le_mul_left _ h.ports) _),
    Nat.le_trans r (Nat.mul_le_mul_left _ h.ports)⟩

theorem blocks_size : (blocks label xs).out.size = xs.length := by simp [blocks,array]

theorem fromBlock {j : Nat} (lt : j < xs.length) :
    load (blocks label xs).out j = (block label xs[j]).out := Names.lookup lt

theorem someBlock (e : Arc) :
    (∃ j, e ∈ load (blocks label xs).out j) ↔ ∃ d ∈ xs, e ∈ (block label d).out := by
  constructor
  · rintro ⟨j,h⟩
    by_cases m : j < xs.length
    · rw [fromBlock _ m] at h
      exact ⟨_,List.getElem_mem m,h⟩
    rw [SeedArray.outside (by rw [blocks_size];omega)] at h
    contradiction
  rintro ⟨y,t,m⟩
  obtain ⟨j,b,rfl⟩ := List.mem_iff_getElem.mp t
  exact ⟨j,by rw [fromBlock _ b]; exact m⟩

theorem arc_bound (limited : ∀ d ∈ xs, d.Size z t R) :
    Incidence.arcs (blocks label xs).out.toList ≤ t*t*xs.length := by
  induction xs with
  | nil => simp [blocks,array,Incidence.arcs]
  | cons d ds ih =>
    have a := (block_cost label (limited d (List.mem_cons_self ..))).2
    have e := ih (fun _ m => limited _ (List.mem_cons_of_mem _ m))
    have q : (blocks label (d::ds)).out.toList =
        (block label d).out::(blocks label ds).out.toList := by simp [blocks,array]
    rw [q,Incidence.arcs,List.length_cons,Nat.mul_succ,Nat.add_comm (t*t*_)]
    exact Nat.add_le_add a e

variable {a : World G xs} (q : Diameter.Quotient a.division n)

theorem all_edges (a : World G xs) (pos : ∀ x y c, G x y c → 0 ≤ c) :
    Search.relation (load (blocks label xs).out) =
      fun u v w => ∃ x y, a.division.edge x y w ∧ u = label x ∧ v = label y := by
  funext i j c
  apply propext
  rw [Search.relation,someBlock]
  constructor
  · rintro ⟨d,m,l⟩
    obtain ⟨x,s,y,t,e⟩ := (inBlock _ _ _).mp l
    cases e
    have w := a.valid _ m
    exact ⟨x,y,⟨⟨_,m,s⟩,⟨_,m,t⟩,⟨d,m⟩,
      (w.price y (w.support y t) x (w.support x s)).rev⟩,rfl,rfl⟩
  rintro ⟨x,y,⟨px,py,⟨d,m⟩,h⟩,rfl,rfl⟩
  have l : Shortest d.graph y x c := h.rev
  rcases Data.either l.1 with ⟨rfl,rfl⟩|⟨v,w⟩
  · obtain ⟨e,b,t⟩ := px
    have k := a.valid _ b
    exact ⟨e,b,(inBlock ..).mpr ⟨_,t,_,t,by rw [Data.loop k pos (k.support _ t)]⟩⟩
  have hit := a.valid _ m
  have eq := (hit.price y v x w).agree l
  exact ⟨d,m,(inBlock ..).mpr
    ⟨x,a.sides m w px,y,a.sides m v py,by rw [eq]⟩⟩

theorem blocks_graph (pos : ∀ x y c, G x y c → 0 ≤ c) :
    Search.relation (load (blocks q.label xs).out) = q.fixed :=
  all_edges q.label a pos

end Diameter.Tiny
