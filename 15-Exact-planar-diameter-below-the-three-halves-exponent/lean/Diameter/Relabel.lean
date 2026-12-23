module

public import Diameter.Flat
public import Diameter.Positions
public import Diameter.Filter

@[expose] public section

namespace Diameter.Multiple

open Planar.QCircuit Climb Meter Positions

variable {V D : Type} {A : Layout V D} {w : D → Int} {order : D → Nat}
  {P : Paths A w order} {I : Instance V D} {K : V → Nat}
  {s x y : V} {e : Arc V D} {b : Search.Arc} {R : Positions.Table} {k i j : Nat}

def localArc (K : V → Nat) (R : Positions.Table) (e : Arc V D) :
    Meter (Option Search.Arc) :=
  let u := find K R e.tail
  let v := find K R e.head
  ⟨match u.out,v.out with
    | some i,some j => some ⟨i,j,e.cost⟩
    | _,_ => none,u.work+v.work+2⟩

def project (K : V → Nat) (R : Positions.Table) (I : Instance V D) :=
  gather (localArc K R) I.arcs

theorem project_fee (key : Keys K k) (R : Positions.Table) (I : Instance V D) :
    (project K R I).work ≤ 1+I.arcs.length*(2*k+6) := by
  apply gather_cost (k:=2*k+4)
  intro a _
  have := find_cost key R a.tail
  have := find_cost key R a.head
  simp only [localArc]
  omega

theorem localArc_spec : (localArc K R e).out = some b ↔
    (find K R e.tail).out = some b.src ∧ (find K R e.head).out = some b.dst ∧
      b.cost = e.cost := by
  cases b
  cases ht : (find K R e.tail).out <;> cases hv : (find K R e.head).out <;>
    simp [localArc,ht,hv,eq_comm]

def vertex (I : Instance V D) (s : V) (i : Nat) := (I.nodes++[s])[i]?.getD s

def potential (P : Paths A w order) (I : Instance V D) (s : V) (i : Nat) :=
  P.dist s (vertex I s i)

theorem ranked (key : Keys K k) (simple : Simple (A:=A) I) (now : Preserves P s I) :
    Ranks K (build K 0 (I.nodes++[s])).out (I.nodes++[s]) := by
  apply built key
  exact List.nodup_append.mpr ⟨simple.distinct,by simp,fun _ m _ t eq =>
    now.apart (by rw [←List.mem_singleton.mp t,←eq]; exact m)⟩

theorem vertex_in (s : V) (h : i < I.nodes.length) : vertex I s i ∈ I.nodes := by
  rw [vertex,List.getElem?_append_left h,List.getElem?_eq_getElem h]
  exact List.getElem_mem _

theorem local_exact (r : Ranks K R (I.nodes++[s])) (now : Preserves P s I) :
    Search.Flat.Exact (project K R I).out I.nodes.length (potential P I s) := by
  have atEnd : vertex I s I.nodes.length = s := by
    rw [vertex,List.getElem?_concat_length]; rfl
  constructor
  · rw [potential,atEnd,P.real.self]
  · intro i hi
    obtain ⟨e,_,_,c⟩ := now.reach _ (vertex_in s hi)
    have lo := (P.real s e.tail).1.nonnegative (by
      rintro _ _ _ ⟨d,_,_,rfl⟩; exact Int.le_of_lt (P.pos d))
    have := c.tight
    have := c.pos
    unfold potential
    omega
  · intro b u
    obtain ⟨e,_,h⟩ := gather_mem.mp u
    obtain ⟨l,t,_⟩ := localArc_spec.mp h
    have := r.lt l
    have := r.lt t
    simp only [List.length_append,List.length_singleton] at *
    omega
  · intro b u
    obtain ⟨e,m,h⟩ := gather_mem.mp u
    obtain ⟨l,t,c⟩ := localArc_spec.mp h
    rw [potential,potential,vertex,vertex,r.inv l s,r.inv t s,c]
    exact (now.good _ m).lower
  intro i hi
  obtain ⟨e,m,u,c⟩ := now.reach _ (vertex_in s hi)
  obtain ⟨j,t⟩ := (r.exists (x:=e.tail)).mpr (by simpa [Present,or_comm] using u)
  have head : (find K R e.head).out = some i := by
    rw [c.here]
    exact r.at_index (by simp; omega) s
  refine ⟨⟨j,i,e.cost⟩,gather_mem.mpr ⟨e,m,localArc_spec.mpr ⟨t,head,rfl⟩⟩,rfl,?_,?_⟩
  · have := c.tight
    have := c.pos
    change P.dist s (vertex I s j) < P.dist s (vertex I s i)
    rw [show vertex I s j = e.tail from r.inv t s]
    omega
  change P.dist s (vertex I s i) = P.dist s (vertex I s j)+e.cost
  rw [show vertex I s j = e.tail from r.inv t s]
  exact c.tight

end Diameter.Multiple
