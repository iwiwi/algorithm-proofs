module

public import Diameter.TightScan
public import Diameter.Sort

@[expose] public section

namespace Diameter.Multiple

open Planar.QCircuit Climb

variable {V D : Type} {A : Layout V D} {w : D → Int} {order : D → Nat}
  {P : Paths A w order} {I : Instance V D} {K : V → Nat}
  {s x : V} {k : Nat} {price : Prices V} {e : Arc V D}

theorem test_spec (simple : Simple (A:=A) I) (ok : Accurate P I s k price) (u : e ∈ I.arcs) :
    (test price e).out ↔ Present I s e.tail ∧ P.dist s e.head = P.dist s e.tail+e.cost := by
  have hit := ok.defined e.head (.inr (simple.here _ u))
  by_cases h : Present I s e.tail
  · simp [test,ok.defined _ h,hit,h,eq_comm]
  simp [test,ok.absent _ h,h]

theorem chosen_min (simple : Simple (A:=A) I) (now : Preserves P s I)
    (ok : Accurate P I s k price) (m : x ∈ I.nodes) {out : Option (Arc V D)}
    (best : Best price order I.arcs x out) :
    ∃ e, out = some e ∧ e ∈ I.arcs ∧ Chosen P s x e := by
  obtain ⟨a,mem,p,c⟩ := now.reach _ m
  have eligible : OptionOf price I.arcs x a :=
    ⟨mem,c.here,(test_spec simple ok mem).mpr ⟨p,by rw [c.here]; exact c.tight⟩⟩
  obtain ⟨e,h,le⟩ := best.2 a eligible
  obtain ⟨u,head,t⟩ := best.1 e h
  have first := (now.good _ u).tied ((test_spec simple ok u).mp t).2
  rw [head,←c.final] at first
  have same := simple.only u mem (P.unique _ _ (Nat.le_antisymm le first))
  exact ⟨e,h,u,by rwa [same]⟩

def later (price : Prices V) (x y : V) :=
  let u := price x
  let v := price y
  Meter.mk (decide (v.out.getD 0 ≤ u.out.getD 0)) (u.work+v.work+2)

theorem sorted (ok : Accurate P I s k price) (simple : Simple (A:=A) I)
    (cap : I.nodes.length ≤ 2^k) :
    let z := Sort.sort (later price) k I.nodes
    Down P s I z.out ∧ z.out.Perm I.nodes ∧
    z.work ≤ 1+Sort.budget (4*k+10) k * I.nodes.length := by
  have cmp : Sort.Ordered (later price) (Earlier P s) I.nodes (4*k+10) := by
    refine ⟨fun _ _ _ _ => Int.le_total _ _,fun _ _ _ _ _ _ h g => Int.le_trans g h,?_⟩
    intro x a y b
    have := ok.time x
    have := ok.time y
    simp only [later,ok.defined _ (.inr a),ok.defined _ (.inr b),Option.getD_some,
      decide_eq_true_eq,Earlier]
    exact ⟨trivial,by omega⟩
  obtain ⟨p,d,b⟩ := Sort.sort_spec cmp cap
  exact ⟨⟨p.subset,p.nodup_iff.mpr simple.distinct,d,fun _ _ _ m _ => p.mem_iff.mpr m⟩,p,b⟩

structure Result (V D : Type) where
  list : List V
  parents : Parents V D
  prices : Prices V

structure Endpoint (P : Paths A w order) (I : Instance V D) (k : Nat)
    (s : V) (z : Result V D) : Prop where
  down : Down P s I z.list
  perm : z.list.Perm I.nodes
  parents : Matches P I k s z.parents
  price : Accurate P I s k z.prices

variable [Inhabited V] [Inhabited D]

def parent (K : V → Nat) (T : Selected V D) (x : V) :=
  let e := T.key (K x)
  Meter.mk (e.out.getD default) (e.work+1)

theorem parent_spec (key : Keys K k) (simple : Simple (A:=A) I) (now : Preserves P s I)
    (ok : Accurate P I s k price) :
    Matches P I k s (parent K (select K order price I.arcs).out) := by
  have a (x) (m : x ∈ I.nodes) :=
    chosen_min simple now ok m (select_best key order price I.arcs x)
  constructor
  · intro x m
    obtain ⟨e,h,c,_⟩ := a x m
    simp [parent,h,c]
  · intro x m
    obtain ⟨e,h,_,c⟩ := a x m
    simp [parent,h,c]
  intro x _
  have := (select K order price I.arcs).out.key_cost (key.size x)
  dsimp only [parent]
  omega

def endpoint (K : V → Nat) (order : D → Nat) (I : Instance V D) (s : V) (k : Nat) :
    Meter (Result V D) :=
  let d := distances K I s k
  let t := select K order d.out I.arcs
  let l := Sort.sort (later d.out) k I.nodes
  ⟨⟨l.out,parent K t.out,d.out⟩,d.work+t.work+l.work+2⟩

def searchFee (k : Nat) := 66*k+250+Sort.budget (4*k+10) k

theorem endpoint_spec (key : Keys K k) (simple : Simple (A:=A) I) (now : Preserves P s I)
    (room : I.arcs.length < 2^k) :
    let z := endpoint K order I s k
    Endpoint P I k s z.out ∧ z.work ≤ searchFee k*(I.arcs.length+1) := by
  obtain ⟨ok,fee⟩ := distances_spec key simple now room
  have small := simple.size now
  have more := select_cost (order:=order) key ok I.arcs
  obtain ⟨a,b,c⟩ := sorted ok simple (by omega)
  have := Nat.mul_le_mul_left (Sort.budget (4*k+10) k) small
  refine ⟨⟨a,b,parent_spec key simple now ok,ok⟩,?_⟩
  rw [Nat.mul_comm I.arcs.length] at more
  simp only [endpoint,searchFee,Nat.add_mul,Nat.mul_succ,Nat.mul_assoc] at more fee ⊢
  omega

end Diameter.Multiple
