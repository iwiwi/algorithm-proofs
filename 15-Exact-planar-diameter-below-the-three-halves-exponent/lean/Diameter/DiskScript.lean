module

public import Diameter.SeedRows

@[expose] public section

namespace Diameter.Opening.Panel

open Planar.QCircuit Planar.Credit RowPlan SignalForest Probe Rope

variable {X Y F : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {n h f k P W : Nat} {r : Gallery u face n} {p : u.p.F} {o : Origin G}
  {H : X → Nat} (l : Panel r o p k)
  {v : Plan (r.V p) (r.D p)} {q : r.V p → Int} {z : r.D p → List Edit}

def instructions (v : Plan (r.V p) (r.D p)) (z : r.D p → List Edit)
    (x : r.V p) : Meter (List Edit) :=
  match v.via x with
  | none => (l.initial x).add 1
  | some d => ⟨z d,2⟩

def script (v : Plan (r.V p) (r.D p)) (z : r.D p → List Edit) :
    Meter (RowPlan.Data (r.V p)) :=
  let I := l.sectionAt.vertices.ix
  let a := Slots.store I (l.instructions v z)
  ⟨⟨fun x => (v.via x).map (r.map p).End,Slots.atKey I a.out⟩,a.work+3⟩

def scriptCost (n b k : Nat) := 2+(3+4)*n+(Cofacial.price k+5)*(b*b)+3

theorem script_work (S : G.Sphere face n h f)
    (v : Plan (r.V p) (r.D p)) (z : r.D p → List Edit) :
    (l.script v z).work ≤ scriptCost l.sectionAt.vertices.n l.sites.b k := by
  apply Nat.add_le_add_right
  apply Probe.partial_cost _ _ 3 (Cofacial.price k+5) _ (l.roots S)
  intro x
  rw [instructions]
  split
  · have := l.start_cost x
    rw [Meter.add_work];omega
  dsimp only;omega

def entries (b h m k W : Nat) := b*b + Probe.size h m k W

abbrev ForestOK (v : Plan (r.V p) (r.D p)) (q : r.V p → Int) :=
  Forest (r.map p) l.sectionAt.vertices.ix (r.start o) (r.keep o) q v

abbrev Events (W : Nat) (z : r.D p → List Edit) :=
  Intervals (r.map p) l.sectionAt.darts.ix l.place
    (fun i x => (l.z.query i x).out) W k z

theorem script_length (S : G.Sphere face n h f) (tree : l.ForestOK v q) (rows : l.Events W z) :
    RowPlan.count (l.script v z).out v.order ≤
      entries l.sites.b l.sectionAt.darts.n l.rim.m k W := by
  let I := l.sectionAt.vertices.ix
  have one (x y d) (a : v.via x = some d) (b : v.via y = some d) : x = y :=
    (tree.lower _ _ a).2.1.symm.trans (tree.lower _ _ b).2.1
  have le := charged I l.sectionAt.darts.ix one (fun d => (z d).length)
  rw [RowPlan.count,total_perm tree.perm]
  apply Nat.le_trans _ (Nat.add_le_add (l.roots S) (Nat.le_trans le rows.size))
  rw [←total_add]
  apply total_le
  intro x _
  simp only [script,Slots.load,takeCost,instructions]
  cases v.via x
  · rw [Meter.add_out,start_len,Nat.add_zero];exact Nat.le_refl _
  exact Nat.le_add_left _ _

theorem deltas (S : G.Sphere face n h f) (grade : Graded o W H)
    (tree : l.ForestOK v q) (rows : l.Events W z) (x : r.V p) (i : Fin l.sites.b) :
    l.values x i = previous (l.script v z).out l.values x i +
      amount ((l.script v z).out.update x) i.val := by
  simp only [previous,script,Slots.load,instructions]
  cases eq : v.via x with
  | none =>
    have root := tree.root _ eq
    simp only [Option.map_none,Meter.add_out,initial,root,Bool.true_and,values]
    split
    · rw [init_at,Int.zero_add];rfl
    rfl
  | some d =>
    obtain ⟨keep,rfl,_⟩ := tree.lower _ _ eq
    obtain ⟨b,h,_,_⟩ := Gallery.ends grade d keep
    simp only [Option.map_some,values,b,h,↓reduceIte]
    have e : amount (z d) i.val =
        l.dist ((r.map p).vertex d) i - l.dist ((r.map p).End d) i :=
      rows.exact d i (l.neighbor S grade d keep i)
    omega

def ceiling (n P W : Nat) := n*P+W+1

theorem script_ok (S : G.Sphere face n h f) (grade : Graded o W H)
    (hi : ∀ d, o.w d ≤ (P : Int)) (tree : l.ForestOK v q) (rows : l.Events W z) :
    Valid (l.script v z).out v.order l.values q (ceiling l.sectionAt.vertices.n P W)
      (entries l.sites.b l.sectionAt.darts.n l.rim.m k W) := by
  have b (x : r.V p) (i : Fin l.sites.b) :
      (l.dist x i).natAbs ≤ ceiling l.sectionAt.vertices.n P W := by
    unfold ceiling;have := l.dist_bound hi x i;omega
  refine ⟨tree.sorted,tree.perm.nodup_iff.mpr l.sectionAt.vertices.ix.unique,
    ?_,?_,?_,l.deltas S grade tree rows,l.script_length S tree rows⟩
  · intro x y e
    obtain ⟨d,h,rfl⟩ := Option.map_eq_some_iff.mp e
    exact (tree.lower _ _ h).2.2
  · intro x i;rw [values];split
    · exact b x i
    simp
  intro x
  simp only [script,Slots.load,instructions]
  cases v.via x with
  | none =>
    rw [Meter.add_out,initial]
    split
    · exact init_fits (l.base x) (b x)
    exact fun _ h => False.elim (List.not_mem_nil h)
  | some d =>
    intro e m
    have h := rows.small d e m
    exact ⟨h.1,by unfold ceiling;omega⟩

end Diameter.Opening.Panel
