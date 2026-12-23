module

public import Diameter.RootEdits

@[expose] public section

namespace Diameter.Opening.Panel

open Planar.QCircuit Planar.Credit Rope RowPlan SignalForest

variable {X Y F : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {n h f k P W : Nat} {r : Gallery u face n} {p : u.p.F} {o : Origin G}
  {H : X → Nat} (l : Panel r o p k)

def values (x : r.V p) (i : Fin l.sites.b) :=
  if r.genuine o x then l.dist x i else 0

def base (x : r.V p) (i : Fin l.sites.b) := l.query (l.sites.ix.val i) x

def initial (x : r.V p) : Meter (List Edit) :=
  if r.start o x && r.genuine o x then initialEdits (l.base x) else ⟨[],1⟩

def weight (b : Nat) (r : Gallery u face n) (o : Origin G) (x : r.V p) : Nat :=
  if r.start o x && r.genuine o x then b else 0

theorem start_len (x : r.V p) :
    (l.initial x).out.length = weight l.sites.b r o x := by
  rw [initial,weight]
  split
  · exact init_length _
  rfl

theorem start_cost (x : r.V p) :
    (l.initial x).work ≤ 2+(Cofacial.price k+5)*weight l.sites.b r o x := by
  rw [initial,weight]
  split
  · have q := init_work (l.base x) (k:=Cofacial.price k) (fun i => l.price _ _)
    rw [Nat.add_mul 2,Nat.add_mul (Cofacial.price k)] at q
    rw [Nat.add_mul]
    omega
  simp

theorem roots (S : G.Sphere face n h f) :
    total (weight l.sites.b r o (p:=p)) l.sectionAt.vertices.ix.list ≤ l.sites.b*l.sites.b := by
  classical
  let v := l.sectionAt.vertices.ix
  let P := fun x : r.V p => (r.start o x && r.genuine o x) = true
  have c : v.count P ≤ l.sites.b := by
    suffices h : v.count P ≤ (l.sites.ix.list.map (node r.parts.ok)).length by
      rwa [List.length_map,l.sites.ix.length] at h
    apply v.cover
    intro x w
    obtain ⟨root,atX⟩ := Bool.and_eq_true_iff.mp w
    obtain ⟨z,e⟩ := Gallery.root_port S x atX root
    exact List.mem_map.mpr ⟨z,l.sites.ix.all z,e⟩
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ c)
  rw [Index.count,Index.mass,←total_scale]
  apply total_le
  intro x _
  by_cases e : P x
  · simp [weight,P] at *
    simp [e.1,e.2]
  rw [weight,ite_eq_right e,ite_eq_right e,Nat.mul_zero]; exact Nat.le_refl _

theorem edge_bound (hi : ∀ d, o.w d ≤ (P : Int)) (d : r.D p) :
    r.edge o d ≤ (P : Int) := by
  change charge u o.w _ ≤ _
  rw [samePrice];exact hi _

theorem dist_bound (hi : ∀ d, o.w d ≤ (P : Int)) (x : r.V p) (i : Fin l.sites.b) :
    (l.dist x i).natAbs ≤ l.sectionAt.vertices.n*P := by
  have z : Shortest (r.graph o p) _ x (l.dist x i) := l.shortest _ _
  have t := z.bounded l.sectionAt.vertices.ix (M:=P) (by
    rintro _ _ _ ⟨d,_,_,rfl⟩;exact edge_bound hi d)
  have pos := z.1.nonnegative (by rintro _ _ _ ⟨d,_,_,rfl⟩;exact positive o.pos d.val)
  omega

theorem neighbor (S : G.Sphere face n h f) (grade : Graded o W H)
    (d : r.D p) (keep : r.keep o d) (i : Fin l.sites.b) :
    (l.dist ((r.map p).vertex d) i - l.dist ((r.map p).End d) i).natAbs ≤ W := by
  have v (y : r.D p) : l.dist ((r.map p).vertex y) i ≤
      l.dist ((r.map p).End y) i+r.edge o y :=
    (l.shortest (l.sites.ix.val i) _).2 _
      ((l.shortest _ _).1.append (.one ⟨y,rfl,rfl,rfl⟩))
  have f := v d
  have b := v ((r.map p).rev d)
  rw [Layout.End,(Gallery.sphere S r l.sectionAt).dual] at b
  change l.dist ((r.map p).End d) i ≤ _ at b
  obtain ⟨_,_,w,z⟩ := Gallery.ends grade d keep
  omega

end Diameter.Opening.Panel
