module

public import Diameter.FanShift

@[expose] public section

namespace Diameter.Layers

open Planar.QCircuit Polygon Trees

abbrev Menu := Nat → Nat × Int

def version (m : Nat) (menu : Menu) (i : Nat) : Meter Nat := ⟨(menu i).1*m+i,3⟩

variable {V D F : Type} {A : Layout V D} {s : Nat → V} {m i j k r : Nat}
  {inner : V → Bool} {entry : Nat → D} {E : Int} {w v : D → Int}
  {B : Disk V D F} {a : B.A.Tree} {q : V → Int}
  {scene : Nat → D → Int} {menu : Menu} {t : Data V D}

def score (t : Data V D) (menu : Menu) (inner : V → Bool) : Scores V := fun i x =>
  let p := menu i
  let d := (table t p.1).query i x
  ⟨d.out + bump inner p.2 x,d.work+5⟩

abbrev Allowed (B : Disk V D F) (inner : V → Bool) (w : D → Int) :=
  Safe B.A B.m B.site inner B.entry B.E w

structure Mix (B : Disk V D F) (inner : V → Bool) (v : D → Int)
    (r : Nat) (scene : Nat → D → Int) (menu : Menu) : Prop where
  target : B.G = Multiple.network B.A v
  live : Allowed B inner v
  layers : ∀ j, j < r → Allowed B inner (scene j)
  width : ∀ i, i < B.m → (menu i).1 < r
  matchAt : ∀ i, i < B.m → Shift B.A inner B.E (B.site i) (scene (menu i).1) v (menu i).2

theorem visible (u : Allowed B inner w) (hi : i < B.m) (eq : a.root = B.site i)
    (qok : RootMetric a w q) : Exterior B a (B.entry i) := by
  intro d missing outer
  obtain ⟨j,hj,rfl⟩ := B.border d outer
  by_cases e : i = j
  · rw [e]
  have ne : B.site j ≠ a.root := fun t =>
    e (u.distinct i j hi hj (eq.symm.trans t.symm))
  have hit := forced u hi qok eq hj ne
  exact (missing (.inr (by
    unfold Layout.Tree.Up
    rw [(u.next _ hj).1]
    exact ⟨ne,hit⟩))).elim

namespace Mix

variable (p : Mix B inner v r scene menu)
  (z : Valid B.A scene B.L.point B.h B.m r k t)

include p

theorem exact (hi : i < B.m) (eq : a.root = B.site i)
    (qok : RootMetric a (scene (menu i).1) q) (x : V) :
    q x + bump inner (menu i).2 x = B.δ (B.site i) x := by
  have a := qok.shortest x
  rw [eq] at a
  have b := B.dist (B.site i) x
  rw [p.target] at b
  exact agree (p.layers _ (p.width i hi)) p.live hi (p.matchAt _ hi) a b

theorem tight (hi : i < B.m) (eq : a.root = B.site i)
    (qok : RootMetric a (scene (menu i).1) q) : Rooted B i a := by
  refine ⟨eq,fun x ne => ⟨v (a.pick x),?_,?_⟩⟩
  · rw [p.target]
    exact ⟨_,rfl,a.origin x,rfl⟩
  rw [←p.exact hi eq qok,←p.exact hi eq qok]
  exact parent_rule (p.layers _ (p.width _ hi)) p.live hi (p.matchAt _ hi) qok eq ne

include z

theorem available {fee : Nat} (lim : Cofacial.price k+5 ≤ fee) :
    B.Available (score t menu inner) fee := by
  intro i hi x
  obtain ⟨a,rt,_,ok⟩ := z.read (p.width _ hi) hi
  exact ⟨p.exact hi (rt.trans (B.sites _ hi)) ok x,
    Nat.le_trans (Nat.add_le_add_right ((z.correct _ (p.width _ hi)).cost _ hi x) _) lim⟩

theorem family (count : 0 < B.m) :
    Family B (fun a => B.entry (a%B.m)) (pack B.m r t).out (version B.m menu)
      0 (r*B.m) := by
  constructor
  · intro y _ hi
    have hj := (Nat.div_lt_iff_lt_mul count).mpr hi
    have hx := Nat.mod_lt y count
    obtain ⟨a,rt,u,ok⟩ := z.read hj hx
    rw [Nat.mul_comm (y/B.m),Nat.div_add_mod] at u
    exact ⟨a,u,visible (p.layers _ hj) hx (rt.trans (B.sites _ hx)) ok⟩
  intro i hi
  have hj := p.width i hi
  obtain ⟨a,rt,u,ok⟩ := z.read hj hi
  have root := rt.trans (B.sites _ hi)
  have hi' := Nat.mul_le_mul_right B.m hj
  rw [Nat.succ_mul] at hi'
  simp only [version]
  refine ⟨Nat.zero_le _,by omega,a,u,?_,p.tight hi root ok⟩
  rw [Nat.mul_comm (menu i).1,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]
  exact visible (p.layers _ hj) hi root ok

end Mix
end Diameter.Layers
