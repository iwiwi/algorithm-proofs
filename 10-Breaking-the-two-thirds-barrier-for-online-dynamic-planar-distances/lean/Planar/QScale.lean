module
public import Planar.QForest
public import Planar.QRoot

@[expose] public section

namespace Planar.QScale
open Planar.QCircuit Planar.QCircuit.Layout Planar.QSearch
open scoped Classical

variable {V E : Type} {G : Graph V E} {n B K : Nat} {w u : E → Nat} {x y : V}

structure Refine (w u : E → Nat) (B K : Nat) : Prop where
  lo : ∀ e, w e * B ≤ u e
  hi : ∀ e, u e ≤ w e * B + K

variable (r : Refine w u B K)
include r

theorem project {a : Nat} (p : Walk G u x y a) : ∃ c, Walk G w x y c ∧ c*B ≤ a := by
  induction p with
  | nil v => exact ⟨0,.nil _,by simp⟩
  | cons e _ ih =>
    obtain ⟨b,q,k⟩ := ih
    exact ⟨_,.cons e q,by rw [Nat.add_mul];exact Nat.add_le_add (r.lo e) k⟩

theorem scaled {es : List (Link V)} (good : Presents G w es) (s : V) (j : Nat)
    {t : V} {a : Nat} (hit : iterate es (fun _ => true) (seed s) j t = some a) :
    ∃ b, Walk G u s t b ∧ b ≤ a*B+j*K := by
  induction j generalizing t a with
  | zero =>
    simp [iterate,seed] at hit
    obtain ⟨rfl,rfl⟩ := hit
    exact ⟨0,.nil _,by simp⟩
  | succ j ih =>
    rw [Nat.succ_mul]
    simp only [iterate,step,↓reduceIte] at hit
    rcases origin hit with h|h
    · obtain ⟨c,p,q⟩ := ih h
      exact ⟨_,p,by omega⟩
    · obtain ⟨v,mem,e⟩ := List.mem_map.mp h
      obtain ⟨d,rfl⟩ := (good _).mp mem
      simp only at e
      split at e
      · rename_i eq
        subst t
        cases t : iterate es (fun _ => true) (seed s) j (G.tail d) with
        | none => simp [t,plus] at e
        | some c =>
          simp only [t,plus,Option.some.injEq] at e
          subst a
          obtain ⟨b,p,l⟩ := ih t
          have h := p.append (Walk.cons d (.nil _))
          refine ⟨_,h,?_⟩
          rw [Nat.add_mul]
          have := r.hi d
          omega
      · contradiction

theorem value (V' : Index V n) (es : List E) (full : ∀ e, e ∈ es)
    (room : n*K < B) {a b : Nat} (p : Exact G w x y (some a)) (q : Exact G u x y (some b)) :
    b/B = a := by
  have h := QRepair.direct_ok (G:=G) (w:=w) es full
  have e := exact_unique (search_correct V'.list V'.all h x y) p
  obtain ⟨c,walk,t⟩ := scaled r h x _ e
  rw [V'.length] at t
  have le := q.2 _ walk
  obtain ⟨d,j,z⟩ := project r q.1
  have ge := Nat.le_trans (Nat.mul_le_mul_right B (p.2 _ j)) z
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : B > 0)).mpr
    rw [Nat.succ_mul]
    omega
  · exact (Nat.le_div_iff_mul_le (by omega : B > 0)).mpr ge

end Planar.QScale

namespace Planar.QCircuit.Layout
open Planar.Target Planar.QScale
open scoped Classical
variable {V F D : Type} {n h f pad cap : Nat} {A : Layout V D} {face : D → F}
  {d e : D} {x y : V} {p : D → Int} {w : D → Nat}

def Tight (A : Layout V D) (w : D → Nat) (u : V → Int) (d : D) :=
  A.grad u d = w d

structure Canonical (A : Layout V D) (w : D → Nat) : Prop where
  positive : ∀ d, 0 < w d
  forest : ∀ u, A.Forest (A.Tight w u)

theorem Canonical.reverse (ok : A.Valid face) (b : A.Canonical w) : A.Canonical (w ∘ A.rev) := by
  refine ⟨fun _ => b.positive _,fun u => ?_⟩
  obtain ⟨a,h⟩ := b.forest (fun v => -u v)
  refine ⟨a,fun d k => (a.sym d).mpr (h _ ?_)⟩
  simp only [Tight,grad,End,ok.dual,Function.comp_apply] at k ⊢
  omega

structure Code (A : Layout V D) (pad cap : Nat) where
  signal : D → Int
  pos : 0 < pad
  bounded : ∀ d, -(pad:Int) < signal d ∧ signal d < pad
  clean : A.Generic pad signal

namespace Code
variable (c : A.Code pad cap)

def scale (pad cap : Nat) := (2*cap+1)*pad

def low (d : D) := ((pad:Int)+c.signal d).toNat

def weight (w : D → Nat) (d : D) := w d * scale pad cap + c.low d

theorem low_range (d : D) : 0 < c.low d ∧ c.low d < 2*pad := by
  have := c.bounded d
  unfold low
  omega

theorem digit (w : D → Nat) (d : D) :
    (pad:Int) ∣ c.signal d - (c.weight w d : Int) := by
  have t : (c.low d : Int) = (pad:Int)+c.signal d := by
    have := c.bounded d; unfold low; omega
  refine ⟨-((w d:Int) * (2*cap+1) + 1),?_⟩
  rw [weight,scale,Int.natCast_add,t]
  simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_one]
  grind

theorem canonical (w : D → Nat) : A.Canonical (c.weight w) := by
  refine ⟨fun d => Nat.lt_of_lt_of_le (c.low_range d).1 (Nat.le_add_left ..),fun u => ?_⟩
  obtain ⟨a,p⟩ := c.clean.2 u
  refine ⟨a,fun d k => p _ ?_⟩
  rw [Flat,k]
  exact c.digit w d

theorem refine (w : D → Nat) : Refine w (c.weight w) (scale pad cap) (2*pad) :=
  ⟨fun _ => Nat.le_add_right ..,
    fun d => Nat.add_le_add_left (Nat.le_of_lt (c.low_range d).2) _⟩

theorem room (pos : 0 < pad) (h : n ≤ cap) : n*(2*pad) < scale pad cap := by
  rw [scale,Nat.add_mul,←Nat.mul_assoc]
  have z := Nat.mul_le_mul_right pad (Nat.mul_le_mul_right 2 h)
  rw [Nat.mul_comm cap 2] at z
  omega

theorem correct (G : A.Sphere face n h f) (fit : n ≤ cap)
    {a b : Nat} (p : Exact A.network w x y (some a))
    (q : Exact A.network (c.weight w) x y (some b)) : b/scale pad cap = a :=
  QScale.value (c.refine w) G.vertices G.darts.list G.darts.all (room c.pos fit) p q

noncomputable def make (G : A.Sphere face n h f) (b : (A.mirror face).Tree)
    (large : 2*f < pad) (cap : Nat) : A.Code pad cap where
  signal := b.drain G.faces
  pos := by omega
  bounded d := by have := b.drain_bound G.faces d; omega
  clean := generic_drain G b large

end Code
end Planar.QCircuit.Layout
