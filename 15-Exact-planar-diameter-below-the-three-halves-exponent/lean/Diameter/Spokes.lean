module

public import Diameter.BlockNames

@[expose] public section

namespace Diameter.Fan

open Planar.QCircuit Names

variable {X V D F : Type} {b m l n h f P H R k : Nat}
  {c : Cuts b m} {s : Sheets X m} {w : X → Fin b → Int}
  {t : Strip D (Fin l) m} {p : Cuts.Placement b l} {a : Cuts.Table c}
  {hit : Fin l → Option (Fin b)}

def ringPrice (n P H : Nat) : Int := 2+2*(H : Int)+(n*P : Nat)

def queryWeights (hit : Fin l → Option (Fin b)) (w : Fin b → Int) (x : Fin l) :=
  (hit x).map (fun i => 1 + w i)

def pattern (c : Cuts b m) (s : Sheets X m) (i : Fin m) (j : Nat) (y : Fin b) :=
  if j < (s i).count then (s i).value j (c.offset i y) else 0

def scene (hit : Fin l → Option (Fin b)) (a : Cuts.Table c) (s : Sheets X m) (H : Nat)
    (j : Nat) (x : Fin l) : Option Int :=
  (hit x).map (fun y => 1 + (H : Int) + pattern c s (a.owner y) j y)

def menu (c : Cuts b m) (s : Sheets X m) (H : Nat) (x : X) : Layers.Menu :=
  fun j => let z := (s (point c.pos j)).code x; (z.tag,z.initial-H)

structure Attached (t : Strip D (Fin l) m) (p : Cuts.Placement b l) (a : Cuts.Table c)
    (hit : Fin l → Option (Fin b)) : Prop where
  owner : ∀ y, t.owner (p.put y) = a.owner y
  finds : ∀ x y, hit x = some y ↔ p.put y = x

structure Range (w : X → Fin b → Int) (H : Nat) : Prop where
  low : ∀ x y, 0 ≤ w x y
  high : ∀ x y, w x y ≤ (H : Int)

theorem ringPos (n P H : Nat) : 0 < ringPrice n P H := by unfold ringPrice; omega

variable (j : Attached t p a hit) (ok : Full c w R s) (u : Range w H)
include j

theorem queryCheap (x : X) (n P : Nat) (u : Range w H) :
    Cheap t n P (ringPrice n P H) (queryWeights hit (w x)) := by
  refine ⟨ringPos ..,?_,?_⟩
  · intro i b e
    obtain ⟨y,_,rfl⟩ := Option.map_eq_some_iff.mp e
    exact Int.add_nonneg (by decide) (u.low x y)
  intro i
  refine ⟨p.put (c.lo i),1+w x (c.lo i),?_,?_,?_⟩
  · rw [j.owner,a.first]
  · rw [queryWeights,(j.finds ..).mpr rfl];rfl
  have := u.high x (c.lo i)
  unfold ringPrice;omega

include ok

omit j in
theorem patternRange (u : Range w H) (i : Fin m) (z : Nat) (y : Fin b)
    (h : c.Has y i) :
    -(H : Int) ≤ pattern c s i z y ∧ pattern c s i z y ≤ (H : Int) := by
  unfold pattern
  split
  next hz =>
    obtain ⟨x,v⟩ := (ok.ok i).use z hz
    rw [v _ (c.offset_lt h),delta,row,row,c.col_at h,c.col_first]
    have := u.low x y
    have := u.high x y
    have := u.low x (c.lo i)
    have := u.high x (c.lo i)
    omega
  omega

theorem layerCheap (n P z : Nat) (u : Range w H) :
    Cheap t n P (ringPrice n P H) (scene hit a s H z) := by
  refine ⟨ringPos ..,?_,?_⟩
  · intro x b e
    obtain ⟨y,_,rfl⟩ := Option.map_eq_some_iff.mp e
    have := patternRange ok u _ z y (a.has _)
    omega
  intro i
  refine ⟨p.put (c.lo i),1+H+pattern c s i z (c.lo i),?_,?_,?_⟩
  · rw [j.owner,a.first]
  · simp only [scene,(j.finds ..).mpr rfl,Option.map_some,a.first]
  have := patternRange ok u _ z _ (c.has_lo i)
  unfold ringPrice;omega

theorem matchAt (x : X) (H : Nat) :
    Matches t R (scene hit a s H) (menu c s H x) (queryWeights hit (w x)) := by
  refine ⟨fun i _ => ok.tag _ x,?_⟩
  intro y
  cases h : hit y with
  | none => simp [queryWeights,scene,h]
  | some z =>
    have eq : t.owner y = a.owner z := by rw [←(j.finds ..).mp h,j.owner]
    have e : point c.pos (a.owner z).val = a.owner z := Fin.ext (point_ok _ _ (a.owner z).isLt)
    simp only [queryWeights,h,Option.map_some,menu,eq,e,scene,pattern,
      ite_eq_left ((ok.ok _).mem _),ok.first,ok.val _ z (a.has _) x]
    exact congrArg some (by omega)

end Diameter.Fan
