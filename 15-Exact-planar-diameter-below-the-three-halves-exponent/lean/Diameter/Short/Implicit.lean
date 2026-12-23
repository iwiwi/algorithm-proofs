module

public import Diameter.Short.Occurrences

@[expose] public section

/-!
# Implicit sums of translated minimum rows
-/

namespace Diameter.Short

open Meter Columns RowTable

/-- All the entries come from one occurrence of the source. -/
structure View where
  p : Ports
  l : Array Int
  parts : List Part
  init : Int
  deriving Inhabited

def raw (a : Library) (p : Ports) (l : Array Int) (i : Nat) : Meter Int :=
  let r := Columns.residual a p l i
  ⟨r.out+dist a p i 0,r.work+8⟩

def point (a : Library) (x : View) (i : Nat) : Meter Int :=
  raw a x.p x.l i

def normalized (f : Nat → Int) (i : Nat) := f i - f 0

def offset (a : Library) (x : View) (i : Nat) : Meter Int :=
  let r := point a x i
  ⟨r.out-x.init,r.work+2⟩

def advance (a : Library) (x : View) (j : Nat) (s : Part) : Meter Int :=
  let k := rank s.2 j
  let r := Columns.residual a x.p x.l s.1
  ⟨(k.out : Int)*(r.out+Columns.first x.p 0-x.init),k.work+r.work+7⟩

def sumTo (a : Library) (x : View) (j : Nat) := addUp (advance a x j) x.parts

def evalFee (t : Nat) := (2+17*t)+8

def sumFee (t b n : Nat) := 1+(rankFee n+(2+17*t)+7+2)*b

structure Describes (a : Library) (x : View) (f : Nat → Int) (n t b : Nat) : Prop where
  good : Good a x.p
  ports : x.p.size ≤ t
  first : x.init = f 0
  groups : Groups a x.p n b x.parts
  exact : ∀ i, i < n → (point a x i).out = f i

variable {a : Library} {x : View} {n t b j i : Nat} {f : Nat → Int}

theorem raw_work {p : Ports} (hp : Good a p) (len : p.size ≤ t) (l : Array Int) (i : Nat) :
    (raw a p l i).work ≤ evalFee t :=
  Nat.add_le_add_right (Nat.le_trans (residual_work hp l i)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ len) _)) _

theorem sum_disjoint {X : Type} {gs : List X} {g : X → List Nat}
    {h : X → Int} (f : Nat → Int) (same : ∀ s ∈ gs, h s = ((g s).map f).sum) :
    (gs.map h).sum = ((gs.flatMap g).map f).sum := by
  induction gs with
  | nil => rfl
  | cons a gs ih =>
    rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,
      same a List.mem_cons_self,ih (fun s ms => same s (List.mem_cons_of_mem _ ms))]

variable (d : Describes a x f n t b)
include d

theorem value_spec (i : Nat) (hi : i < n) :
    (offset a x i).out = normalized f i ∧ (offset a x i).work ≤ evalFee t+2 :=
  ⟨by simp [offset,normalized,d.first,d.exact _ hi],
    Nat.add_le_add_right (raw_work d.good d.ports x.l i) _⟩

theorem ahead (s : Part) (m : s ∈ x.parts) (j : Nat) :
    let z := advance a x j s
    z.out = (s.2.map (before j (fun i => normalized f i - val a (key x.p 0) i))).sum ∧
    z.work ≤ rankFee n+(2+17*t)+7 := by
  have len : s.2.length ≤ n := by
    obtain ⟨i,l,rfl⟩ := List.mem_iff_getElem.mp m
    have h := d.groups.full.length_eq
    rw [List.length_range] at h
    have aux (l : List Part) (v : Part) (w : v ∈ l) :
        v.2.length ≤ (l.flatMap Prod.snd).length := by
      induction l with
      | nil => contradiction
      | cons y ys ih =>
        rw [List.flatMap_cons,List.length_append]
        rcases List.mem_cons.mp w with eq|u
        · subst y;omega
        exact Nat.le_trans (ih u) (Nat.le_add_left ..)
    exact h ▸ aux _ _ (List.getElem_mem l)
  let g := fun i => normalized f i - val a (key x.p 0) i
  have eq (i : Nat) (mem : i ∈ s.2) :
      g i = (Columns.residual a x.p x.l s.1).out+Columns.first x.p 0-x.init := by
    have hi := List.mem_range.mp
      (d.groups.full.subset (List.mem_flatMap.mpr ⟨s,m,mem⟩))
    have y := d.exact i hi
    dsimp only [point,raw,dist] at y
    rw [residual_eq d.good x.l (d.groups.equal _ m _ mem)] at y
    dsimp only [g,normalized]
    rw [d.first]
    omega
  obtain ⟨_,z,w⟩ := rank_spec (d.groups.ordered _ m) len j g _ eq
  exact ⟨z,Nat.add_le_add_right (Nat.add_le_add w
    (Nat.le_trans (residual_work d.good _ _) (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ d.ports) _))) _⟩

theorem sumTo_spec (le : j ≤ n) :
    (sumTo a x j).out =
      ((List.range j).map fun i => normalized f i - val a (key x.p 0) i).sum ∧
    (sumTo a x j).work ≤ sumFee t b n := by
  obtain ⟨ans,w⟩ := addUp_spec (xs:=x.parts) (fun s ms => (ahead d s ms j).2)
  let g := fun i => normalized f i - val a (key x.p 0) i
  rw [sum_disjoint (g:=Prod.snd) (before j g) (fun s ms => (ahead d s ms j).1),
    sameSum d.groups.full,restrict j le] at ans
  exact ⟨ans,Nat.le_trans w (Nat.add_le_add_left (Nat.mul_le_mul_left _ d.groups.count) _)⟩

end Diameter.Short
