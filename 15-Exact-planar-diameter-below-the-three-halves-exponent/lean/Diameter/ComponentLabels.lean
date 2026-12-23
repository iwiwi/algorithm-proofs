module

public import Diameter.Saturation

@[expose] public section

namespace Diameter.Islands

open Planar.QCircuit Cycles

variable {V D F C B : Type} {A : Layout V D} {face : D → F}
  {v : V → C} {g : F → C} {i : C} {n h f m b k : Nat}
  {I : Index V n} {J : Index D h} {K : Index F f}

structure Coloring (A : Layout V D) (face : D → F) (n : Nat) where
  v : V → Fin n
  g : F → Fin n
  ok : Labels A face v g

def Parts (A : Layout V D) (v : V → Fin n) :=
  ∀ x y, A.Component (fun _ => True) x y ↔ v x = v y

theorem parts {name : V → Nat} (ok : Components.Same A (fun _ => True) name)
    (range : ∀ x, name x < n) :
    Parts A (fun x => ⟨name x,range x⟩) := by
  intro x y
  rw [ok,Fin.ext_iff]
  simp only [true_and]

theorem labeling {v : V → Fin n} (s : System A face) (d : F → D)
    (o : ∀ x, face (d x) = x) (ok : Parts A v) :
    Labels A face v (fun x => v (A.vertex (d x))) := by
  have edge (p : D) : v (A.vertex p) = v (A.End p) :=
    (ok _ _).mp ⟨trivial,trivial,fun _ h => h p trivial trivial⟩
  refine ⟨s,edge,?_,?_⟩
  · intro u
    refine Planar.Target.Along.invariant (u:=fun p => v (A.vertex p)) ?_
      ((s.regions.iff u (d (face u))).mp (o _).symm)
    intro p
    rw [Layout.next,s.stars.fixed]
    exact (edge p).symm
  intro P step x y h p
  refine Eq.mp (((ok _ _).mpr h).2.2 P ?_) p
  intro d _ _
  exact propext ⟨step d,fun z => by
    have := step (A.rev d) z
    rwa [Layout.End,s.dual] at this⟩

variable [Inhabited D]

def color (A : Layout V D) (face : D → F) (I : Index V n) (J : Index D h) (K : Index F f)
    (k : Nat) (s : System A face) (cap : n+h < 2^k) (size : f ≤ 2^k) :
    Meter (Coloring A face n) :=
  let a := Components.labels A I J (fun _ => true) k
  let t := first (code K) face J.list
  let u := Slots.store K (fun x => t.out.key (code K x))
  let d := Slots.atKey K u.out
  have o (x) : face (d x) = x := by
    unfold d u
    rw [Slots.load]
    exact first_all (codes K size) s.regions J x
  have data := Components.solve_dual s.dual I J (p:=fun _ => true)
    (P:=fun _ => True) (fun _ => by simp) cap
  let v (x) : Fin n := ⟨Components.name I a.out x,data.2.1 x⟩
  ⟨⟨v,fun x => v (A.vertex (d x)),labeling s d o (parts data.1 data.2.1)⟩,
    a.work+t.work+u.work+h+6⟩

def colorCost (n h f k : Nat) := Components.charge n h k+(1+h*(k+2))+(2+(k+1+4)*f)+h+6

theorem color_cost (s : System A face) (cap : n+h < 2^k) (size : f ≤ 2^k) :
    (color A face I J K k s cap size).work ≤ colorCost n h f k := by
  have z := (Components.solve_dual s.dual I J (p:=fun _ => true)
    (P:=fun _ => True) (fun _ => by simp) cap).2.2
  have a := first_cost (codes K size) face J.list
  have t := Slots.cost K (fun x => (first (code K) face J.list).out.key_cost
    ((codes K size).size x))
  rw [J.length] at a
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add z a) t) _) _

end Diameter.Islands

namespace Diameter.Islands

open Planar.QCircuit Cycles

variable {V D F C : Type} {A : Layout V D} {face : D → F}
  {v : V → C} {g : F → C} {i : C} {n h f k : Nat}
  {I : Index V n} {J : Index D h} {K : Index F f}

structure SectionAt (A : Layout V D) (v : V → C) (g : F → C) (i : C) where
  vertices : Enumeration (Fiber v i)
  darts : Enumeration (Dart A v i)
  faces : Enumeration (Fiber g i)

variable [DecidableEq C]

def select (A : Layout V D) (I : Index V n) (J : Index D h) (K : Index F f)
    (v : V → C) (g : F → C) (i : C) (room : n+h+f ≤ 2^k) :
    Meter (SectionAt A v g i) :=
  let a := Enumeration.filtered I (fun x => decide (i = v x)) (P:=fiber v i)
    (fun _ => decide_eq_true_iff ..) (k:=k) (by omega)
  let d := Enumeration.filtered J (fun x => decide (i = byDart A v x))
    (P:=fiber (byDart A v) i) (fun _ => decide_eq_true_iff ..) (k:=k) (by omega)
  let t := Enumeration.filtered K (fun x => decide (i = g x)) (P:=fiber g i)
    (fun _ => decide_eq_true_iff ..) (k:=k) (by omega)
  ⟨⟨a.out,d.out,t.out⟩,a.work+d.work+t.work+3⟩

theorem select_cost (room : n+h+f ≤ 2^k) : (select A I J K v g i room).work ≤
    Enumeration.fee n k+Enumeration.fee h k+Enumeration.fee f k+3 :=
  Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Enumeration.filtered_cost ..) (Enumeration.filtered_cost ..))
    (Enumeration.filtered_cost ..)) _

def SectionAt.sphere (s : SectionAt A v g i) (t : Labels A face v g)
    (I : Index V n) (J : Index D h) (K : Index F f)
    (eq : 2*(tally I v i+tally K g i) = tally J (byDart A v) i+4) :
    (t.home i).Sphere (t.label i) s.vertices.n s.darts.n s.faces.n :=
  ⟨t.valid i,s.vertices.ix,s.darts.ix,s.faces.ix,by
    rw [s.vertices.ix.equal (I.subtype (fiber v i)),
      s.darts.ix.equal (J.subtype (fiber (byDart A v) i)),s.faces.ix.equal (K.subtype (fiber g i))]
    exact eq⟩

end Diameter.Islands
