module

public import Diameter.Price.Rims

@[expose] public section

/-!
# Reduced arcs and local searches on the actual pieces
-/

namespace Diameter.Price

open Planar.QCircuit Planar.Credit Meter

open Multiple Seeded

variable {X Y : Type} {G : Layout X Y} {n k : Nat} {I : Index X n}
  {u v : Patch G} {w : Y → Int} {x y : X} {c : Int}

variable {s : Table}

def reduced (I : Index X n) (w : Y → Int) (u : Patch G) (s : Table) :=
  batch u.p.G.darts.list fun d =>
    let x := u.p.A.End d
    let y := u.p.A.vertex d
    let p := atVertex I s (u.point y)
    let q := atVertex I s (u.point x)
    ⟨Edge.mk x y (w (u.dart d)+p.out-q.out),p.work+q.work+4⟩

theorem reduced_eq (I : Index X n) (w : Y → Int) (u : Patch G) (s : Table) :
    net (reduced I w u s).out =
      shift (inner u w) (fun x => price I s (u.point x)) := by
  funext x y c
  apply propext
  simp only [net,reduced,batch_mem,Edge.mk.injEq,u.p.G.darts.all,true_and,shift,inner,network]
  constructor
  · rintro ⟨d,rfl,rfl,rfl⟩
    exact ⟨_,⟨d,rfl,rfl,rfl⟩,rfl⟩
  rintro ⟨_,⟨d,rfl,rfl,rfl⟩,rfl⟩
  exact ⟨d,rfl,rfl,rfl⟩

theorem reduced_size (I : Index X n) (w : Y → Int) (u : Patch G) (s : Table) :
    (reduced I w u s).out.length = u.p.h :=
  (batch_length _).trans u.p.G.darts.length

def redFee (k h : Nat) := 1+(2+(k+1+(k+1)+4))*h

theorem reduced_cost (I : Index X n) (cap : n ≤ 2^k) (w : Y → Int) (u : Patch G)
    (s : Table) : (reduced I w u s).work ≤ redFee k u.p.h := by
  unfold redFee
  rw [←u.p.G.darts.length]
  exact batch_cost (fun d _ => Nat.add_le_add_right (Nat.add_le_add
    (read_fee cap I s (u.point (u.p.A.vertex d))) (read_fee cap I s (u.point (u.p.A.End d)))) 4)

theorem Reaches.shifted {H : Graph X} (h : Reaches H) (p : X → Int) :
    Reaches (shift H p) := by
  intro x y
  obtain ⟨_,w⟩ := h x y
  exact ⟨_,Price.shifted p w⟩

theorem available (f : Feasible (graph u w) (price I s)) (room : u.p.n+u.p.h < 2^k)
    (y : u.p.V) :
    let q := toward u.p.G.vertices (reduced I w u s).out y k
    (∀ x, Shortest (inner u w) x y
      (Seeded.read u.p.G.vertices q.out x + price I s (u.point x) - price I s (u.point y))) ∧
    q.work ≤ Seeded.cost u.p.n u.p.h k := by
  have j := (inner_price f).nonnegative
  have r := Reaches.shifted (H:=inner u w) (reachable u.p.G.toValid _)
    (fun x => price I s (u.point x))
  rw [←reduced_eq] at j r
  obtain ⟨e,t⟩ := toward_spec u.p.G.vertices y j (fun x => r x y)
    (k:=k) (by rw [reduced_size];exact room)
  rw [reduced_eq] at e
  rw [reduced_size] at t
  exact ⟨fun x => unprice (e x),t⟩

theorem metric_exists {p : X → Int} (f : Feasible (graph u w) p) :
    ∃ δ, Realizes (inner u w) δ := by
  have r := Reaches.shifted (H:=inner u w) (reachable u.p.G.toValid _)
    (fun x => p (u.point x))
  obtain ⟨g,m⟩ := r.matrix (inner_price f).nonnegative
  exact ⟨_,fun x y => unprice (m x y)⟩

end Diameter.Price
