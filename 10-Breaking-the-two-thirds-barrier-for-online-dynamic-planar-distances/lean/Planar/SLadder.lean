module
public import Planar.SLinks

@[expose] public section

namespace Planar.SCPU
open Cell QPiece

inductive Ladder (W : Nat) : Site → Nat → Type 1 where
  | bottom (s) : Ladder W s 0
  | node {s k} (q : Branch s) (a : ∀ j, Ladder W (q.sub W j) k) : Ladder W s (k+1)

namespace Ladder
variable {s : Site} {W k : Nat}

def branch : Ladder W s (k+1) → Branch s
  | node q _ => q

def next (a : Ladder W s (k+1)) : ∀ j, Ladder W (a.branch.sub W j) k := by
  cases a with | node q r => exact r

noncomputable def store : {s : Site} → {k : Nat} → Ladder W s k → s.Weight → Cell
  | s,0,bottom _,w => s.raw w
  | s,_+1,node q a,w => pair ((s.large W w).fullTable)
      (q.childrenAt (fun j => (a j).store) w)

noncomputable def kids (a : Ladder W s (k+1)) : a.branch.Storage :=
  fun j => (a.next j).store

theorem start (a : Ladder W s 0) (w : s.Weight) : a.store w = s.raw w := by cases a;rfl
theorem step (a : Ladder W s (k+1)) (w : s.Weight) :
    a.store w = pair ((s.large W w).fullTable) (a.branch.childrenAt a.kids w) := by
  cases a;rfl

end Ladder
end Planar.SCPU

namespace Planar.SCPU.Ctx
open Cell QPiece
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I}
   {W k : Nat} {s : I → Site} {q : ∀ i, Branch (s i)}
   {a : ∀ i, Ladder W (s i) k} {z : I → Nat}

structure UnitSize (G : Ctx I) (z : I → Nat) : Prop where
  pos : ∀ i, 0 < z i
  count : G.Count z

theorem UnitSize.pull (u : G.UnitSize z) (v : Access G H f) : H.UnitSize (fun j => z (f j)) :=
  ⟨fun _ => u.pos _,u.count.pull v⟩

theorem UnitSize.le (u : G.UnitSize z) (m n : Nat) (h : m ≤ n) (i : I) :
    z i ^ m ≤ z i ^ n := Nat.pow_le_pow_right (u.pos i) h

structure Spread (G : Ctx I) {s : I → Site} (q : ∀ i, Branch (s i)) (z : I → Nat)
    (k : Nat) : Prop where
  links : G.Links q
  marks : G.Bound (fun i => (s i).a.marks.length) (fun i => z i^(k+1))
  cells : G.Bound (fun i => (q i).C.len) (fun i => z i^2)
  total : G.Bound (fun i => (q i).C.dimension) (fun i => z i^(k+2))

theorem Spread.pull (u : G.Spread q z k) (v : Access G H f) :
    H.Spread (s:=fun j => s (f j)) (fun j => q (f j)) (fun j => z (f j)) k :=
  ⟨u.links.pull v,u.marks.pull v,u.cells.pull v,u.total.pull v⟩

theorem Spread.cost (u : G.Spread q z k) (p : G.UnitSize z) :
    G.Bound (fun i => (q i).C.len+(q i).C.dimension) (fun i => z i^(k+2)) :=
  (u.cells.more (p.le _ _ (by omega))).add u.total

def roots : (k : Nat) → {I : Type} → (G : Ctx I) → {s : I → Site} →
    (∀ i, Ladder W (s i) k) → (I → Nat) → Prop
  | 0,_,G,s,_,_ => G.Scene s W ∧ G.Small (fun i => (s i).p.h)
  | k+1,_,G,s,a,z =>
    G.Scene s W ∧ G.Spread (s:=s) (fun i => (a i).branch) z k ∧
    ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → _⦄ ⦃j : ∀ l, (a (f l)).branch.C.I⦄,
      Access G H f → H.Idx (fun l => (a (f l)).branch.tag (j l)) →
      roots k H (s:=fun l => (a (f l)).branch.sub W (j l)) (fun l => (a (f l)).next (j l))
        (fun l => z (f l))

abbrev Rooted (G : Ctx I) {W k : Nat} {s : I → Site} (a : ∀ i, Ladder W (s i) k) (z : I → Nat) :=
  roots k G a z

theorem Rooted.pull (u : G.Rooted a z) (v : Access G H f) :
    H.Rooted (s:=fun j => s (f j)) (fun j => a (f j)) (fun j => z (f j)) := by
  cases k with
  | zero => exact ⟨u.1.pull v,u.2.pull v⟩
  | succ k => exact ⟨u.1.pull v,u.2.1.pull v,fun ⦃_ _ _ _⦄ h => u.2.2 (v.comp h)⟩

theorem Rooted.scene (u : G.Rooted a z) : G.Scene s W := by cases k <;> exact u.1

end Planar.SCPU.Ctx
