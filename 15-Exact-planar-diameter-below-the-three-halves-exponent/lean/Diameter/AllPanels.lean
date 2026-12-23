module

public import Diameter.RunPanel

@[expose] public section

/-!
# Skipping empty calls

Empty panels are included in the count. They pay for finding the target
set. The cost record also retains both bin counts for nonempty calls.
-/

namespace Diameter.Opening.Panel

open Planar.QCircuit Names

variable {X Y F U : Type} {G : Layout X Y} {u : Patch G} {face : Y → F}
  {n h f k A L : Nat} {o : Origin G} {r : Gallery u face n} {p : u.p.F}
  {δ : o.Point → o.Point → Int} {ht : X → Nat}

variable (S : G.Sphere face n h f) (tri : G.Tri) (ok : G.Loopless)
  (l : Panel r o p k) (a : Sizes) (clear : Clear a n h f k)
  (I : Index (Live o u) L) (back : Live o u → U)
  (gen : ∀ {m}, Cuts l.sites.b m → Meter (Sheets U m))
  (bonus : Reward o.Point) (v : Patch G)

def call (src : U → o.Point) : Meter (Records o.Point) :=
  let T := l.targets S v clear.room
  let body :=
    if present : 0 < T.out.n then
      if pos : 0 < l.sites.b then
        let g := l.grid a pos (l.site_room S clear)
        (l.run S tri ok a clear I back gen bonus src g.out T.out present).add (g.work+2)
      else ⟨[],1⟩
    else ⟨[],1⟩
  body.add (T.work+4)

def callPrice (L m j N A : Nat) (pay : Nat → Nat) :=
  l.targetCost v+4+(l.gridPrice+2+l.runPrice a L m j N A pay)

def WithPrice (L A : Nat) (pay : Nat → Nat) (w : Nat) :=
  ∃ m j N, m ≤ l.rim.m/a.T+1 ∧ j ≤ l.rim.m/a.micro+1 ∧
    m ≤ l.sites.b ∧ j ≤ l.sites.b ∧ N ≤ v.p.h ∧ w ≤ l.callPrice a v L m j N A pay

variable {a bonus} {src : U → o.Point} {pay : Nat → Nat}

theorem call_spec (data : Costs o δ bonus a ht n h) (fits : Fits a k h v.p.h A)
    (place : ∀ x, src (back x) = Live.place x) (names : l.Provides a gen src δ pay) :
    let w := l.call S tri ok a clear I back gen bonus v src
    Records.Valid (score δ bonus) w.out (coversPanel o r p v) ∧
      l.WithPrice a v L A pay w.work ∧ w.out.length ≤ L := by
  let T := l.targets S v clear.room
  have c : T.work ≤ l.targetCost v := l.targets_cost S _ _
  have blank (no : ∀ x y, ¬ coversPanel o r p v x y) :
      Records.Valid (score δ bonus) [] (coversPanel o r p v) ∧
      l.WithPrice a v L A pay (T.work+4+1) ∧ 0 ≤ L := by
    refine ⟨Records.empty no,⟨0,0,0,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,?_⟩,by omega⟩
    unfold callPrice
    omega
  dsimp only [call]
  split
  next present =>
    split
    next pos =>
      letI : Inhabited U := ⟨back (Live.port (l.sites.ix.val ⟨0,pos⟩))⟩
      let g := l.grid a pos (l.site_room S clear)
      obtain ⟨z,y,len⟩ := l.run_spec S tri ok clear I back gen g.out T.out present
        data fits place names
      exact ⟨z,⟨g.out.m,g.out.j,T.out.n,Cuts.count g.out.big,Cuts.count g.out.small,
        g.out.c.size,g.out.d.size,Target.size S.vertices T.out,
        Nat.add_le_add (Nat.add_le_add_right c _)
          (Nat.add_le_add (Nat.add_le_add_right (l.grid_cost ..) _) y)⟩,Nat.le_of_eq len⟩
    next none =>
      apply blank
      rintro x y ⟨inside,t,_⟩
      exact none (l.supported S data.metric data.faith (x:=x) t inside)
  next none =>
    apply blank
    rintro x y ⟨_,t,_⟩
    exact none (Nat.lt_of_le_of_lt (Nat.zero_le _) (T.out.ix.key t).isLt)

end Diameter.Opening.Panel
