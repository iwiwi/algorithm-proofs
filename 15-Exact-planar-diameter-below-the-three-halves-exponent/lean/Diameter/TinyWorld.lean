module

public import Diameter.Auxiliary
public import Diameter.Wide

@[expose] public section

/-!
# A world of tiny data from any final layer of a hierarchy
-/

namespace Diameter.Tiny

open Planar.QCircuit Opening Carve

variable {X Y F : Type} {A : Layout X Y} {face : Y → F} {n h f : Nat}
  {z W k B : Nat} {ht : X → Nat} {o : Origin A} {u root : Patch A}
  {xs : List (Patch A)} {δ : o.Point → o.Point → Int}

theorem picture (S : A.Sphere face n h f) (faith : o.Exact) (metric : Realizes o.original δ) :
    Nonempty (PlanarImage δ) := by
  obtain ⟨d,p⟩ := (reachable S.toValid o.w).matrix (by
    rintro _ _ _ ⟨e,_,_,rfl⟩;exact o.pos _)
  exact ⟨⟨_,_,_,A,face,n,h,f,S,_,d,p,drawn S.toValid _,Subtype.val,
    fun x y => (Origin.padded faith (metric x y)).agree (p _ _)⟩⟩

variable [DecidableEq o.Point]

theorem through (room : u.p.n+u.p.h < 2^k) (x y c) (q : (make o u k).out.graph x y c) :
    internal o u x y c := by
  obtain ⟨l,r,e⟩ := q
  have d := computed o u room ((members ..).mp l) ((members ..).mp r)
  obtain ⟨i,rfl⟩ := Live.full _ ((members ..).mp l)
  obtain ⟨j,rfl⟩ := Live.full _ ((members ..).mp r)
  subst c
  exact (present ..).mpr ((shortest ..).mp d).1

theorem valid (faith : o.Exact) (room : u.p.n+u.p.h < 2^k) :
    Data.Valid o.original (make o u k).out := by
  refine ⟨fun x p => (members ..).mpr (portInside o u x p),
    fun x m => portExists o u _ ((members ..).mp m),?_,?_⟩
  · intro x y c h
    exact faith _ _ _ (lift o u x y c (through room _ _ _ h))
  intro x l y r
  have d := computed o u room ((members ..).mp l) ((members ..).mp r)
  exact ⟨.one ⟨l,r,rfl⟩,fun _ p => d.2 _ (p.lift (through room))⟩

theorem sized (grade : Graded o W ht) (room : u.p.n+u.p.h < 2^k)
    (small : u.p.h ≤ z) (num : u.p.marks+1 ≤ B) :
    Data.Size (make o u k).out z B (radius z W) := by
  have t := Nat.le_trans (howMany o u) (Nat.le_trans u.p.vertices small)
  refine ⟨?_,Nat.le_trans (portCount o u) num,?_,fun _ _ => Nat.add_le_add_left
    (Nat.mul_le_mul_left _ t) _⟩
  · simpa only [make,List.length_map] using t
  intro x l y r
  have a := (members ..).mp l
  have b := (members ..).mp r
  obtain ⟨c,p,h⟩ := nearby grade small a b
  exact Int.le_trans ((computed o u room a b).2 _ (.one p)) h

def pack (o : Origin A) [DecidableEq o.Point] (xs : List (Patch A)) (k : Nat) :=
  Wide.build xs (fun u => make o u k)

theorem member {d : Data o.Point} :
    d ∈ (pack o xs k).out ↔ ∃ u ∈ xs, (make o u k).out = d := Wide.mem

theorem boundary_included {x : o.Point} (occ : Mark xs x.val) :
    terminal (pack o xs k).out x := by
  obtain ⟨u,m,b⟩ := occ
  exact ⟨_,member.mpr ⟨u,m,rfl⟩,List.mem_append_left _ ((marked o u x).mpr b)⟩

theorem world (S : A.Sphere face n h f) (faith : o.Exact)
    (room : h+h < 2^k) (full : ∀ x, root.inside x) (kept : ∀ e, root.kept e)
    (q : Family root xs) : World o.original (pack o xs k).out := by
  have cap (u : Patch A) : u.p.n+u.p.h < 2^k := by
    have := dart_bound u S.darts
    have := u.p.vertices
    omega
  constructor
  · intro d m
    obtain ⟨u,_,rfl⟩ := member.mp m
    exact valid faith (cap u)
  · intro x
    obtain ⟨u,m,t⟩ := q.vertices _ (full x.val)
    exact ⟨_,member.mpr ⟨u,m,rfl⟩,(members ..).mpr t⟩
  · rintro x y c ⟨e,a,_,r,w,l⟩
    obtain ⟨u,m,t⟩ := q.darts _ (kept e)
    have j := includeArc o u (x:=x) (y:=y) (c:=c) ⟨e,a,t,r,w,l⟩
    obtain ⟨b,h⟩ := inside o u x y c j
    refine ⟨_,.one ⟨_,member.mpr ⟨u,m,rfl⟩,(members ..).mpr b,(members ..).mpr h,rfl⟩,?_⟩
    exact (computed o u (cap u) b h).2 _ (.one j)
  intro a l b r x i j t
  obtain ⟨v,vl,rfl⟩ := member.mp l
  obtain ⟨w,wr,rfl⟩ := member.mp r
  by_cases e : v = w
  · rw [e]
  have m := (meets q.separate vl wr e _ ((members ..).mp i) ((members ..).mp j)).1
  exact (t (List.mem_append_left _ ((marked ..).mpr m))).elim

end Diameter.Tiny
