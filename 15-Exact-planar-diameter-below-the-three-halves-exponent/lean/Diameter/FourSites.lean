module

public import Diameter.Contest

@[expose] public section

namespace Diameter.Polygon

abbrev TriangleQuery (F : Type) := Nat → Nat → Nat → Meter F
abbrev Corners (F V : Type) := F → Meter (V × V × V)

variable {V D F : Type}

def has (i j k a : Nat) : Prop := i = a ∨ j = a ∨ k = a

instance (i j k a : Nat) : Decidable (has i j k a) := by unfold has; infer_instance

def survives (w : Scores V) (corners : Corners F V) (u : F) (a b c d : Nat) :
    Meter Bool :=
  let pts := corners u
  let i := contest w pts.out.1 [a,b,c,d]
  let j := contest w pts.out.2.1 [a,b,c,d]
  let k := contest w pts.out.2.2 [a,b,c,d]
  ⟨decide (has i.out j.out k.out a ∧ has i.out j.out k.out b ∧ has i.out j.out k.out c),
    pts.work+i.work+j.work+k.work+1⟩

def diagonal (w : Scores V) (corners : Corners F V) (find : TriangleQuery F) : Test :=
  fun a b c d => (find a b c).next fun u => survives w corners u a b c d

namespace Disk

variable {B : Disk V D F} {w : Scores V} {fee a b c d rate : Nat}
    {corners : Corners F V} {u : F} {find : TriangleQuery F}

def CornerData (B : Disk V D F) (corners : Corners F V) (fee : Nat) :=
  ∀ u, ∀ h : u ≠ B.out,
  let t := B.inside u h
  (corners u).out = (B.A.vertex t.x,B.A.vertex t.y,B.A.vertex t.z) ∧
    (corners u).work ≤ fee

def Locates (B : Disk V D F) (find : TriangleQuery F) (rate : Nat) :=
  ∀ a b c, a < b → b < c → c < B.m →
    (find a b c).out ≠ B.out ∧
    Bright B.A B.face (B.color (three a b c)) (find a b c).out a b c ∧
    (find a b c).work ≤ rate

theorem survives_spec (data : Available B w fee) (pts : CornerData B corners fee)
    (ab : a < b) (bc : b < c) (cd : c < d) (dm : d < B.m) (h : u ≠ B.out) :
    ((survives w corners u a b c d).out = true ↔
      Bright B.A B.face (B.color (four a b c d)) u a b c) ∧
    (survives w corners u a b c d).work ≤ 25*fee+28 := by
  obtain ⟨eq,cost⟩ := pts u h
  let t := B.inside u h
  change (corners u).out = (B.A.vertex t.x,B.A.vertex t.y,B.A.vertex t.z) at eq
  obtain ⟨x,i⟩ := contest_four data ab bc cd dm (B.A.vertex t.x)
  obtain ⟨y,j⟩ := contest_four data ab bc cd dm (B.A.vertex t.y)
  obtain ⟨z,k⟩ := contest_four data ab bc cd dm (B.A.vertex t.z)
  simp only [survives,eq,x,y,z,decide_eq_true_eq,Bright,seen_iff t]
  exact ⟨by rfl,by omega⟩

theorem diagonal_spec (data : Available B w fee) (pts : CornerData B corners fee)
    (query : Locates B find rate) :
    Diagonal B.m B.faces (diagonal w corners find) (rate+25*fee+29) := by
  intro a b c d ab bc cd dm
  obtain ⟨ne,tri,work⟩ := query a b c ab bc (by omega)
  obtain ⟨ok,bound⟩ := survives_spec data pts ab bc cd dm ne
  simp only [diagonal,Meter.next_out,Meter.next_work]
  have S := four_live ab bc cd dm
  refine ⟨ok.trans ⟨fun hit => ⟨S,_,ne,hit⟩,?_⟩,by omega⟩
  rintro ⟨_,v,nv,t⟩
  have eq := B.same ab bc S (three_live ab bc (by omega)) nv ne t tri
  rwa [eq] at t

def all (m : Nat) : Set := fun j => j < m

theorem graph (data : Available B w fee) (pts : CornerData B corners fee)
    (query : Locates B find rate) :
    let list := edges (diagonal w corners find) B.m
    (∀ i j, (i,j) ∈ list.out ↔ B.links (all B.m) i j) ∧
    list.out.length ≤ 2*B.m ∧
    list.work ≤ B.m*(depth (B.m-1)*(6*(rate+25*fee+29)+12)+1) +
      2*B.m + depth (B.m-1)+1 := by
  obtain ⟨ok,num,time⟩ := edges_spec (B.complex.family (diagonal_spec data pts query))
  refine ⟨fun i j => (ok i j).trans ?_,num,time⟩
  by_cases zero : B.m = 0
  · constructor
    · rintro ⟨_,_,_⟩; omega
    intro e
    have lt : j < B.m := (B.ends e).2.2
    omega
  have eq : segment 0 (B.m-1) = all B.m := by
    funext i
    apply propext
    unfold segment all
    omega
  simp only [eq]
  exact ⟨fun h => h.2.2,fun e => ⟨(B.ends e).2.1,(B.ends e).2.2,e⟩⟩

end Disk
end Diameter.Polygon
