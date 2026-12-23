module

public import Diameter.FaceLists

@[expose] public section

namespace Diameter.Trees

open Planar.QCircuit Cluster Climb TimeLine Polygon

variable {V D F : Type} {B : Disk V D F} {a : Faces D F} {t : B.A.Tree}
  {K : D → Nat} {k l r h n i : Nat} {o : Nat → D}
  {jobs : Parents V D} {pick : Nat → Meter Nat}

/-- The collection of versions may contain many different choices
of fan lengths. For each queried apex exactly one version is used. -/
structure Family (B : Disk V D F) (o : Nat → D) (jobs : Parents V D)
    (pick : Nat → Meter Nat) (l r : Nat) : Prop where
  present : ∀ i, l ≤ i → i < r → ∃ t : B.A.Tree,
    Scheduled t jobs i ∧ Exterior B t (o i)
  chosen : ∀ j, j < B.m → let i := (pick j).out
    l ≤ i ∧ i < r ∧ ∃ t : B.A.Tree, Scheduled t jobs i ∧ Exterior B t (o i) ∧ Rooted B j t

def convert (K : D → Nat) (rev : D → D) (h l r : Nat) (a : Faces D F)
    (jobs : Parents V D) :=
  (Masks.convert K h l r a.rows (exclude rev jobs)).add
    (4*a.names.length + 5*jobs.length+3)

theorem correct_at (key : Keys K k) (fit : Fits B a) (p : Scheduled t jobs i)
    (ex : Exterior B t (o i)) (lo : l ≤ i) (hi : i < r) (height : r-l ≤ 2^h) :
    Census B t (o i) (now i (convert K B.A.rev h l r a jobs).out) := by
  obtain ⟨b,w,vs,pair,root,star,list,only,perm⟩ := census key fit p ex
  have c := (Masks.convert_spec key fit.small (exclude B.A.rev jobs)
    (show l < r by omega) height).1.2 i lo hi
  exact ⟨b,w,vs,pair,root,star,list,only,c.trans perm⟩

theorem stream (key : Keys K k) (fit : Fits B a) (p : Family B o jobs pick l r)
    (height : r-l ≤ 2^h) (faces : B.f ≤ 2^n) (cap : B.n < 2^n) :
    Streams B o (simple B.A jobs) (convert K B.A.rev h l r a jobs).out pick n l r := by
  constructor
  · exact faces
  · intro i lo hi
    obtain ⟨t,atT,ex⟩ := p.present i lo hi
    exact ⟨t,correct_at key fit atT ex lo hi height⟩
  intro j hj
  obtain ⟨lo,hi,t,atT,ex,rt⟩ := p.chosen j hj
  exact ⟨lo,hi,t,rt,fun x => Nat.lt_of_le_of_lt (depth_bound t B.S.vertices x) cap,
    atT.complete,correct_at key fit atT ex lo hi height⟩

def volume (h len f q : Nat) := f+buildCost h len (2*q)

def convertCost (h k len f q : Nat) :=
  4*f+5*q+3+volume h len f q * Masks.cost k h

theorem convert_cost (key : Keys K k) (fit : Fits B a) (lt : l < r) (height : r-l ≤ 2^h)
    (jobs : Parents V D) :
    let z := convert K B.A.rev h l r a jobs
    z.work ≤ convertCost h k (r-l) B.f jobs.length ∧
    z.out.length ≤ volume h (r-l) B.f jobs.length := by
  obtain ⟨_,len,work⟩ := Masks.convert_spec key fit.small (exclude B.A.rev jobs) lt height
  have m := TimeLine.changes_bound l r (exclude B.A.rev jobs)
  rw [exclude_length] at m
  have n := fit.len
  have p : a.names.length ≤ B.f := by simpa [Faces.rows] using n
  have high : units h l r a.rows.length (exclude B.A.rev jobs) ≤
      volume h (r-l) B.f jobs.length := by
    have := Nat.mul_le_mul_left h (show 18*TimeLine.changes l r (exclude B.A.rev jobs) ≤
      36*(2*jobs.length) by omega)
    rw [units,volume,buildCost,exclude_length]
    omega
  have := Nat.le_trans work (Nat.mul_le_mul_right (Masks.cost k h) high)
  refine ⟨?_,Nat.le_trans len high⟩
  rw [convert,Meter.add_work,convertCost]
  omega

structure Books (V D F : Type) where
  primal : Climb.Atlas V
  dual : Cluster.Atlas D F

def ends (A : Layout V D) : Ends D V := fun d => ⟨(A.vertex d,A.End d),2⟩

def prepFee (h v d n len f q : Nat) :=
  convertCost h d len f q + 3*q+3 + buildCost h len q * (perLayer n v h+6) +
    buildCost h len (volume h len f q) * overhead d n

theorem mono {x y : Nat} (le : x ≤ y) (h len : Nat) :
    buildCost h len x ≤ buildCost h len y := by
  have := Nat.mul_le_mul_left h (Nat.mul_le_mul_left 36 le)
  unfold buildCost
  omega

variable {v fee : Nat} {U : V → Nat} {P : Ports D}

theorem proper_keys (p : Proper P k) : Keys P.key k := ⟨p.size,p.one⟩

variable [DecidableEq D] [DecidableEq V]

def build (A : Layout V D) (U : V → Nat) (P : Ports D) (n h l r : Nat)
    (a : Faces D F) (jobs : Parents V D) : Meter (Books V D F) :=
  let z := convert P.key A.rev h l r a jobs
  let p := assemble U n h l r [] (simple A jobs)
  let c := prepare P n h l r [] z.out
  ⟨⟨p.out,c.out⟩,z.work+3*jobs.length+3+p.work+c.work⟩

def query (A : Layout V D) (out : F) (m : Nat) (U : V → Nat)
    (a : Faces D F) (z : Books V D F) (pick : Nat → Meter Nat) (w : Scores V) :=
  diagram m (primalAt U z.primal pick) z.dual w (ends A) (a.corners A) out

omit [DecidableEq V] in
theorem build_spec (vert : Keys U v) (proper : Proper P k) (rev : P.rev = B.A.rev)
    (fit : Fits B a) (p : Family B o jobs pick l r)
    (lt : l < r) (height : r-l ≤ 2^h) (faces : B.f ≤ 2^n) (cap : B.n < 2^n) :
    (build B.A U P n h l r a jobs).work ≤ prepFee h v k n (r-l) B.f jobs.length := by
  have key := proper_keys proper
  have s := stream key fit p height faces cap
  have d := s.across rev
  obtain ⟨w,m⟩ := convert_cost key fit lt height jobs
  have primal := primal_cost vert lt n h (simple B.A jobs)
  rw [simple,List.length_map] at primal
  have dual := Nat.le_trans (whole_cost proper lt d h)
    (Nat.mul_le_mul_right _ (mono m h (r-l)))
  dsimp only [build,prepFee]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right w _) _) primal)
    dual

theorem query_spec (vert : Keys U v) (proper : Proper P k) (rev : P.rev = B.A.rev)
    (fit : Fits B a) (p : Family B o jobs pick l r)
    (height : r-l ≤ 2^h) (faces : B.f ≤ 2^n) (cap : B.n < 2^n)
    (cost : pathCost h v n ≤ 6*fee+8) (min : 4 ≤ fee)
    (serve : ∀ j, j < B.m → (pick j).work+h+2 ≤ fee)
    {w : Scores V} (data : B.Available w fee) :
    let z := query B.A B.out B.m U a (build B.A U P n h l r a jobs).out pick w
    (∀ i j, (i,j) ∈ z.out ↔ B.links (Disk.all B.m) i j) ∧
    z.out.length ≤ 2*B.m ∧ z.work ≤ diagramCost B.m n h n fee :=
  indexed_diagram (stream (proper_keys proper) fit p height faces cap) vert proper rev
    height cost serve data (fun _ => ⟨rfl,by show 2 ≤ fee; omega⟩) (fit.correct min)

end Diameter.Trees
