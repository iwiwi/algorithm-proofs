module

public import Diameter.Price.Jobs

@[expose] public section

/-!
# One block of destinations against one ordered rim
-/

namespace Diameter.Price

open Planar.QCircuit Planar.Credit Meter

variable {X : Type} {n k : Nat} {I : Index X n} {H : Graph X} {x y : X} {c : Int}

variable {a : Zone X} {s : Table} {u t l r : Nat} {xs ys : List X} {z : Int}

def rectangle (I : Index X n) (a : Zone X) (xs ys : List X) : Meter (Action X) :=
  let d := differences I a xs ys
  ⟨fun s => cell I a s xs ys d.out,d.work+2⟩

def faceJobs (I : Index X n) (a : Zone X) (t u : Nat) (ys xs : List X) :=
  jobs (List.range (count t u)) fun i => rectangle I a (bin xs u i) ys

def rimJobs (I : Index X n) (a : Zone X) (t u : Nat) (ys : List X) :=
  jobs a.rims (faceJobs I a t u ys)

def zoneJobs (I : Index X n) (t u : Nat) (a : Zone X) :=
  jobs (List.range (count t u)) fun j => rimJobs I a t u (bin a.ports u j)

theorem face_spec (pos : 0 < u) (short : xs.length ≤ t) (I : Index X n) (a : Zone X)
    (ys : List X) (s : Table) (x : X) (z : Int) :
    Found ((faceJobs I a t u ys xs).out s).out x z ↔ Applies I a s xs ys x z := by
  simp only [faceJobs,jobs_spec,rectangle,cell_spec,Applies]
  rw [in_bins pos short x]
  grind

theorem rim_spec (pos : 0 < u) (sz : Zone.Small a r t l) (ok : Zone.Ordered I a)
    (ys : List X) (s : Table) (x : X) (z : Int) :
    Found ((rimJobs I a t u ys).out s).out x z ↔ Applies I a s a.ports ys x z := by
  rw [rimJobs,jobs_spec]
  constructor
  · rintro ⟨xs,m,h⟩
    obtain ⟨p,q⟩ := (face_spec pos (sz.each _ m) I a ys s x z).mp h
    exact ⟨(ok.cover x).mpr ⟨xs,m,p⟩,q⟩
  rintro ⟨m,q⟩
  obtain ⟨xs,d,p⟩ := (ok.cover x).mp m
  exact ⟨xs,d,(face_spec pos (sz.each _ d) I a ys s x z).mpr ⟨p,q⟩⟩

theorem zone_spec (pos : 0 < u) (sz : Zone.Small a r t l) (ok : Zone.Ordered I a) :
    OffersFor I (Zone.edge I a) (zoneJobs I t u a).out := by
  intro s x z
  rw [zoneJobs,jobs_spec]
  constructor
  · rintro ⟨j,_,e⟩
    obtain ⟨h,v,m,w⟩ := (rim_spec pos sz ok _ s x z).mp e
    exact ⟨_,_,⟨h,bin_sub a.ports u j m,rfl⟩,w⟩
  rintro ⟨v,c,⟨m,h,rfl⟩,w⟩
  obtain ⟨j,b,q⟩ := (in_bins pos sz.ports v).mp h
  exact ⟨j,b,(rim_spec pos sz ok _ s x z).mpr ⟨m,v,q,w⟩⟩

def zoneBuild (k u m l : Nat) :=
  setupFee (setupFee (setupFee (diffFee k u+2) m) l) m

def zoneUse (k u m l : Nat) :=
  useFee (useFee (useFee (cellFee k u*m+pairFee k u*u*u) m*l) l*m) m

theorem zone_build (cap : n ≤ 2^k) (I : Index X n) (u : Nat) (sz : Zone.Small a r t l) :
    (zoneJobs I t u a).work ≤ zoneBuild k u (count t u) l := by
  apply jobs_build (Nat.le_of_eq List.length_range)
  intro j _
  apply jobs_build sz.rims
  intro xs _
  apply jobs_build (Nat.le_of_eq List.length_range)
  intro i _
  exact Nat.add_le_add_right (differences_cost cap I a (bin_size ..) (bin_size ..)) _

theorem zone_use (cap : n ≤ 2^k) (u : Nat) (sz : Zone.Small a r t l) (ok : Zone.Ordered I a)
    (s : Table) :
    volume ((zoneJobs I t u a).out s) ≤ zoneUse k u (count t u) l := by
  apply jobs_run (Nat.le_of_eq List.length_range)
  intro j _
  apply jobs_run sz.rims
  intro xs m
  apply jobs_use (Nat.le_of_eq List.length_range)
  apply sum_bins (s:=s) (ok.lists _ m) (bin_sub _ u j) (bin_size ..)
  intro i _ p pay
  exact cell_cost cap I a s (bin_size ..) (bin_size ..) pay

def rapid (I : Index X n) (zs : List (Zone X)) (t u : Nat) :=
  let f := jobs zs (zoneJobs I t u)
  (settle I zs f.out (t*zs.length)).add (f.work+4)

def rapidFee (k r t l u N : Nat) :=
  let m := count t u
  setupFee (zoneBuild k u m l) N + 4 +
    (loopFee k (t*N) (useFee (zoneUse k u m l*N) N)+3+liftFee k r t N)

theorem rapid_spec {zs : List (Zone X)} (cap : n ≤ 2^k) (pos : 0 < u)
    (w : World I H zs) (safe : Safe H) (small : ∀ a ∈ zs, Zone.Small a r t l)
    (ord : ∀ a ∈ zs, Zone.Ordered I a) :
    let q := rapid I zs t u
    Feasible H (price I q.out) ∧ q.work ≤ rapidFee k r t l u zs.length := by
  have build := jobs_build (Nat.le_refl zs.length)
    (fun a m => zone_build cap I u (small a m))
  have good := jobs_correct (R:=Zone.edge I) (zs:=zs) (f:=zoneJobs I t u)
    (fun a m => zone_spec pos (small a m) (ord a m))
  have cost (s : Table) := jobs_run (f:=zoneJobs I t u) (Nat.le_refl zs.length) s
    (fun a m => zone_use cap u (small a m) (ord a m) s)
  obtain ⟨h,c⟩ := settle_spec cap w safe small (Nat.le_refl _) good cost
  exact ⟨h,Nat.add_le_add (Nat.add_le_add_right build _) c⟩

end Diameter.Price
