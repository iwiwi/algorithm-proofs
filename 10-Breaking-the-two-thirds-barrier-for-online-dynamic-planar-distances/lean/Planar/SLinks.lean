module
public import Planar.SScene

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell QPiece
open scoped Classical

variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I}
  {s : I → Site} {q : ∀ i, Branch (s i)} {W : Nat} {t : I → Nat}
  {j : ∀ i, (q i).C.I} {e : ∀ i, (s i).p.D}
  {w : ∀ i, (s i).Weight} {B : ∀ i, (q i).Storage}

structure Links (G : Ctx I) {s : I → Site} (q : ∀ i, Branch (s i)) : Prop where
  children : G.Roster (A:=fun i => (q i).C.I) (fun i => (q i).tag) (fun i => (q i).children)
  length : G.Count (fun i => (q i).C.len)
  dim : G.Idx (fun i => (q i).C.dimension)
  owner : ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃e : ∀ j, (s (f j)).p.D⦄,
    Access G H f → H.Idx (fun j => (s (f j)).dart (e j)) →
      H.Idx (fun j => (q (f j)).tag ((q (f j)).owner (e j)))
  loc : ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃x : ∀ j, (s (f j)).p.V⦄,
    Access G H f → H.Idx (fun j => (s (f j)).a.v (x j)) →
      H.Idx (fun j => (q (f j)).tag ((q (f j)).loc (x j)))

theorem Links.pull (u : G.Links q) (a : Access G H f) :
    H.Links (s:=fun j => s (f j)) (fun j => q (f j)) :=
  ⟨u.children.pull a,u.length.pull a,u.dim.pull a,fun ⦃_ _ _ _⦄ h => u.owner (a.comp h),
    fun ⦃_ _ _ _⦄ h => u.loc (a.comp h)⟩

theorem Links.sub (u : G.Links q) (a : G.Scene s W) (z : G.Tariffs (s:=s) w)
    (k : G.Idx (fun i => (q i).tag (j i))) :
    G.Tariffs (s:=fun i => (q i).sub W (j i)) (fun i => (q i).price (w i) (j i)) := by
  refine ⟨fun i => (q i).legal W (z.cost i) _,?_⟩
  intro J H f e h v
  let d := fun i => ((q (f i)).C.atChild (j (f i))).d (e i)
  have r := u.owner (e:=d) h v
  have p := z.read (e:=d) h v
  apply (Idx.choose (r.eq (k.pull h)) p (a.fee.pull h)).same
  intro i
  have one := (q (f i)).inj
  simp only [Branch.price,Division.localPrice,d,Branch.owner,decide_eq_true_eq]
  split
  · rename_i h;rw [ite_eq_left (one _ _ h)]
  · rename_i h;rw [ite_eq_right (fun z => h (congrArg (q (f i)).tag z))]

theorem Links.build (u : G.Links q) (w : ∀ i, (s i).Weight)
    (B : ∀ i, (q i).Storage) (cost : ∀ i, (q i).C.I → Nat)
    (h : (G.atKey (A:=fun i => (q i).C.I) (fun i => (q i).tag) (fun i => (q i).children)).Paid
      (fun v => B v.i v.x ((q v.i).price (w v.i) v.x)) (fun v => cost v.i v.x)) :
    G.Paid (fun i => (q i).childrenAt (B i) (w i))
      (fun i => (q i).C.len + Credit.total (cost i) (q i).children) :=
  (u.children.build (fun i j => B i j ((q i).price (w i) j)) cost h).le
    (fun i => Nat.add_le_add_right (Nat.le_of_eq (q i).length) _)

abbrev Contents (G : Ctx I) {s : I → Site} (q : ∀ i, Branch (s i))
    (B : ∀ i, (q i).Storage) (w : ∀ i, (s i).Weight) :=
  G.Fast (fun i => (q i).childrenAt (B i) (w i))

theorem Contents.pull (u : G.Contents q B w) (h : Access G H f) :
    H.Contents (s:=fun j => s (f j)) (fun j => q (f j)) (fun j => B (f j)) (fun j => w (f j)) :=
  Fast.pull u h

theorem Contents.read (u : G.Contents q B w) (k : G.Idx (fun i => (q i).tag (j i))) :
    G.Fast (fun i => B i (j i) ((q i).price (w i) (j i))) :=
  (u.get k).same (fun i => (q i).read ..)

theorem Contents.update (W : Nat) (u : G.Contents q B w)
    (k : G.Idx (fun i => (q i).tag ((q i).owner (e i)))) (v : I → Nat)
    (z : G.Paid (fun i => B i ((q i).owner (e i))
      (((q i).sub W ((q i).owner (e i))).change ((q i).price (w i) ((q i).owner (e i)))
        ((q i).edge (e i)) (v i))) t) :
    G.Paid (fun i => (q i).childrenAt (B i) ((s i).change (w i) (e i) (v i))) t :=
  z.finish ((((Fast.ext u _).put (k.ext _) (localVal ..))).same (fun i => (q i).update W _ _ _ _))

end Planar.SCPU.Ctx
