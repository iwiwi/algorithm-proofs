module
public import Planar.SSite

@[expose] public section

namespace Planar.SCPU.Ctx
open QCircuit QCircuit.Layout QPiece Cell RExtension
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I}
    {s : I → Site} {W : Nat} {w : ∀ i, (s i).Weight}
    {x : ∀ i, (s i).p.D} {t v : I → Nat}

structure Scene (G : Ctx I) (s : I → Site) (W : Nat) : Prop where
  survey : G.Survey (p:=fun i => (s i).p) (fun i => (s i).a)
  width : ∀ i, (s i).a.holes.length ≤ W
  marks : G.Fast (fun i => seq (fun x => nat ((s i).a.v x)) (s i).a.marks)
  darts : G.Roster (A:=fun i => (s i).p.D) (fun i => (s i).dart) (fun i => (s i).list)
  pad : G.Idx (fun i => (s i).pad)
  cap : G.Idx (fun i => (s i).cap)
  fee : G.Idx (fun i => (s i).fee)
  info : ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃e : ∀ j, (s (f j)).p.D⦄, Access G H f →
    H.Idx (fun j => (s (f j)).dart (e j)) →
    H.Idx (fun j => (s (f j)).a.v ((s (f j)).p.A.vertex (e j))) ∧
    H.Idx (fun j => (s (f j)).a.v ((s (f j)).p.A.End (e j))) ∧
    H.Idx (fun j => ((s (f j)).high W).low (e j))

theorem Scene.pull (a : G.Scene s W) (h : Access G H f) : H.Scene (fun i => s (f i)) W :=
  ⟨a.survey.pull h,fun _ => a.width _,a.marks.pull h,a.darts.pull h,a.pad.pull h,
    a.cap.pull h,a.fee.pull h,fun ⦃_ _ _ _⦄ t => a.info (h.comp t)⟩

theorem Scene.enlarged (a : G.Scene s W) :
    G.Idx (fun i => enlarge (s i).pad (s i).p.h (W*W)) :=
  a.pad.enlarge a.survey.h _

theorem Scene.scale (a : G.Scene s W) :
    G.Idx (fun i => Code.scale (enlarge (s i).pad (s i).p.h (W*W)) (s i).cap) :=
  (((Idx.const _ 2).mul a.cap).increment).mul a.enlarged

theorem Scene.size (a : G.Scene s W) (w : ∀ i, (s i).Weight) :
    G.PriceSize (fun i => (s i).large W (w i)) (fun i => (s i).fee) :=
  ⟨a.survey.h.2,a.enlarged.2,a.cap.2,a.fee.2⟩

theorem Scene.window (a : G.Scene s W)
    (p : G.Lookup (fun i => (s i).large W (w i))) :
    G.Window (fun i => (s i).pane (w i)) :=
  packedWindow a.survey a.pad W a.width p

theorem Scene.lookup (a : G.Scene s W) (u : ∀ i, (s i).legal (w i))
    (h : G.Fast (fun i => ((s i).large W (w i)).fullTable)) :
    G.Lookup (fun i => (s i).large W (w i)) := by
  intro J H f x y r p q m n
  exact ((a.size w).pull r).full (x:=x) (y:=y) (fun _ => u _) (h.pull r) p q m n

theorem Scene.endpoints (a : G.Scene s W) (u : ∀ i, (s i).legal (w i))
    (f : G.Expose (fun i => (s i).large W (w i)) t)
    (l : G.Bound (fun i => (s i).a.marks.length) t) : G.Expose (fun i => (s i).pane (w i)) t :=
  recoverEnds (b:=fun i => (s i).pane (w i)) a.pad a.survey.h W f (a.size w) u
    ⟨a.survey.name,a.marks⟩ l

structure Tariffs (G : Ctx I) {s : I → Site} (w : ∀ i, (s i).Weight) : Prop where
  cost : ∀ i, (s i).legal (w i)
  read : ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃e : ∀ j, (s (f j)).p.D⦄, Access G H f →
    H.Idx (fun j => (s (f j)).dart (e j)) → H.Idx (fun j => w (f j) (e j))

theorem Tariffs.pull (a : G.Tariffs (s:=s) w) (h : Access G H f) :
    H.Tariffs (s:=fun i => s (f i)) (fun i => w (f i)) :=
  ⟨fun _ => a.cost _,fun ⦃_ _ _ _⦄ q => a.read (h.comp q)⟩

theorem Scene.tariffs (a : G.Scene s W) (u : ∀ i, (s i).legal (w i))
    (h : G.Fast (fun i => (s i).raw (w i))) : G.Tariffs (s:=s) w := by
  refine ⟨u,?_⟩
  intro J H f e q v
  exact ⟨((h.pull q).get v).same (fun i => (s _).raw_read ..),
    (a.fee.2.pull q).mono (fun i => u _ _)⟩

theorem Tariffs.pack (z : G.Tariffs (s:=s) w) (a : G.Scene s W) :
    G.Paid (fun i => (s i).raw (w i)) (fun i => (s i).p.h) := by
  let U := Item (A:=fun i => (s i).p.D) (fun i => (s i).list)
  exact (a.darts.tabulate (fun i x => nat (w i x))
    (z.read (e:=fun i : U => i.x) a.darts.access a.darts.code).1).le
    (fun i => Nat.le_of_eq (s i).length)

theorem Scene.leaf (a : G.Scene s W) (z : G.Tariffs (s:=s) w) :
    G.Leaf (fun i => (s i).large W (w i)) (fun i => (s i).dart)
      (fun i => (s i).list) (fun i => (s i).fee) := by
  refine ⟨a.survey.name,a.darts,fun i => (s i).perm,a.size w,z.cost,?_⟩
  intro J H f e q v
  obtain ⟨x,y,h⟩ := a.info (e:=e) q v
  exact ⟨x,y,((z.read (e:=e) q v).mul (a.scale.pull q)).add h⟩


structure Service (G : Ctx I) (s : I → Site) (W : Nat) (w : ∀ i, (s i).Weight) (t : I → Nat) :
    Prop where
  scene : G.Scene s W
  window : G.Window (fun i => (s i).pane (w i))
  extra : G.Expose (fun i => (s i).pane (w i)) t

theorem Service.pull (a : G.Service s W w t) (h : Access G H f) :
    H.Service (fun i => s (f i)) W (fun i => w (f i)) (fun i => t (f i)) :=
  ⟨a.scene.pull h,a.window.pull h,a.extra.pull h⟩

theorem Scene.service (a : G.Scene s W) (z : G.Tariffs (s:=s) w)
    (h : G.Small (fun i => (s i).p.h)) : G.Service s W w t := by
  have m : G.Small (fun i => (s i).a.marks.length) := h.le (by
    intro i;rw [(s i).marks];exact Nat.le_trans (s i).p.visible (s i).p.mark_bound)
  have e := a.leaf z
  refine ⟨a,a.window ?_,a.endpoints z.cost ?_ (Bound.constant m)⟩
  · intro J H r x y f _ _ u v
    exact (e.pull f).distance (s:=x) (x:=y) (h.pull f) u v
  · intro J H r X u v l
    have y : H.EndPrices (fun i => (s (r i)).large W (w (r i))) X := by
      constructor
      · intro K M g x y b _ _ p q
        exact (e.pull (u.comp b)).distance (s:=x) (x:=y) (h.pull (u.comp b)) p q
      · intro K M g x y b _ _ p q
        exact (e.pull (u.comp b)).distance (s:=y) (x:=x) (h.pull (u.comp b)) q p
    exact y.build ⟨a.survey.name.pull u,a.marks.pull u⟩ (Bound.constant (m.pull u)) v l

theorem rawChange
    (h : G.Fast (fun i => (s i).raw (w i))) (d : G.Idx (fun i => (s i).dart (x i)))
    (k : G.Idx v) :
    G.Fast (fun i => (s i).raw ((s i).change (w i) (x i) (v i))) :=
  (h.put d k.1).same (fun i => (s i).raw_set ..)

end Planar.SCPU.Ctx
