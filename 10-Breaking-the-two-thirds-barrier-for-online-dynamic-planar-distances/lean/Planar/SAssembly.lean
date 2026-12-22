module
public import Planar.SLadder

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell QPiece

variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I}
   {W k : Nat} {s : I → Site} {q : ∀ i, Branch (s i)}
   {a : ∀ i, Ladder W (s i) (k+1)} {z t : I → Nat} {w : ∀ i, (s i).Weight}

structure Assembly (G : Ctx I) {s : I → Site} (W : Nat) (q : ∀ i, Branch (s i))
    (w : ∀ i, (s i).Weight) (t : I → Nat) : Prop where
  scene : G.Scene s W
  links : G.Links q
  legal : ∀ i, (s i).legal (w i)
  service : ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃j : ∀ l, (q (f l)).C.I⦄,
    Access G H f → H.Idx (fun l => (q (f l)).tag (j l)) →
    H.Service (fun l => (q (f l)).sub W (j l)) W
      (fun l => (q (f l)).price (w (f l)) (j l)) (fun l => t (f l))

theorem Assembly.pull (p : G.Assembly W q w t) (u : Access G H f) :
    H.Assembly (s:=fun j => s (f j)) W (fun j => q (f j))
      (fun j => w (f j)) (fun j => t (f j)) :=
  ⟨p.scene.pull u,p.links.pull u,fun _ => p.legal _,fun ⦃_ _ _ _⦄ h => p.service (u.comp h)⟩

abbrev Assembly.deck (p : G.Assembly W q w t) (i : I) := (q i).deck W (w i) (p.legal i)

theorem Assembly.family (p : G.Assembly W q w t) : G.Family p.deck := by
  refine ⟨p.scene.size w,p.scene.survey.name,p.links.children,p.links.length,p.links.dim,
    fun ⦃_ _ _ _⦄ h => p.links.loc h,?_⟩
  intro J H f j u m
  have r := p.service (j:=j) u m
  exact ⟨r.window,r.scene.marks⟩

theorem Assembly.each (p : G.Assembly W q w t) : G.ExposeEach p.deck t :=
  fun ⦃_ _ _ j⦄ u m => (p.service (j:=j) u m).extra

theorem Assembly.whole (p : G.Assembly W q w t)
    (h : G.Bound (fun i => (q i).C.len+(q i).C.dimension) t) (v : G.Count t) :
    G.Ready p.deck (fun _ => []) t :=
  p.family.ready h v

theorem Assembly.matrix (p : G.Assembly W q w t)
    (h : G.Bound (fun i => (q i).C.len+(q i).C.dimension) t) (v : G.Count t) :
    G.Paid (fun i => ((s i).large W (w i)).fullTable)
      (fun i => (t i+1)*(s i).a.marks.length) :=
  (p.whole h v).fullTable ⟨p.scene.survey.name,p.scene.marks⟩

theorem Assembly.expose (p : G.Assembly W q w t)
    (h : G.Bound (fun i => (q i).C.len+(q i).C.dimension) t) (v : G.Count t) :
    G.Expose (fun i => (s i).pane (w i)) t :=
  p.scene.endpoints p.legal
    (p.family.expose p.each ⟨p.scene.survey.name,p.scene.marks⟩ h v) (p.whole h v).marks

theorem Assembly.serviceAt (p : G.Assembly W q w t)
    (h : G.Bound (fun i => (q i).C.len+(q i).C.dimension) t) (v : G.Count t)
    (m : G.Fast (fun i => ((s i).large W (w i)).fullTable)) :
    G.Service s W w t :=
  ⟨p.scene,p.scene.window (p.scene.lookup p.legal m),p.expose h v⟩

theorem Service.weaken (u : G.Service s W w t) {v} (h : G.Bound t v) :
    G.Service s W w v := by
  refine ⟨u.scene,u.window,?_⟩
  intro J H r X a l b
  exact (u.extra (X:=X) a l b).weaken (h.pull a)

theorem Rooted.branch (u : G.Rooted a z) : G.Spread (fun i => (a i).branch) z k := u.2.1

theorem Rooted.child (u : G.Rooted a z) {j : ∀ l, (a (f l)).branch.C.I}
    (v : Access G H f) (m : H.Idx (fun l => (a (f l)).branch.tag (j l))) :
    H.Rooted (s:=fun l => (a (f l)).branch.sub W (j l)) (fun l => (a (f l)).next (j l))
      (fun l => z (f l)) := u.2.2 (j:=j) v m

theorem Rooted.serve {a : ∀ i, Ladder W (s i) k} (u : G.Rooted a z)
    (d : G.UnitSize z) (p : ∀ i, (s i).legal (w i))
    (r : G.Fast (fun i => (a i).store (w i))) :
    G.Service s W w (fun i => z i^(k+1)) := by
  induction k generalizing I with
  | zero =>
    exact u.scene.service (u.scene.tariffs p (r.same (fun i => (a i).start _))) u.2
  | succ k ih =>
    have m := r.same (fun i => (a i).step (w i))
    have x : G.Contents (s:=s) (fun i => (a i).branch) (fun i => (a i).kids) w := m.right
    have e : G.Assembly W (fun i => (a i).branch) w (fun i => z i^(k+2)) := by
      refine ⟨u.scene,u.branch.links,p,?_⟩
      intro J H f j l n
      have q := ih (s:=fun i : J => (a (f i)).branch.sub W (j i)) (u.child (j:=j) l n) (d.pull l) (w:=fun i : J =>
        (a (f i)).branch.price (w (f i)) (j i))
        (fun i : J => (a (f i)).branch.legal W (p (f i)) (j i)) ((x.pull l).read (j:=j) n)
      exact q.weaken (Bound.le _ (fun i => d.le _ _ (by omega) (f i)))
    exact e.serviceAt (u.branch.cost d) (d.count.pow _) m.left

end Planar.SCPU.Ctx
