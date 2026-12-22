module
public import Planar.SRise

@[expose] public section

noncomputable section
namespace Planar.SCPU.Ctx
open Cell QCircuit QPiece Credit
open scoped Classical
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I}
    {r : I → Rise} {g : ∀ i, (r i).a.U} {k : I → Nat}

structure Moving (G : Ctx I) (r : I → Rise) (g : ∀ i, (r i).a.U) : Prop where
  now : G.Rising r
  tag : G.Group r g
  test : G.Fast (fun i => (r i).test (g i))

theorem Moving.pull (b : G.Moving r g) (h : Access G H f) :
    H.Moving (fun j => r (f j)) (fun j => g (f j)) :=
  ⟨b.now.pull h,Idx.pull b.tag h,b.test.pull h⟩

theorem Moving.old (b : G.Moving r g) :
    G.Locked (fun i => (r i).a) g (fun i => (r i).P (g i)) :=
  b.now.data.locked (u:=g) b.tag

theorem Moving.columns (b : G.Moving r g) :
    G.Columns (fun i => (r i).fresh) g (fun i => (r i).keep (g i)) := by
  have t := b.old.labels.columns
  refine ⟨⟨b.now.area,b.tag⟩,?_,?_⟩
  · exact fun ⦃_ _ _ _⦄ h k => (t.checks h k).and ((b.now.signal (g:=g) b.tag b.test.left) h k).neg
  · intro J H f x h m e
    exact (t.copy (x:=x) h m (fun i => (e i).1)).same (fun i => (r _).constant _ _ (e i))

theorem Moving.strike (b : G.Moving r g) (v : G.Idx k)
    (l : ∀ i, k i < (r i).a.len (g i)) :
    G.Paid (fun i => (r i).a.d.farm ((r i).keep (g i)) ((r i).a.sourceAt (g i) (k i)))
      (fun i => (r i).a.d.patchSize ((r i).drop (g i))) :=
  (b.old.labels.columns.issue b.now.old v l).remove
    (q:=fun i => (r i).drop (g i)) (r:=fun i => (r i).keep (g i))
    (fun _ _ h => h.1) (fun i => (r i).dropped (g i)) b.test.right (b.old.farm v l)

theorem Moving.rebuild (b : G.Moving r g) (v : G.Idx k)
    (l : ∀ i, k i < (r i).a.len (g i))
    (y : G.Fast (fun i => (r i).a.d.farm ((r i).keep (g i)) ((r i).a.sourceAt (g i) (k i)))) :
    G.Paid (fun i => (r i).fresh.d.farm ((r i).keep (g i)) ((r i).fresh.sourceAt (g i) (k i)))
      (fun i => (r i).width) := by
  have c := b.columns.issue b.now.depot v l
  exact Issued.replace (d:=fun i => (r i).a.d) (e:=fun i => (r i).e)
    (v:=fun i => (r i).v) (l:=fun i => (r i).legal) (p:=fun i => (r i).keep (g i))
    (s:=fun i => (r i).a.sourceAt (g i) (k i))
    c b.now.owner (fun i x h => (r i).keep_price _ x h _ (l i)) y

theorem Moving.farm (b : G.Moving r g) (v : G.Idx k)
    (l : ∀ i, k i < (r i).a.len (g i)) :
    G.Paid (fun i => (r i).fresh.d.farm ((r i).keep (g i)) ((r i).fresh.sourceAt (g i) (k i)))
      (fun i => (r i).budget (g i)) := by
  apply ((b.strike v l).le (fun _ => Nat.le_add_right ..)).bind
  let K := G.extend (fun i => (r i).a.d.farm ((r i).keep (g i)) ((r i).a.sourceAt (g i) (k i)))
  have h : Access G K id := (Access.refl _).ext
  exact ((b.pull h).rebuild (v.pull h) l K.here.right).le (fun _ => Nat.le_add_left ..)

theorem Moving.sprout (b : G.Moving r g) :
    G.Sprout (fun i => (r i).fresh) g (fun i => (r i).keep (g i)) (fun i => (r i).budget (g i)) :=
  ⟨b.columns,(fun i => (r i).remains (g i)),b.now.depot,
    fun ⦃_ _ _ _⦄ h v l => (b.pull h).farm v l⟩

theorem Rising.group (b : G.Rising r) (m : G.Group r g) :
    G.Paid (fun i => (r i).fresh.locked (g i) ((r i).next (g i)))
      (fun i => (r i).work (g i)) := by
  apply ((b.test (g:=g) m).le (fun i => (r i).fresh.setup_le (g i) _ _)).bind
  let K := G.extend (fun i => (r i).test (g i))
  have h : Access G K id := (Access.refl _).ext
  have y : K.Moving r g := ⟨b.pull h,Idx.pull m h,K.here.right⟩
  exact y.sprout.write

end Planar.SCPU.Ctx
