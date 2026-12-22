module
public import Planar.SFrame

@[expose] public section

namespace Planar.SCPU
open Cell QFast
open SCPU.Sheet (record tag)
namespace Bank
variable {V : Type} {b : Book V} {x : Hub} {W H a : Nat} {k : Key}

def store (b : Book V) (x : Hub) :=
  Trie.array b.count (fun i => record (b.get i) (x.state i))
def full (b : Book V) (x : Hub) := pair (store b x) (Tree.store x.root)

structure Slots (b : Book V) (x : Hub) (W : Nat) : Prop where
  ok : ∀ i, i < b.count → (b.get i).Ok (x.state i)
  width : ∀ i, i < b.count → Sheet.Range (b.get i) (x.state i) W

structure Good (b : Book V) (x : Hub) (W : Nat) : Prop where
  ok : b.Ok x
  width : Slots b x W
  tree : Tree.bound x.root ≤ 1+b.count

theorem Slots.empty (q : b.valid H) (W : Nat) : Slots b b.emptyHub W :=
  ⟨fun i h => Page.init_ok (q i h).1,fun _ _ => Sheet.Range.start ..⟩

theorem Slots.same (r : Slots b x W) {y : Hub} (a : x.state = y.state) : Slots b y W :=
  ⟨fun i h => by rw [←a];exact r.ok i h, fun i h => by rw [←a];exact r.width i h⟩

theorem Good.start (q : b.valid H) (W : Nat) : Good b b.initial W := by
  refine ⟨Book.start q, (Slots.empty q W).same rfl,?_⟩
  refine Nat.le_trans (Ctx.plant_limit _ _ _ _ _ _ (Nat.zero_le _)).2 ?_
  omega

theorem Slots.put (x₁ : Slots b x W) (q : b.valid H) (h : b.has k)
    (f : Book.seen x k = none) (c : a ≤ W) : Slots b (b.putState x k a) W := by
  constructor
  · intro i u
    unfold Book.putState;dsimp only;split
    · rename_i e;subst i
      exact Page.valid_put (q _ u).1 (x₁.ok _ u) h.2 f _
    · exact x₁.ok i u
  · intro i u
    unfold Book.putState;dsimp only;split
    · rename_i e;subst i
      exact (x₁.width _ u).put h.2 c
    · exact x₁.width _ u

theorem Good.step (v : Good b x W) (q : b.valid H) (h : b.has k)
    (f : Book.seen x k = none) (c : a ≤ W) : Good b (b.step x k a) W := by
  refine ⟨v.ok.next q h f _, (v.width.put q h f c).same rfl,?_⟩
  refine Nat.le_trans (Ctx.change_limit ..).2 ?_
  have := v.tree;have := h.1;omega

end Bank

namespace Ctx

variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I}
    {A : I → Type} {e : (i : I) → A i → Nat} {b : (i : I) → Book (A i)}
    {x : I → Hub} {W j : I → Nat} {flag : I → Bool} {X : I → Pos}

theorem Small.cases {t : I → Nat} (p : I → Bool)
    (a : (G.on (fun i => p i = true)).Small (fun i => t i))
    (b₁ : (G.on (fun i => p i = false)).Small (fun i => t i)) : G.Small t := by
  obtain ⟨l,w⟩ := a
  obtain ⟨r,y⟩ := b₁
  refine ⟨l+r,fun i => ?_⟩
  cases h : p i
  · exact Nat.le_trans (y ⟨i,h⟩) (G.scale_mono (Nat.le_add_left ..) _)
  · exact Nat.le_trans (w ⟨i,h⟩) (G.scale_mono (Nat.le_add_right ..) _)

theorem Count.cases {t : I → Nat} (p : I → Bool)
    (a : (G.on (fun i => p i = true)).Count (fun i => t i))
    (b₁ : (G.on (fun i => p i = false)).Count (fun i => t i)) : G.Count t :=
  Small.cases (t:=fun i => bits (t i)) p a b₁

theorem PairId.sides (h : G.Test flag)
    (a : (G.on (fun i => flag i = true)).PairId (fun i => X i))
    (b₁ : (G.on (fun i => flag i = false)).PairId (fun i => X i)) : G.PairId X :=
  ⟨Ctx.sides h a.rep b₁.rep,Count.cases flag a.bound b₁.bound⟩

theorem PairId.none (G : Ctx I) : G.PairId (fun _ => none) :=
  ⟨G.null,Count.const _ 0⟩

structure Catalog (G : Ctx I) {A : I → Type} (e : (i : I) → A i → Nat)
    (b : (i : I) → Book (A i)) : Prop where
  count : G.Idx (fun i => (b i).count)
  volume : G.Count (fun i => (b i).volume)
  quiet : ∀ i j, (b i).count ≤ j → ∀ s, ((b i).get j).front s = none
  valid : ∀ i, ∃ h, (b i).valid h
  get : ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃j : J → Nat⦄,
    Access G H f → H.Idx j → (∀ w, j w < (b (f w)).count) →
    H.Sheet (A:=fun w => A (f w)) (fun w => e (f w)) (fun w => (b (f w)).get (j w))

theorem Catalog.pull (u : G.Catalog e b) (h : Access G H f) :
    H.Catalog (A:=fun j => A (f j)) (fun j => e (f j)) (fun j => b (f j)) :=
  ⟨u.count.pull h,u.volume.pull h,fun _ => u.quiet _,fun _ => u.valid _,
    fun ⦃_ _ _ _⦄ v => u.get (h.comp v)⟩

structure Pages (G : Ctx I) {A : I → Type} (e : (i : I) → A i → Nat)
    (b : (i : I) → Book (A i)) (x : I → Hub) (W : I → Nat) : Prop where
  info : G.Catalog e b
  scale : G.Count W
  rep : G.Fast (fun i => Bank.store (b i) (x i))
  lim : ∀ i, Bank.Slots (b i) (x i) (W i)

theorem Pages.pull (u : G.Pages e b x W) (h : Access G H f) :
    H.Pages (A:=fun j => A (f j)) (fun j => e (f j)) (fun j => b (f j))
      (fun j => x (f j)) (fun j => W (f j)) :=
  ⟨u.info.pull h,u.scale.pull h,u.rep.pull h,fun _ => u.lim _⟩

theorem Pages.page (u : G.Pages e b x W) (k : G.Idx j) (bound : ∀ i, j i < (b i).count) :
    G.PageState e (fun i => (b i).get (j i)) (fun i => (x i).state (j i)) W :=
  ⟨u.info.get (Access.refl G) k bound,u.scale,
    Fast.read (n:=fun i => (b i).count) (f:=fun i j => record ((b i).get j) ((x i).state j))
      u.rep k bound,fun i => (u.lim i).width _ (bound i),fun i => (u.lim i).ok _ (bound i)⟩

theorem Pages.source (u : G.Pages e b x W) (k : G.Idx j) :
    G.PairId (fun i => tag (e i) ((b i).source (x i) (j i))) := by
  apply PairId.sides (k.lt u.info.count)
  · exact ((u.pull (Access.use G _)).page (k.use Subtype.val)
      (fun i => of_decide_eq_true i.property)).front
  · apply PairId.same (PairId.none _)
    intro i
    have h : (b i).count ≤ j i := by simpa using i.property
    simp [Book.source,u.info.quiet _ _ h,tag]

theorem Pages.grid (u : G.Pages e b x W) : G.Grid (fun i => (b i).price (x i)) := by
  intro J H f j k h z _
  apply Num.same ((u.pull h).source z).col.int
  intro w
  dsimp only [Book.price]
  cases (b (f w)).source (x (f w)) (j w) <;> rfl

theorem Pages.active (u : G.Pages e b x W) : G.Probes (fun i => (b i).existsAt (x i)) := by
  intro J H f j h z
  apply Test.same ((u.pull h).source z).present
  intro w
  dsimp only [Book.existsAt]
  cases (b (f w)).source (x (f w)) (j w) <;> rfl

end Ctx
end Planar.SCPU
