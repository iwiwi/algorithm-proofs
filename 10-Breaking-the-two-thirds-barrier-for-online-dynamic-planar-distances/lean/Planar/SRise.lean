module
public import Planar.SGroup

@[expose] public section

noncomputable section
namespace Planar.SCPU
open Cell QCircuit QPiece Credit QQuota
open scoped Classical

namespace Shore
variable (a : Shore)
def state (P : a.Selection) := (Dict.fin a.g).record (fun u => a.locked u (P u))
def start := a.direct a.blank
end Shore

structure Rise where
  a : Shore
  P : a.Selection
  ok : a.Capped P
  e : a.D
  v : Nat
  legal : v ≤ a.d.fee
  up : a.d.b.w e ≤ v

namespace Rise
variable (r : Rise) (u : r.a.U) (x : r.a.R)
abbrev fresh := r.a.revised r.e r.v r.legal
abbrev next := r.a.replace r.e r.v r.legal r.P
abbrev keep := r.a.survivors r.e r.P
abbrev drop := r.a.lost r.e r.P
abbrev gain := r.a.gained r.e r.v r.legal r.P
abbrev owner := r.a.d.C.host r.e
abbrev cost := r.a.loadStep r.e r.v r.legal r.P
abbrev width := (r.a.d.a r.owner).marks.length
def budget (u : r.a.U) := r.a.d.patchSize (r.drop u) + r.width
def work (u : r.a.U) := r.fresh.bill u (r.keep u) (r.budget u)
def test (u : r.a.U) :=
  pair (r.a.flags r.e u) (r.a.d.batch (r.drop u))

theorem ok' : r.fresh.Capped r.next := r.fresh.capped _
theorem remains (h : r.keep u x) : r.next u x := r.a.kept _ _ _ _ _ _ r.up r.ok h
theorem keep_price (h : r.keep u x) (k : Nat) (l : k < r.a.len u) :
    r.a.price (r.a.sourceAt u k) (r.a.addr x) =
    r.fresh.price (r.fresh.sourceAt u k) (r.fresh.addr x) :=
  r.a.correct _ _ _ _ _ r.up h.2 _ (r.a.source_mem _ _ l)

theorem constant (h : r.keep u x) : r.a.vector u x = r.fresh.vector u x := by
  apply Trie.same
  intro i m
  exact congrArg nat (r.keep_price u x h i (List.mem_range.mp (List.mem_reverse.mp m)))

theorem dropped : r.drop u x ↔ r.P u x ∧ ¬r.keep u x := by
  unfold drop keep Shore.lost Shore.survivors QQuota.drop QQuota.keep
  grind
end Rise

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I}
    {a : I → Shore} {P : ∀ i, (a i).Selection} {u : ∀ i, (a i).U}
    {r : I → Rise} {g : ∀ i, (r i).a.U} {k : I → Nat}

structure Filed (G : Ctx I) (a : I → Shore) (P : ∀ i, (a i).Selection) : Prop where
  area : G.Coast a
  state : G.Fast (fun i => (a i).state (P i))

theorem Filed.pull (b : G.Filed a P) (h : Access G H f) :
    H.Filed (fun j => a (f j)) (fun j => P (f j)) := ⟨b.area.pull h,b.state.pull h⟩

theorem Filed.locked (b : G.Filed a P) (m : G.Source a u) :
    G.Locked a u (fun i => P i (u i)) :=
  ⟨⟨b.area,m⟩,(b.state.get m).same (fun i => (Dict.fin (a i).g).read _ (u i))⟩

structure Rising (G : Ctx I) (r : I → Rise) : Prop where
  data : G.Filed (fun i => (r i).a) (fun i => (r i).P)
  inspect : G.Inspector (fun i => (r i).a) (fun i => (r i).e)
  old : G.Depot (fun i => (r i).a.d)
  depot : G.Depot (fun i => (r i).fresh.d)
  area : G.Coast (fun i => (r i).fresh)
  owner : G.Tag (fun i => (r i).a.d) (fun i => (r i).owner)

theorem Rising.pull (b : G.Rising r) (h : Access G H f) : H.Rising (fun j => r (f j)) :=
  ⟨b.data.pull h,b.inspect.pull h,b.old.pull h,b.depot.pull h,b.area.pull h,Idx.pull b.owner h⟩

abbrev Group (G : Ctx I) (r : I → Rise) (g : ∀ i, (r i).a.U) :=
  G.Source (fun i => (r i).a) g

theorem Rising.signal (b : G.Rising r) (_m : G.Group r g)
    (w : G.Fast (fun i => (r i).a.flags (r i).e (g i))) :
    G.Checks (fun i => (r i).a) (fun i => (r i).a.alarm (r i).e (g i)) :=
  b.data.area.flags (u:=g) (e:=fun i => (r i).e) w

theorem Rising.dropped (b : G.Rising r) (m : G.Group r g)
    (w : G.Fast (fun i => (r i).a.flags (r i).e (g i))) :
    G.Checks (fun i => (r i).a) (fun i => (r i).drop (g i)) :=
  fun ⦃_ _ _ _⦄ h k => ((b.data.locked (u:=g) m).labels.checks h k).and (b.signal m w h k)

theorem Rising.test (b : G.Rising r) (m : G.Group r g) :
    G.Paid (fun i => (r i).test (g i)) (fun i => (r i).a.z^11) := by
  apply (b.inspect.flags (u:=g) m).bind
  let K := G.extend (fun i => (r i).a.flags (r i).e (g i))
  have h : Access G K id := (Access.refl _).ext
  have v := b.pull h
  have y := v.dropped (g:=g) (Idx.pull m h) K.here.right
  exact (K.here.right.paid _).pair (v.area.unit.pad
    ((v.old.family.batch y).weaken v.data.area.atlas.bound) (by decide : 9 ≤ 11))

end Ctx
end Planar.SCPU
