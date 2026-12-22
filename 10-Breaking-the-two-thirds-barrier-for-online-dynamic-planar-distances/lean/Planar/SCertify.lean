module
public import Planar.SBeacon

@[expose] public section

namespace Planar.SCPU
open QPiece QCircuit QCircuit.Layout QFast Cell

namespace Deck
variable (d : Deck) (L : List d.V) (x y : d.V)
abbrev plain := d.C.visible (Division.noneShown d.b.p)
def good := ∀ s ∈ L, Via d.b.cost y s x
noncomputable def certify := d.report (d.want [x]) L x
noncomputable def outOf := d.forward (d.want [x]) x
noncomputable def into := d.reverse (d.want [x]) x

theorem enlarge {y} (h : d.plain y) (X : List d.V) : d.C.visible (d.want X) y :=
  h.imp_left False.elim
theorem self : d.C.visible (d.want [x]) x := .inl List.mem_cons_self
theorem port {x} (h : d.b.p.active x) : d.plain x := d.C.inherited _ h
end Deck

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I}
    {d : I → Deck} {L : ∀ i, List (d i).V} {t : I → Nat} {x y : ∀ i, (d i).V}

structure OpenMap (G : Ctx I) (d : I → Deck) (t : I → Nat) : Prop where
  family : G.Family d
  expose : G.ExposeEach d t
  bound : G.Bound (fun i => (d i).C.len+(d i).C.dimension) t
  count : G.Count t
  ceiling : G.Idx (fun i => (d i).ceiling)

theorem OpenMap.pull (u : G.OpenMap d t) (h : Access G H f) :
    H.OpenMap (fun j => d (f j)) (fun j => t (f j)) :=
  ⟨u.family.pull h,u.expose.pull h,u.bound.pull h,u.count.pull h,u.ceiling.pull h⟩

theorem OpenMap.route (u : G.OpenMap d t) (k : G.Named d x) : G.Route d (fun i => [x i]) :=
  ⟨u.family,⟨u.family.code,k.1.pair G.null⟩,Small.const G 1⟩

theorem OpenMap.outOf (u : G.OpenMap d t) (k : G.Named d x) :
    G.Paid (fun i => (d i).outOf (x i)) t := by
  have r := u.route k
  apply (r.messages u.expose).bind
  let K := G.extend (fun i => (d i).messages [x i])
  have h : Access G K id := (Access.refl G).ext
  exact ((r.pull h).ready K.here.right u.bound u.count).forward
    (s:=x) (fun i => (d i).self _) (Idx.pull k h)

theorem OpenMap.into (u : G.OpenMap d t) (k : G.Named d x) :
    G.Paid (fun i => (d i).into (x i)) t := by
  have r := u.route k
  apply (r.messages u.expose).bind
  let K := G.extend (fun i => (d i).messages [x i])
  have h : Access G K id := (Access.refl G).ext
  exact ((r.pull h).ready K.here.right u.bound u.count).reverse
    (s:=x) (fun i => (d i).self _) (Idx.pull k h)

theorem OpenMap.certify (u : G.OpenMap d t) (k : G.Named d x) (r : G.Names d L)
    (h : ∀ i s, s ∈ L i → (d i).plain s) (v : ∀ i, L i ≠ [])
    (z : G.Bound (fun i => (L i).length) t) : G.Paid (fun i => (d i).certify (L i) (x i)) t := by
  have b := u.route k
  apply (b.messages u.expose).bind
  let K := G.extend (fun i => (d i).messages [x i])
  have q : Access G K id := (Access.refl G).ext
  exact ((b.pull q).ready K.here.right u.bound u.count).report (x:=x) (r.pull q)
    (fun i s m => (d i).enlarge (h _ _ m) _) v z (fun i => (d i).self _)
    (Idx.pull k q) (u.ceiling.pull q)

structure ReportAt (G : Ctx I) (d : I → Deck) (t : I → Nat)
    (L : ∀ i, List (d i).V) (x : ∀ i, (d i).V) : Prop where
  atlas : G.OpenMap d t
  live : ∀ i, L i ≠ []
  data : G.Fast (fun i => (d i).certify (L i) (x i))

theorem ReportAt.pull (u : G.ReportAt d t L x) (h : Access G H f) :
    H.ReportAt (fun j => d (f j)) (fun j => t (f j)) (fun j => L (f j)) (fun j => x (f j)) :=
  ⟨u.atlas.pull h,fun _ => u.live _,u.data.pull h⟩

theorem Family.depart (u : G.Family d) (z : G.Fast (fun i => (d i).outOf (x i)))
    (g : ∀ i, (d i).plain (y i)) (m : G.Named d y) : G.Idx (fun i => (d i).b.cost (x i) (y i)) :=
  u.fromAt (X:=fun i => [x i]) (a:=x) z (fun i => (d i).enlarge (g _) _) m

theorem Family.arrive (u : G.Family d) (z : G.Fast (fun i => (d i).into (x i)))
    (g : ∀ i, (d i).plain (y i)) (m : G.Named d y) : G.Idx (fun i => (d i).b.cost (y i) (x i)) :=
  u.toAt (X:=fun i => [x i]) (v:=x) z (fun i => (d i).enlarge (g _) _) m

theorem ReportAt.depart (u : G.ReportAt d t L x)
    (g : ∀ i, (d i).plain (y i)) (m : G.Named d y) : G.Idx (fun i => (d i).b.cost (x i) (y i)) :=
  u.atlas.family.depart (x:=x) u.data.left.left g m

theorem ReportAt.arrive (u : G.ReportAt d t L x)
    (g : ∀ i, (d i).plain (y i)) (m : G.Named d y) : G.Idx (fun i => (d i).b.cost (y i) (x i)) :=
  u.atlas.family.arrive (x:=x) u.data.left.right g m

theorem ReportAt.good (u : G.ReportAt d t L x) (g : ∀ i, (d i).plain (y i))
    (m : G.Named d y) : G.Check (fun i => (d i).good (L i) (x i) (y i)) := by
  have z := u.atlas.ceiling
  have l : G.Idx (fun i => (d i).score (L i) (x i) (y i)) :=
    ⟨(u.data.right.get m).same (fun i => (d i).entry_score _ _ _ _ ((d i).enlarge (g _) _)),
    (z.2.add z.2).mono (fun i => (d i).score_le _ _ _ (u.live i))⟩
  exact (Check.eq l (z.add (u.depart g m))).same (fun i => (d i).score_eq _ _ _ (u.live i))

variable {W k : Nat} {s : I → Site} {q : ∀ i, Branch (s i)} {w : ∀ i, (s i).Weight}
   {a : ∀ i, Ladder W (s i) (k+1)} {z : I → Nat}

theorem Assembly.openMap (u : G.Assembly W q w t)
    (h : G.Bound (fun i => (q i).C.len+(q i).C.dimension) t) (v : G.Count t) :
    G.OpenMap u.deck t :=
  ⟨u.family,u.each,h,v,(u.scene.size w).limit u.scene.survey.h u.scene.enlarged u.scene.cap u.scene.fee⟩

theorem Base.openMap (u : G.Base a z w) :
    G.OpenMap u.assembly.deck (fun i => z i^(k+2)) :=
  u.assembly.openMap u.cost (u.unit.count.pow _)

end Ctx
end Planar.SCPU
