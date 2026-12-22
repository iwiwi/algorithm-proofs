module
public import Planar.SCounts

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell QPiece

variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {d : I → Deck}
  {t : I → Nat} {j : ∀ i, (d i).C.I} {x : ∀ i, (d i).Row}

theorem Idx.coupled {a b : I → Nat} (l : G.Idx a) (r : G.Idx b) :
    G.Idx (fun i => SCPU.coupled (a i) (b i)) := ((l.add r).pow 2).add l

noncomputable abbrev Rows (G : Ctx I) (d : I → Deck) :=
  G.Domain (A:=fun i => (d i).Row) (fun i => (d i).rows)

noncomputable abbrev RowID (G : Ctx I) (d : I → Deck) (x : ∀ i, (d i).Row) :=
  G.Idx (fun i => (d i).rows.key (x i))

theorem Family.rowCodes (u : G.Family d) :
    G.Codes (A:=fun i => (d i).Row) (fun i => (d i).rows.key) := by
  obtain ⟨m,p,h⟩ := u.all.name
  obtain ⟨n,q,g⟩ := u.code
  exact ⟨_,((p.add q).pow 2).add p,fun i x =>
    Nat.add_le_add (Nat.pow_le_pow_left (Nat.add_le_add (h i x.1) (g i ((d i).atV x))) 2) (h i x.1)⟩

theorem Family.place (u : G.Family d) {y : ∀ i, (d i).V}
    (v : ∀ i, (d i).plain (y i)) (k : G.Named d y) :
    G.RowID d (fun i => (d i).place (y i) (v i)) :=
  ((u.loc (x:=y) (Access.refl _) k).coupled k).same (fun i => ((d i).place_key ..).symm)

theorem Family.strand (u : G.Family d) (m : G.Idx (fun i => (d i).tag (j i))) :
    G.Paid (fun i => seq (d i).binary ((d i).strand (j i)))
      (fun i => ((d i).strand (j i)).length) := by
  have a := u.member (j:=j) (Access.refl _) m
  let v i := ((d i).a (j i)).ports
  have r : G.Domain (A:=fun i => {x // ((d i).C.child (j i)).active x}) v :=
    ⟨a.1.survey.name.map (fun _ => Subtype.val),
      a.2.same (fun i => (Atlas.ports_seq _).symm)⟩
  refine ((r.items (fun i x => pair (nat ((d i).tag (j i))) (nat ((v i).key x)))
    ((m.1.pull r.access).pair r.code.1)).le (t:=fun i => ((d i).strand (j i)).length)
      (by simp [Deck.strand,v])).same ?_
  intro i
  rw [Deck.strand,seq_map]
  simp only [Deck.binary,Deck.atV,Division.image,Atlas.ports,v,(d i).names]

theorem Family.enumerate (u : G.Family d)
    (b : G.Bound (fun i => (d i).C.len+(d i).C.dimension) t) :
    G.Paid (fun i => seq (d i).binary (d i).rows.xs) t := by
  have a := u.all
  apply (flatten (B:=fun i => (d i).Row) a.list (fun i => (d i).binary)
    (fun i => (d i).strand) ((u.pull a.access).strand (j:=Item.x) a.code)).weaken
  exact b.shrink (fun i => Nat.le_of_eq (d i).costs)

noncomputable abbrev stock (G : Ctx I) (d : I → Deck) :=
  G.atItem (A:=fun i => (d i).Row) (fun i => (d i).rows.xs) (fun i => (d i).binary)

theorem Family.serial (u : G.Family d) :
    (G.stock d).Idx (fun j => (d j.i).rows.key j.x) := by
  have h := (G.stock d).here.right
  have v := G.item_access (A:=fun i => (d i).Row)
    (fun i => (d i).rows.xs) (fun i => (d i).binary)
  have a : (G.stock d).Idx (fun j => (d j.i).tag j.x.1) :=
    ⟨h.left,(u.all.name.pull v).count _⟩
  exact a.coupled ⟨h.right,(u.code.pull v).count (fun j => (d j.i).atV j.x)⟩

theorem Family.bundle (u : G.Family d)
    (b : G.Bound (fun i => (d i).C.len+(d i).C.dimension) t) :
    G.Paid (fun i => (d i).bundle) t := by
  apply (u.enumerate b).bind
  let L i := (d i).rows.xs
  let k i := (d i).binary
  let K := G.extend (fun i => seq (k i) (L i))
  have h : Access G K id := (Access.refl _).ext
  have key := (u.pull h).serial
  have v : G.Bound (fun i => (L i).length) t := b.shrink (fun i =>
    Nat.le_trans (Nat.le_of_eq (d i).dimension) (Nat.le_add_left ..))
  refine ((mapLinear (A:=fun i => (d i).Row) (L:=L) (code:=k) K.here.right
    (fun i x => nat ((d i).rows.key x)) key.1).weaken v).pair ?_
  let s i := sparse (d i).rows.key (k i)
  apply Paid.weaken (s:=fun i => (L i).length) _ (v.pull h)
  apply foldLinear (A:=fun i => (d i).Row) (L:=L) (code:=k) K.here.right s K.null
  have g := K.tail_access L k s
  exact (K.tail_code L k s).put (key.pull g) ((K.item_code L k).pull g)

structure Inventory (G : Ctx I) (d : I → Deck) : Prop where
  family : G.Family d
  data : G.Fast (fun i => (d i).bundle)

theorem Inventory.pull (u : G.Inventory d) (h : Access G H f) :
    H.Inventory (fun j => d (f j)) := ⟨u.family.pull h,u.data.pull h⟩

theorem Inventory.rows (u : G.Inventory d) : G.Rows d := ⟨u.family.rowCodes,u.data.left⟩

theorem Inventory.size (u : G.Inventory d) : G.Idx (fun i => (d i).rows.size) :=
  u.family.total.same (fun i => (d i).dimension.symm)

theorem Inventory.entry (u : G.Inventory d) (m : G.RowID d x) :
    G.Fast (fun i => (d i).binary (x i)) :=
  (u.data.right.get m).same (fun i => (d i).rows.read _ _)

theorem Inventory.tag (u : G.Inventory d) (m : G.RowID d x) :
    G.Idx (fun i => (d i).tag (x i).1) :=
  ⟨(u.entry m).left,u.family.all.name.count _⟩

theorem Inventory.point (u : G.Inventory d) (m : G.RowID d x) :
    G.Named d (fun i => (d i).atV (x i)) :=
  ⟨(u.entry m).right,u.family.code.count _⟩

end Planar.SCPU.Ctx
