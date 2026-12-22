module
public import Planar.SDecisions

@[expose] public section

noncomputable section
namespace Planar.SCPU.Ctx
open Cell QCircuit
open scoped Classical
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {a : I → Profile}
  {j : I → Nat} {x y : ∀ i, (a i).A} {t : ∀ i, (a i).Offset}

abbrev Listed (a : I → Profile) (x : ∀ i, (a i).A) := ∀ i, x i ∈ (a i).L
abbrev PlaceID (G : Ctx I) (a : I → Profile) (x : ∀ i, (a i).A) :=
  G.Idx (fun i => (a i).e (x i))

structure Basis (G : Ctx I) (a : I → Profile) : Prop where
  sites : G.Roster (A:=fun i => (a i).A) (fun i => (a i).e) (fun i => (a i).L)
  n : G.Idx (fun i => (a i).n)
  cap : G.Idx (fun i => (a i).cap)
  read : ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃x : ∀ j, (a (f j)).A⦄ ⦃l : J → Nat⦄,
    Access G H f → Listed (fun j => a (f j)) x → H.PlaceID (fun j => a (f j)) x → H.Idx l →
      H.Idx (fun j => (a (f j)).d (l j) (x j))

theorem Basis.pull (b : G.Basis a) (h : Access G H f) :
    H.Basis (fun j => a (f j)) := ⟨b.sites.pull h,b.n.pull h,b.cap.pull h,
      fun ⦃_ _ _ _ _⦄ k => b.read (h.comp k)⟩

theorem Basis.atIndex (b : G.Basis a) (m : Listed a x) (u : G.PlaceID a x) (l : G.Idx j) :
    G.Idx (fun i => (a i).d (j i) (x i)) := b.read (x:=x) (Access.refl _) m u l

theorem Basis.inv (b : G.Basis a) (m : Listed a x) (u : G.PlaceID a x)
    (w : Listed a y) (v : G.PlaceID a y) (l : G.Idx j) :
    G.Idx (fun i => (a i).inv (x i) (y i) (j i)) :=
  (b.cap.add (b.atIndex w v l)).sub (b.atIndex m u l)

theorem Basis.pivot (b : G.Basis a) (m : Listed a x) (u : G.PlaceID a x)
    (w : Listed a y) (v : G.PlaceID a y) :
    G.Paid (fun i => nat ((a i).pivot (x i) (y i))) (fun i => (a i).n) := by
  apply b.n.range.bind
  let L i := List.range (a i).n
  let K := G.extend (fun i => seq nat (L i))
  have h : Access G K id := (Access.refl _).ext
  let P := K.atKey (A:=fun _ => Nat) (fun _ => id) L
  have q : Access G P Item.i := h.comp (item_access K L (fun _ => nat))
  have k : P.Idx Item.x := ⟨P.here.right,(b.n.2.pull q).mono (fun j => Nat.le_of_lt (List.mem_range.mp j.mem))⟩
  have r := (b.pull q).inv (x:=fun j => x j.i) (fun _ => m _) (Idx.pull u q)
    (y:=fun j => y j.i) (fun _ => w _) (Idx.pull v q) k
  have z := b.inv m u w v (Idx.const G 0)
  let c i (l : Nat) := (a i).inv (x i) (y i) l
  let val i := Choice.winner (fun _ => True) (c i) 0
  let sta i s := pair (nat (val i s)) (nat (c i (val i s)))
  have d : K.Paid (fun i => sta i (L i)) (fun i => (L i).length) := by
    apply foldLinear (A:=fun _ => Nat) (L:=L) (code:=fun _ => nat)
      K.here.right sta ((Idx.const K 0).1.pair (z.1.pull h))
    have t := K.tail_access (A:=fun _ => Nat) L (fun _ => nat) sta
    have g := K.tail_code (A:=fun _ => Nat) L (fun _ => nat) sta
    have y' : (K.withTail L (fun _ => nat) sta).Idx (fun j => c j.i (val j.i j.xs)) :=
      ⟨g.right,((b.cap.2.add b.cap.2).pull (q.comp t)).mono (fun j =>
        Nat.le_trans (Nat.sub_le ..) (Nat.add_le_add_left ((a j.i).bounded _ _ (w _)) _))⟩
    refine (cond (y'.lt (r.pull t)) ((k.1.pull t).pair (r.1.pull t)) g).same ?_
    intro j
    dsimp only [sta,val,id,c]
    rw [Choice.winner]
    simp only [true_and,decide_eq_true_eq]
    split <;> rfl
  exact d.left.le (by simp [L])

theorem Basis.dual (b : G.Basis a) (m : Listed a x) (u : G.PlaceID a x) :
    G.Paid (fun i => (a i).dual (x i)) (fun i => ((a i).n+1)*(a i).b) := by
  have h := b.sites.access
  let V := Item (A:=fun i => (a i).A) (fun i => (a i).L)
  exact b.sites.repeat (t:=fun i => (a i).n) (fun i y => nat ((a i).pivot (x i) y))
    ((b.pull h).pivot (x:=fun j : V => x j.i) (fun _ => m _) (Idx.pull u h) (y:=fun j : V => j.x)
      (fun j : V => j.mem) b.sites.code)

theorem Basis.cache (b : G.Basis a) :
    G.Paid (fun i => (a i).cache)
      (fun i => (((a i).n+1)*(a i).b+1)*(a i).b) :=
  b.sites.repeat (t:=fun i => ((a i).n+1)*(a i).b) (fun i => (a i).dual)
    ((b.pull b.sites.access).dual (x:=Item.x) (fun j => j.mem) b.sites.code)

structure Prepared (G : Ctx I) (a : I → Profile) : Prop where
  basis : G.Basis a
  data : G.Fast (fun i => (a i).cache)

theorem Prepared.pull (b : G.Prepared a) (h : Access G H f) : H.Prepared (fun j => a (f j)) :=
  ⟨b.basis.pull h,b.data.pull h⟩

theorem Prepared.pivot (b : G.Prepared a) (m : Listed a x) (u : G.PlaceID a x)
    (w : Listed a y) (v : G.PlaceID a y) :
    G.Idx (fun i => (a i).pivot (x i) (y i)) := by
  have q : G.Fast (fun i => (a i).dual (x i)) :=
    (b.data.get u).same (fun i => sparse.entry (a i).inj (m i) _)
  exact ⟨(q.get v).same (fun i => sparse.entry (a i).inj (w i) _),
    b.basis.n.2.mono (fun i => (a i).pivot_cap ..)⟩

end Planar.SCPU.Ctx
