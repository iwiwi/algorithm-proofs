module
public import Planar.SSparse
public import Planar.QAssemble

@[expose] public section

namespace Planar.SCPU
open QFast QSettle QCircuit Cell
open scoped Classical
variable {V E U : Type} {n k W H : Nat} {δ : V → Nat} {s : V} {P : Problem V E}
    {b : Book V} {e : V → Nat} {L : List V}

theorem solve_fact (idx : Index U n) (f : U → V)
    (t : Starts P s δ) (m : Matches P b) (q : b.valid H)
    (all : ∀ x, P.active x → ∃ i, f i = x)
    (cap : idx.count (fun u => P.active (f u)) ≤ k) :
    Complete P δ (b.solve k).result ∧ ((b.solve k).settled.map Prod.fst).Nodup := by
  let y := max H (b.count.log2+1)
  have g : b.valid y := fun i h => ⟨(q i h).1,Nat.le_trans (q i h).2 (Nat.le_max_left ..)⟩
  have z := QFast.finish idx f (r:=fun _ => none) t m g (Nat.le_max_right ..) all (Book.start q)
    (fun a _ => b.initial_seen a) (by intro _ _ bad;contradiction)
    (k:=k) (Nat.le_trans (idx.count_le (fun _ p => p.1)) cap)
  exact ⟨z.valid,z.unique⟩

structure Solves (b : Book V) (k W : Nat) (e : V → Nat) (L : List V) (δ : V → Nat) : Prop where
  safe : Trace.Safe b k W b.initial
  answer : marks e (b.solve k).settled = sparse e (fun x => nat (δ x)) L

theorem plan (idx : Index U n) (f : U → V)
    (t : Starts P s δ) (m : Matches P b) (q : b.valid H)
    (all : ∀ x, P.active x → ∃ i, f i = x)
    (cap : idx.count (fun u => P.active (f u)) ≤ k)
    (inj : ∀ x y, e x = e y → x = y)
    (list : L.Nodup) (mem : ∀ v, v ∈ L ↔ P.active v)
    (small : ∀ v, P.active v → δ v ≤ W) : Solves b k W e L δ := by
  obtain ⟨h,z⟩ := solve_fact idx f t m q all cap
  exact ⟨Trace.boot q h z small,sparse.answers inj h z list mem⟩

namespace Ctx
variable {I : Type} {G : Ctx I} {A : I → Type} {e : (i : I) → A i → Nat}
   {b : (i : I) → Book (A i)} {W k : I → Nat} {L : ∀ i, List (A i)} {δ : ∀ i, A i → Nat}

def price (b : Book V) (k : Nat) := build b + k

theorem Catalog.solve (u : G.Catalog e b) (d : G.Count W) (o : G.Idx k)
    (inj : ∀ i x y, e i x = e i y → x = y)
    (done : ∀ i, Solves (b i) (k i) (W i) (e i) (L i) (δ i)) :
    G.Paid (fun i => sparse (e i) (fun x => nat (δ i x)) (L i))
      (fun i => price (b i) (k i)) := by
  have h := u.dir.pair u.start
  apply (h.le (t:=fun i => price (b i) (k i)) (fun _ => Nat.le_add_right ..)).bind
  let H := G.extend (fun i => pair (directory (e i) (b i)) (Bank.full (b i) (b i).initial))
  have v : H.Catalog e b := u.pull (f:=id) (Access.refl G).ext
  have y := Trace.run v d o.2 H.here.right.left inj
  let start (i : I) : Trace.State b W k :=
    ⟨i,(b i).initial,k i,Nat.le_refl _,(done i).safe⟩
  have q : Access (Trace.ctx H b W k) H start :=
    ⟨fun _ => rfl,((o.1.ext _).pair H.here.right.right).add⟩
  refine Paid.same ((y.pull q).weaken ⟨0,?_⟩) (fun i => (done i).answer)
  intro i
  have z := Trace.enough (start i)
  simp only [scale,Nat.pow_zero,Nat.one_mul,price,build]
  exact Nat.le_trans z (by dsimp only [start];omega)

theorem Catalog.plan (u : G.Catalog e b) (d : G.Count W) (o : G.Idx k)
    (inj : ∀ i x y, e i x = e i y → x = y)
    {E U : I → Type} {n : I → Nat} {P : ∀ i, Problem (A i) (E i)} {s : ∀ i, A i}
    (idx : ∀ i, Index (U i) (n i)) (f : ∀ i, U i → A i)
    (t : ∀ i, Starts (P i) (s i) (δ i)) (m : ∀ i, Matches (P i) (b i))
    (all : ∀ i x, (P i).active x → ∃ j, f i j = x)
    (cap : ∀ i, (idx i).count (fun j => (P i).active (f i j)) ≤ k i)
    (list : ∀ i, (L i).Nodup) (mem : ∀ i v, v ∈ L i ↔ (P i).active v)
    (small : ∀ i v, (P i).active v → δ i v ≤ W i) :
    G.Paid (fun i => sparse (e i) (fun x => nat (δ i x)) (L i))
      (fun i => price (b i) (k i)) :=
  u.solve d o inj (fun i => SCPU.plan (idx i) (f i) (t i) (m i) (u.valid i).choose_spec
    (all i) (cap i) (inj i) (list i) (mem i) (small i))

end Ctx
end Planar.SCPU
