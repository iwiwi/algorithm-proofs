module
public import Planar.SEpochSpace

@[expose] public section

noncomputable section
namespace Planar.SCPU.Ctx
open Cell QCircuit QPiece Credit Target
open scoped Classical
variable {D E W : Nat} {I : Type} {G : Ctx I} {a : I → Problem D E}
    {j : ∀ i, (a i).J} {u : ∀ i, Version W (a i)}

structure Origin {D E : Nat} (W : Nat) {I : Type} (a : I → Problem D E)
    (j : ∀ i, (a i).J) where
  i : I
  w : ((a i).tile W (j i)).Weight
  valid : ((a i).tile W (j i)).legal w

theorem Modest.generation (b : G.Modest a) (q : 50 ≤ W) (j : ∀ i, (a i).J) :
    ∃ d, ∀ i (v : Epoch ((a i).tile W (j i))), Generated v →
      arena [] v.save (G.scale d i*(v.L.length+1)) := by
  let Y := Origin W a j
  let Z := Σ i, Amend ((a i).tile W (j i))
  have h := Access.use G (Origin.i : Y → I)
  have g := Access.use G (Sigma.fst : Z → I)
  obtain ⟨e,s⟩ := (b.pull h).freshStore q (fun x => j x.i) (fun x => x.w) (fun x => x.valid)
  obtain ⟨f,r⟩ := (b.pull g).stepStore q (fun x => j x.1) (fun x => x.2)
  refine ⟨e+f,?_⟩
  intro i v hv
  induction hv with
  | fresh w l =>
    have m : arena [] _ (G.scale e i) := s ⟨i,w,l⟩
    exact m.grow (Nat.le_trans (G.scale_mono (Nat.le_add_right e f) _)
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  | more a u _ ih =>
    have m := r ⟨i,a⟩ _ ih
    change arena [] a.next.save (_ + G.scale f i) at m
    rw [a.next_more u] at m
    apply m.grow
    change _ ≤ G.scale (e+f) i*(a.a.L.length+1+1)
    rw [Nat.mul_succ (G.scale _ _) (a.a.L.length+1)]
    exact Nat.add_le_add_left (G.scale_mono (Nat.le_add_left f e) _) _

theorem Modest.storage (b : G.Modest a) (q : 50 ≤ W) (j : ∀ i, (a i).J)
    (v : ∀ i, Epoch ((a i).tile W (j i))) (l : ∀ i, Generated (v i)) :
    G.Resident (fun i => (v i).save) := by
  obtain ⟨e,h⟩ := b.generation q j
  have r : G.Small (G.scale e) := ⟨_,fun i => Nat.le_refl _⟩
  exact Resident.ofBound (r.mul (b.z.pow 2))
    (fun i => (h i _ (l i)).grow (Nat.mul_le_mul_left _ (v i).short))

theorem Planned.storage (p : G.Planned a W) (b : G.Modest a) (u : ∀ i, Version W (a i)) :
    G.Resident (fun i => (u i).data) := by
  have v := p.links.children
  have m := (b.pull v.access).storage p.room (fun x => x.x)
    (fun x => (u x.i).child x.x) (fun x => (u x.i).live x.x)
  exact (b.plan p.room).pair (Resident.sparse v.name (p.tiles.small (b.z.pow 7))
    (fun i j => ((u i).child j).save) m)

theorem Modest.version (b : G.Modest a) (q : 50 ≤ W) (u : ∀ i, Version W (a i)) :
    G.Resident (fun i => (u i).data) := by
  let K := G.shift (fun i => (a i).plan W)
  have p : K.Planned a W := ⟨b.sized,q,K.here⟩
  exact p.storage b u

end Planar.SCPU.Ctx
