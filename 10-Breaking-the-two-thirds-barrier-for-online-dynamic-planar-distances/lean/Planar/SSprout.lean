module
public import Planar.SLocker

@[expose] public section

noncomputable section
namespace Planar.SCPU
open Cell QCircuit Credit QPiece
open scoped Classical

namespace Shore
variable (a : Shore) (u : a.U) (p : a.R → Prop) (t : Nat)
def fillAt := QQuota.fill a.ix (a.keyAt u) p a.H
def extraRows (x : a.R) := a.warm u p x ∧ ¬p x
def newRows (x : a.R) := a.fillAt u p x ∧ ¬p x
def refresh (x : a.R) := ¬p x ∧ a.explicit u (a.fillAt u p) x
def pace := t+a.d.C.len+a.ix.count (a.need u p)+a.ix.count (a.newRows u p)
def bill := a.z^11+(a.h+1)*(a.pace u p t+1)
def prep := pair (a.coverData u) (pair (a.allocation u p) (a.strip u p))
def plan := pair (a.chartData u p)
  (pair (a.d.batch (a.extraRows u p)) (a.d.batch (a.newRows u p)))
def step (k : Nat) :=
  pair (a.d.farm p (a.sourceAt u k)) (a.recovered u p (a.sourceAt u k))
def steps := Trie.array (a.len u) (a.step u p)

theorem setup_le : a.z^11 ≤ a.bill u p t := Nat.le_add_right ..
theorem production : (a.h+1)*(a.pace u p t+1) ≤ a.bill u p t := Nat.le_add_left ..
theorem initial : t ≤ a.pace u p t := by unfold pace;omega
theorem added : a.d.patchSize (a.newRows u p) ≤ a.pace u p t := by
  change a.d.C.len + a.ix.count (a.newRows u p) ≤ _
  unfold pace;omega
theorem extra_le : a.d.patchSize (a.extraRows u p) ≤ a.pace u p t := by
  have m : a.ix.count (a.extraRows u p) ≤ a.ix.count (a.need u p) :=
    a.ix.count_le (fun x h => a.extra _ _ _ h.1 h.2)
  change a.d.C.len + a.ix.count (a.extraRows u p) ≤ _
  unfold pace;omega
theorem search_le : a.runSize u p ≤ a.pace u p t := by
  have := a.cost u p
  unfold runSize pace;omega
theorem charts_le : a.z^10 + (a.z^6+1)*a.count u p ≤ a.bill u p t :=
  Nat.add_le_add (Nat.pow_le_pow_right a.pos (by decide)) (Nat.mul_le_mul_left _ (by
    have := a.search_le u p t;unfold runSize at this;omega))
theorem refresh_le : a.ix.count (a.refresh u p) ≤ a.pace u p t := by
  have y := a.ix.many (P:=a.refresh u p) (Q:=a.need u p) (R:=a.newRows u p)
    (fun x w => w.2.elim (fun v => .inr ⟨v,w.1⟩) (fun v => .inl ⟨w.1,v⟩))
  unfold pace;omega
theorem repeat_le : a.len u + total (fun _ => a.pace u p t) (List.range (a.len u)) ≤ a.bill u p t := by
  apply Nat.le_trans _ (a.production ..)
  rw [total_const,List.length_range,Nat.mul_comm (a.pace u p t),Nat.add_comm,
    ←Nat.mul_succ]
  exact Nat.mul_le_mul_right _ (Nat.le_succ_of_le (a.width u))

end Shore

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {a : I → Shore}
  {u : ∀ i, (a i).U} {p : ∀ i, (a i).R → Prop} {t k : I → Nat}

structure Sprout (G : Ctx I) (a : I → Shore) (u : ∀ i, (a i).U)
    (p : ∀ i, (a i).R → Prop) (t : I → Nat) : Prop where
  survivors : G.Columns a u p
  kept : ∀ i x, p i x → (a i).fillAt (u i) (p i) x
  depot : G.Depot (fun i => (a i).d)
  farm : ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃k : J → Nat⦄, Access G H f →
    H.Idx k → (∀ j, k j < (a (f j)).len (u (f j))) →
    H.Paid (fun j => (a (f j)).d.farm (p (f j)) ((a (f j)).sourceAt (u (f j)) (k j)))
      (fun j => t (f j))

theorem Sprout.pull (b : G.Sprout a u p t) (h : Access G H f) :
    H.Sprout (fun j => a (f j)) (fun j => u (f j)) (fun j => p (f j)) (fun j => t (f j)) :=
  ⟨b.survivors.pull h,fun _ => b.kept _,b.depot.pull h,
    fun ⦃_ _ _ _⦄ r => b.farm (h.comp r)⟩

theorem Sprout.area (b : G.Sprout a u p t) : G.Coast a := b.survivors.place.area
theorem Sprout.len (b : G.Sprout a u p t) : G.Idx (fun i => (a i).len (u i)) :=
  b.area.len b.survivors.place.index

theorem Sprout.prep (b : G.Sprout a u p t) :
    G.Paid (fun i => (a i).prep (u i) (p i)) (fun i => (a i).z^11) := by
  apply b.survivors.place.coverData.bind
  let K := G.extend (fun i => (a i).coverData (u i))
  have h : Access G K id := (Access.refl _).ext
  have u₁ := b.pull h
  have r : K.Guard a u := ⟨u₁.survivors.place,K.here.right⟩
  have w := u₁.survivors.checks
  exact (K.here.right.paid _).pair (u₁.area.unit.pad
    ((r.summary.ends.allocate w).pair (r.strip w)) (by decide : 9 ≤ 11))

end Ctx
end Planar.SCPU
