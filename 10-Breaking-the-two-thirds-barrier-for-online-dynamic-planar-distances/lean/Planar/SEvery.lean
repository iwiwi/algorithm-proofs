module
public import Planar.SAlarm

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell QCircuit Credit
open scoped Classical
variable {I : Type} {G : Ctx I} {n t : I → Nat} {A : I → Type}
    {e : ∀ i, A i → Nat} {L : ∀ i, List (A i)}
    {X : I → Cell} {z : I → Nat} {u v k : Nat}

theorem Idx.fin (a : G.Idx n) :
    G.Paid (fun i => seq (fun x => nat x.val) (Index.fin (n i)).list) n :=
  a.range.same (by intro i;rw [←Menu.numbers,seq_map];rfl)

noncomputable def flag (p : Prop) := bit (decide p)

theorem Roster.every (a : G.Roster e L) (p : ∀ i, A i → Prop)
    (h : (G.atKey e L).Check (fun j => p j.i j.x)) :
    G.Paid (fun i => flag (∀ x ∈ L i, p i x)) (fun i => (L i).length) := by
  apply (a.keep (fun i x => decide (¬p i x)) (h.neg.bool.same (by intro j;exact Bool.eq_iff_iff.mpr (by simp)))).finish
  let K := G.extend (fun i => seq (fun x => nat (e i x)) ((L i).filter (fun x => decide (¬p i x))))
  change K.Check (fun i => ∀ x ∈ L i, p i x)
  apply K.here.right.empty.check
  intro i
  simp only [K,extend,shift,tl]
  generalize L i = l
  cases h : l.filter (fun x => decide (¬p i x)) with
  | nil =>
    simp only [Cell.seq,Cell.nilp,true_iff]
    intro y m;exact Classical.byContradiction (fun no =>
      (List.not_mem_nil (h ▸ List.mem_filter.mpr ⟨m,decide_eq_true no⟩)))
  | cons x xs =>
    have k : x ∈ l.filter (fun x => decide (¬p i x)) := by rw [h];exact List.mem_cons_self
    obtain ⟨r,s⟩ := List.mem_filter.mp k
    exact iff_of_false (fun r => Bool.noConfusion r) (fun w => of_decide_eq_true s (w _ r))

theorem UnitSize.divide (a : G.UnitSize z)
    (b : G.Bound t (fun i => z i^(u+v))) (s : ∀ i, z i^u * n i ≤ t i) :
    G.Bound n (fun i => z i^v) := by
  obtain ⟨e,h⟩ := a.trim b
  refine ⟨e,fun i => ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a.pos i) (n:=u))
  rw [Nat.mul_left_comm,Nat.mul_add,←Nat.pow_add]
  exact Nat.le_trans (s i) (Nat.le_trans (h i) (Nat.mul_le_mul_left _ (Nat.le_add_right ..)))

theorem UnitSize.pad (a : G.UnitSize z) (h : G.Paid X (fun i => z i^u)) (s : u ≤ v) :
    G.Paid X (fun i => z i^v) := h.le (a.le _ _ s)

theorem UnitSize.times (a : G.UnitSize z)
    (b : G.Bound (fun i => (L i).length) (fun i => z i^v)) (r : G.Roster e L)
    (g : ∀ i, A i → Cell)
    (h : (G.atKey e L).Paid (fun j => g j.i j.x) (fun j => z j.i^u)) :
    G.Paid (fun i => sparse (e i) (g i) (L i)) (fun i => z i^(u+v)) :=
  (r.repeat (t:=fun i => z i^u) g h).weaken (a.mul (a.inc u) b)

theorem Idx.sequence (a : G.Idx n) {f : ∀ i, Fin (n i) → Cell} {w : ∀ i, Fin (n i) → Nat}
    (h : (G.each (fun i => Dict.fin (n i))).Paid (fun j => f j.i j.x)
      (fun j => w j.i j.x)) :
    G.Paid (fun i => (Dict.fin (n i)).record (f i))
      (fun i => n i+total (w i) (Index.fin (n i)).list) := by
  let T i := Dict.fin (n i)
  let K := G.extend (fun i => seq (fun x => nat x.val) (Index.fin (n i)).list)
  have g : Access G K id := (Access.refl _).ext
  apply (a.fin.le (t:=fun i => n i+total (w i) (Index.fin (n i)).list)
    (fun i => Nat.le_add_right ..)).bind
  have r : K.Domain T := ⟨⟨_,a.2,fun _ x => Nat.le_of_lt x.isLt⟩,K.here.right⟩
  have b : Access (G.each T) (K.each T) id := ⟨fun _ => rfl,
    ((K.each T).here.left.left.pair (K.each T).here.right)⟩
  exact (r.build f w (h.pull b)).le (by simp [T,Dict.fin,Index.length])

end Planar.SCPU.Ctx

namespace Planar.SCPU.Ctx
open Cell QCircuit Credit
variable {I : Type} {G : Ctx I} {n t z : I → Nat} {u v : Nat}

theorem Idx.seqAt (a : G.Idx n) (f : ∀ i, Fin (n i) → Cell)
    (h : (G.each (fun i => Dict.fin (n i))).Paid (fun j => f j.i j.x) (fun j => t j.i)) :
    G.Paid (fun i => (Dict.fin (n i)).record (f i)) (fun i => (t i+1)*n i) :=
  (a.sequence (f:=f) (w:=fun i _ => t i) h).le (by
    intro i;rw [total_const,Index.length,Nat.succ_mul,Nat.add_comm];exact Nat.le_refl _)

theorem UnitSize.batch (a : G.UnitSize z) (k : G.Idx n)
    (b : G.Bound n (fun i => z i^v)) (f : ∀ i, Fin (n i) → Cell)
    (h : (G.each (fun i => Dict.fin (n i))).Paid (fun j => f j.i j.x) (fun j => z j.i^u)) :
    G.Paid (fun i => (Dict.fin (n i)).record (f i)) (fun i => z i^(u+v)) :=
  (k.seqAt (t:=fun i => z i^u) f h).weaken (a.mul (a.inc u) b)

theorem Idx.hereFin (a : G.Idx n) :
    (G.each (fun i => Dict.fin (n i))).Idx (fun j => j.x.val) :=
  ⟨(G.each (fun i => Dict.fin (n i))).here.right,
    (a.2.use Item.i).mono (fun j => Nat.le_of_lt j.x.isLt)⟩

end Planar.SCPU.Ctx
