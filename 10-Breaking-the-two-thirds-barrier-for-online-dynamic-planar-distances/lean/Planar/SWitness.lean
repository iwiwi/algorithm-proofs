module
public import Planar.SMeeting

@[expose] public section

namespace Planar.SCPU
open QFast QSettle QCircuit Cell
open scoped Classical
variable {V E : Type} {n k W H : Nat} {δ : V → Nat} {s v x : V} {P : QSettle.Problem V E}
    {b : Book V} {e : V → Nat} {L : List V} {r : Labels V} {a : Nat}

/-- A lower bound on every tentative label and an accessible offer
    for every unsettled target. No single starting point is required. -/
structure SearchProof (P : QSettle.Problem V E) (δ : V → Nat) : Prop where
  bound : ∀ {r x c}, Sound P δ r → offer P r x c → δ x ≤ c
  access : ∀ {r x}, Sound P δ r → pending P r x → ∃ v a, offer P r v a ∧ a ≤ δ x

theorem SearchProof.single (u : Starts P s δ) : SearchProof P δ :=
  ⟨fun h => u.bound h,fun h => u.access h⟩

theorem SearchProof.settle (t : SearchProof P δ) (h : Sound P δ r) (g : QSettle.Best P r (v,a)) :
    Sound P δ (Book.alter r v (some a)) := by
  obtain ⟨_,_,o,l⟩ := t.access h g.1.1
  have eq : δ v = a := Nat.le_antisymm (t.bound h g.1) (Nat.le_trans (g.2 _ _ o) l)
  intro x d z
  unfold Book.alter at z
  split at z
  · rename_i p;subst x; exact ⟨g.1.1.1,eq.trans (Option.some.inj z)⟩
  · exact h _ _ z

structure Stop (P : QSettle.Problem V E) (δ : V → Nat) (r : Labels V) (R : Report V) : Prop where
  valid : Complete P δ (writeback R.settled r)
  fresh : ∀ v ∈ R.settled.map Prod.fst, r v = none
  unique : (R.settled.map Prod.fst).Nodup

theorem SearchProof.finish (I : Index V n) (t : SearchProof P δ) (m : Matches P b) (q : b.valid H)
    {x : Hub} (p : b.Ok x) (g : b.Agrees x r) (h : Sound P δ r) (cap : QSettle.size I id P r ≤ k) :
    Stop P δ r (extract b b.index k x) := by
  induction k generalizing x r with
  | zero =>
    refine ⟨⟨h,?_⟩,by simp [extract],by simp [extract]⟩
    intro v u
    change r v = _
    cases a : r v with
    | none =>
      have z := I.count_le (P:=fun y => y = v) (Q:=fun y => pending P r (id y))
        (by rintro y rfl;exact ⟨u,a⟩)
      rw [I.single] at z;unfold QSettle.size at cap;omega
    | some y => exact congrArg some (h _ _ a).2.symm
  | succ k ih =>
    rw [extract];dsimp only
    cases z : b.top x with
    | none =>
      refine ⟨⟨h,?_⟩,by simp,by simp⟩
      intro w u
      change r w = _
      cases f : r w with
      | some y => exact congrArg some (h _ _ f).2.symm
      | none =>
        obtain ⟨_,_,o,_⟩ := t.access (x:=w) h ⟨u,f⟩
        obtain ⟨_,_,bad,_⟩ := p.minimum ((m.offer g h).mpr o)
        rw [z] at bad;contradiction
    | some a =>
      obtain ⟨v,c⟩ := a
      have best := m.best p g h z
      have e : r v = none := best.1.1.2
      have next := ih (p.batch q c (g.fresh e) (b.indexed_once v)) (g.signal (v:=v) c)
        (t.settle h best) (by have := decrease I id best (fun w _ => ⟨w,rfl⟩);omega)
      let R := extract b b.index k (b.batch c (b.index v) x)
      have ne : v ∉ R.settled.map Prod.fst := by
        intro bad
        have no := next.fresh v bad
        simp [Book.alter] at no
      dsimp only
      refine ⟨next.valid,?_,List.nodup_cons.mpr ⟨ne,next.unique⟩⟩
      intro y mem
      rcases List.mem_cons.mp mem with rfl|t
      · exact e
      · have nq : y ≠ v := fun eq => ne (eq ▸ t)
        simpa [Book.alter,nq] using next.fresh y t

theorem SearchProof.plan (idx : Index V n)
    (t : SearchProof P δ) (m : Matches P b) (q : b.valid H)
    (cap : idx.count P.active ≤ k) (inj : ∀ x y, e x = e y → x = y)
    (list : L.Nodup) (mem : ∀ v, v ∈ L ↔ P.active v)
    (small : ∀ v, P.active v → δ v ≤ W) : Solves b k W e L δ := by
  have z := t.finish idx (r:=fun _ => none) m q (Book.start q)
    (fun a _ => b.initial_seen a) (by intro _ _ bad;contradiction)
    (k:=k) (Nat.le_trans (idx.count_le (fun _ p => p.1)) cap)
  exact ⟨Trace.boot q z.valid z.unique small,sparse.answers inj z.valid z.unique list mem⟩

end Planar.SCPU
