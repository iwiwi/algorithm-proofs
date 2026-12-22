module
public import Reach.BitCases

@[expose] public section

/-! Change a rotation on one whole component, including changes allowed to reverse large regions. -/
namespace Reach.Rotation
open Wagner Flux Tape Model
variable {n : Nat} {G H X Y : Graph n} {x y z : Fin n}
open Thirds Pairs Ports
variable {a : Layout X} {b : Layout Y}

open Classical in
noncomputable def pasteAt (X : Graph n) (x : Fin n) (r s : Key n → Key n) (e : Key n) :=
  if Path (ground X) x e.1 then s e else r e

theorem agree_part {d : Drawing (part X x)} {r s : Key n → Key n}
    (w : agrees d r) (same : ∀ e, active (part X x) e → r e = s e) : agrees d s :=
  fun z => (w _).trans (same _ (d.edge z))

theorem valid_by_part {r : Key n → Key n}
    (h : ∀ x, used X x → ∃ s, valid X s ∧
      ∀ e, active (part X x) e → s e = r e) : valid X r := by
  intro x m
  obtain ⟨s,p,t⟩ := h _ m
  obtain ⟨d,q⟩ := p x m
  exact ⟨d,agree_part q t⟩

theorem valid_paste {r s} (x) (a : valid X r) (b : valid X s) :
    valid X (pasteAt X x r s) := by
  apply valid_by_part
  intro z _
  by_cases m : Path (ground X) x z
  · exact ⟨s,b,fun _ h => (ite_eq_left (m.trans h.1)).symm⟩
  exact ⟨r,a,fun _ h => (ite_eq_right (fun t => m (t.trans ((ground_both X).rev h.1)))).symm⟩

theorem Layout.reorder {b : Layout X} (x) (slot : ∀ e, live X e → a.a e = b.a e)
    (off : ∀ e, live X e → ¬Path (ground X) x e.1 → a.r e = b.r e)
    {t L} (l : Cuts (part X x) a.r b.r t L) :
    ∃ k, k ≤ 2*L.length+1 ∧ PlaneSteps a.atlas b.atlas k := by
  have q : Local a b x := ⟨⟨rfl,slot⟩,fun _ m p => ⟨Iff.rfl,off _ m p⟩⟩
  by_cases p : used X x
  · exact ⟨_,Nat.le_refl _,reflects q p l⟩
  refine ⟨0,Nat.zero_le _,q.toSteady.unchanged (fun _ _ => Iff.rfl) ?_⟩
  intro e m
  exact off e m (fun r => p (out_walk (ground_both X) (x:=e.1) ⟨_,m⟩ ((ground_both X).rev r)))

theorem transfer_cuts {r s u v : Key n → Key n} {t L}
    (p : valid X r) (cuts : Cuts (ground X) r s t L)
    (l : ∀ e, active (part X x) e → r e = u e)
    (q : ∀ e, active (part X x) e → s e = v e) :
    Cuts (part X x) u v t L := by
  refine ⟨fun _ m => cuts.pair _ m.2.2,?_⟩
  intro e m n
  have f := p.next m.2.2
  have h : active (part X x) (r e) := by
    have z : Path (ground X) x (r e).1 := f.2.symm ▸ m.1
    exact ⟨z,z.step f.1,f.1⟩
  rw [←l _ m,←q _ m,←q _ h]
  exact cuts.spare e m.2.2 n

theorem two_reorders {b : Layout X} (x y) (slot : ∀ e, live X e → a.a e = b.a e)
    (off : ∀ e, live X e → ¬near X x y e.1 → a.r e = b.r e)
    {t L} (l : Cuts (ground X) a.r b.r t L) :
    ∃ k, k ≤ 4*L.length+2 ∧ PlaneSteps a.atlas b.atlas k := by
  by_cases m : Path (ground X) x y
  · have low (e) (g : live X e) (h : ¬Path (ground X) x e.1) : a.r e = b.r e :=
      off _ g (fun p => p.elim (fun q => h ((ground_both X).rev q))
        (fun q => h (m.trans ((ground_both X).rev q))))
    obtain ⟨k,u,w⟩ := Layout.reorder x slot low
      (transfer_cuts a.top l (fun _ _ => rfl) (fun _ _ => rfl))
    exact ⟨k,by omega,w⟩
  let c : Layout X := ⟨_,_,valid_paste x a.top b.top,a.slots⟩
  have one (e) (h : ¬Path (ground X) x e.1) : a.r e = c.r e := (ite_eq_right h).symm
  have two (e) (h : Path (ground X) x e.1) : b.r e = c.r e := (ite_eq_left h).symm
  obtain ⟨i,u,w⟩ := Layout.reorder x (a:=a) (b:=c) (fun _ _ => rfl)
    (fun _ _ h => one _ h)
    (transfer_cuts a.top l (fun _ _ => rfl) (fun _ h => two _ h.1))
  have low (e) (g : live X e) (h : ¬Path (ground X) y e.1) : c.r e = b.r e := by
    by_cases k : Path (ground X) x e.1
    · exact (two _ k).symm
    exact (one _ k).symm.trans (off _ g (fun p => p.elim
      (fun t => k ((ground_both X).rev t)) (fun t => h ((ground_both X).rev t))))
  obtain ⟨j,s,v⟩ := Layout.reorder y (a:=c) (b:=b) slot low
    (transfer_cuts a.top l (fun e g => one _ (fun r => m (r.trans ((ground_both X).rev g.1))))
      (fun _ _ => rfl))
  exact ⟨_,by omega,w.chain v⟩

end Reach.Rotation
