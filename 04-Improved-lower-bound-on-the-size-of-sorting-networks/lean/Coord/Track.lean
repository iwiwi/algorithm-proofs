module

public import Coord.Forward

/-! # Inductive invariants for a prefix -/
@[expose] public section
namespace Coordinated
open ButterflyBarrierLB SplitPriceProb SplitPriceCoupling SplinePotential Cells

open Supply

variable {n R : Nat} {net : Net n} {k : Nat} {c : CE n} {e : Edges R}
variable {w p q : Fin n} {o j : Bool} {v : Fin R}
variable {a b l u d g : Code R} {z : Link R}
variable {r t : List (Plan n R)}

structure Track (net : Net n) (k : Nat) (e : Edges R) (r : List (Plan n R)) : Prop where
  cover : (layout r).Perm (List.finRange n)
  route : Routed net r
  steps : k + ntotal (fun x => fuel x.t) r ≤ 16*n
  deg : ∀ i, (Pieces.ends e).count i + ntotal (fun x => stub i x.t) r ≤ if i.val<k then 2 else 0
  run : Handles net k e r

theorem Track.perm (h : Track net k e r) (hp : r.Perm t) : Track net k e t :=
  ⟨(flat_perm sites hp.symm).trans h.cover,
   fun a ha => h.route a (hp.mem_iff.mpr ha),
   by rw [← ntotal_perm _ hp]; exact h.steps,
   fun i => by rw [← ntotal_perm _ hp]; exact h.deg i,h.run.perm hp⟩

theorem Track.turn (h : Track net k e (⟨w,p,.pair j⟩::r)) :
    Track net k e (⟨p,w,.pair (!j)⟩::r) := by
  obtain ⟨h₁,h₂⟩ := routed_cons.mp h.route
  refine ⟨?_,routed_cons.mpr ⟨h₁.turn,h₂⟩,h.steps,h.deg,h.run.turn⟩
  exact (List.Perm.swap _ _ _).trans h.cover

theorem Track.self (h : Track net k e r) (he : c.lo = c.hi) : Track (net++[c]) k e r := by
  refine ⟨h.cover,?_,h.steps,h.deg,?_⟩
  · have hi : ∀ w t, Path net t w → Path (net++[c]) t w := by
      rintro w t ⟨u,hu⟩
      refine ⟨u,?_⟩
      rw [snoc_apply,hu]
      funext i
      by_cases hx : i=c.hi <;> simp [CE.applyBool,he,hx]
    exact fun a ha => ⟨fun t ht => hi _ _ ((h.route a ha).main t ht),
      fun t ht => hi _ _ ((h.route a ha).mate t ht)⟩
  · intro f s hs
    obtain ⟨t,ht,hr⟩ := h.run f s hs
    exact ⟨t,ht,hr.self he⟩

theorem Track.siblings (h : Track net k e (⟨c.lo,c.hi,.pair j⟩::r)) (hd : c.lo ≠ c.hi) :
    Track (net++[c]) k e (⟨c.lo,c.hi,.pair false⟩::r) := by
  have hn := h.cover.symm.nodup (List.nodup_finRange _)
  change (c.lo :: c.hi :: layout r).Nodup at hn
  simp only [List.nodup_cons,List.mem_cons] at hn
  have hw : ∀ w ∈ layout r, Away c w := by
    intro w hw
    exact ⟨fun h => hn.1 (.inr (h ▸ hw)),fun h => hn.2.1 (h ▸ hw)⟩
  obtain ⟨h₁,h₂⟩ := routed_cons.mp h.route
  exact ⟨h.cover,routed_cons.mpr ⟨h₁.siblings hd,h₂.other hw⟩,h.steps,h.deg,h.run.siblings hd hw⟩

theorem Track.clear (h : Track net k e (⟨c.lo,p,a⟩::⟨c.hi,q,b⟩::r))
    (ha : a ≠ .null) (hb : b ≠ .null) : Clear c p q a.face b.face (layout r) := by
  apply separate_slots _ _ _ _ _ _ (Face.live ha) (Face.live hb)
  have := h.cover.symm.nodup (List.nodup_finRange _)
  rwa [layout_cons,layout_cons] at this

theorem Track.transport (h : Track net k e (⟨c.lo,p,a⟩::⟨c.hi,q,b⟩::r))
    (ha : a ≠ .null) (hb : b ≠ .null)
    (hf : Face.Fits (a.face.flip o) (b.face.flip o) l.face u.face d.face g.face) :
    (layout (newPlan c o p q l u d g r)).Perm (List.finRange n) ∧
    Routed (net++[c]) (newPlan c o p q l u d g r) := by
  have hc := h.clear ha hb
  constructor
  · apply List.Perm.trans _ h.cover
    have hp := (outputs c o p q (Face.live ha) (Face.live hb) hf).append_right (layout r)
    simp only [newPlan,layout_cons,Port.flip_face,List.append_assoc,List.nil_append] at hp ⊢
    exact hp
  · obtain ⟨h₁,h'⟩ := routed_cons.mp h.route
    obtain ⟨h₂,ht⟩ := routed_cons.mp h'
    obtain ⟨hl,hu⟩ := Routes.outputs h₁ h₂ hc.diff hf.main
    simp only [newPlan,routed_cons,Port.flip_face]
    exact ⟨hl,hu,h₁.side hc.p_free hf.first,h₂.side hc.q_free hf.second,ht.other hc.rest⟩

theorem Track.step (h : Track net v.val e (⟨c.lo,p,a⟩::⟨c.hi,q,b⟩::r))
    (ha : a ≠ .null) (hb : b ≠ .null)
    (hs : Schema v (a.flip o) (b.flip o) l u d g z) :
    Track (net++[c]) (v.val+1) (add e z) (newPlan c o p q l u d g r) := by
  have hf := hs.fits
  rw [Port.flip_face,Port.flip_face] at hf
  have ⟨h₁,h₂⟩ := h.transport ha hb hf
  refine ⟨h₁,h₂,?_,?_,h.run.step (h.clear ha hb) hs⟩
  · have h₀ := h.steps; have h₃ := hs.drop
    simp only [newPlan,ntotal,fuel_flip] at h₀ h₃ ⊢; omega
  · intro i
    have h₀ := h.deg i; have h₃ := hs.degree i
    simp only [newPlan,ntotal,stub_flip,incidence] at h₀ h₃ ⊢
    split at h₃ <;> split at h₀ <;> split <;> omega

theorem Track.settled (h : Track net k e (⟨c.lo,p,.done⟩::⟨c.hi,q,.done⟩::r)) :
    Track (net++[c]) k e (newPlan c false p q .done .done .null .null r) := by
  have hn : (Port.done : Code R) ≠ .null := by intro h; cases h
  have ⟨h₁,h₂⟩ := h.transport (o:=false) (l:=.done) (u:=.done) (d:=.null) (g:=.null)
    hn hn ⟨.inr ⟨.inl rfl,.inl rfl⟩,rfl,rfl⟩
  refine ⟨h₁,h₂,?_,?_,h.run.settled (h.clear hn hn)⟩
  · simpa only [newPlan,ntotal,fuel,Port.flip_false,Nat.zero_add] using h.steps
  · intro i; simpa only [newPlan,ntotal,stub,Port.flip_false,Nat.zero_add] using h.deg i

end Coordinated
