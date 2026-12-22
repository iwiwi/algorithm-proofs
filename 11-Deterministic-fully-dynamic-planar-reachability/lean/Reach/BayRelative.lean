module
public import Reach.BayDark

@[expose] public section

/-! Parity forces the two possible modes on a child, including if only one face is occupied. -/
namespace Reach.Bay
open Flux Tape Alg
variable {E F : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {a : Signal Nat} {k : Signal E} {u : E → Nat} {j : Dart E → Nat}
  {L : List E} {W : List F} {i : F → F} {x y z : Dart E} {w : List (Dart E)}
  {t : F} {b : Bool} {n m g : Nat}
variable {S : Sheet} [DecidableEq E] [DecidableEq F]
variable {A : Signal Nat} {K : Signal E} {I : F → F} {P : Sheet}
  {z : Signal E}

omit [DecidableEq E] in
theorem charge_partner (h : Universe W) (D : Ends F E) (L : List E) (z : Signal E)
    (t : F) (e : balance D L z t = true) :
    ∃ v, v ≠ t ∧ balance D L z v = true := by
  apply Classical.byContradiction
  intro no
  have s : inner W (balance D L z) (fun _ => true) = true := by
    apply single_charge h.unique (h.all t) e rfl
    intro v _ w _
    exact Classical.byContradiction (fun k => no ⟨v,k,w⟩)
  rw [incidence h,orthogonal (L:=L) (a:=z) (b:=delta D (fun _ => true)) (fun _ _ _ => rfl)] at s
  contradiction

omit [DecidableEq E] in
theorem dark_cover (s : Log p d r a k L) (m : t ≠ s.f false) (n : t ≠ s.f true) :
    Dark p (relabel d s.index) a k t := by
  intro x v
  cases e : k x.1
  · rcases s.choice.cover ⟨x,v.1,e⟩ with w|w
    · exact (m (v.2.symm.trans w)).elim
    · exact (n (v.2.symm.trans w)).elim
  rfl

omit [DecidableEq E] in
theorem two_values (s : Log p d r a k L) (q : Quiet p (relabel d s.index) a k L z) :
    balance (relabel d s.index) (L.filter k) z = zero ∨
    balance (relabel d s.index) (L.filter k) z = plus (unit (s.f false)) (unit (s.f true)) := by
  let β := balance (relabel d s.index) (L.filter k) z
  have nz {v : F} (e : β v = true) : v = s.f false ∨ v = s.f true := by
    by_cases m : v = s.f false
    · exact .inl m
    exact .inr (Classical.byContradiction (fun n => Bool.noConfusion
      (e.symm.trans (q v (dark_cover s m n)))))
  have u : ∃ W, Universe (X:=F) W := by
    cases e : s.two
    · exact ⟨_,s.choice.single e⟩
    exact ⟨_,s.choice.all e false⟩
  obtain ⟨W,g⟩ := u
  have tie : β (s.f false) = β (s.f true) := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      obtain ⟨v,n,t⟩ := charge_partner g _ _ _ _ h
      exact (nz t).resolve_left n ▸ t
    intro h
    obtain ⟨v,n,t⟩ := charge_partner g _ _ _ _ h
    exact (nz t).resolve_right n ▸ t
  cases e : β (s.f false)
  · left; funext t
    change β t = false
    cases a : β t
    · rfl
    rcases nz a with rfl|rfl <;> simp_all
  right
  have ne : s.f false ≠ s.f true := by
    obtain ⟨v,n,t⟩ := charge_partner g _ _ _ _ e
    exact fun k => n (((nz t).resolve_left n).trans k.symm)
  funext t
  change β t = _
  by_cases m : t = s.f false
  · rw [m,e]; simp [plus,unit,ne]
  by_cases n : t = s.f true
  · rw [n,←tie,e]; simp [plus,unit,Ne.symm ne]
  change balance _ _ _ _ = _
  rw [q _ (dark_cover s m n)]; simp [plus,unit,m,n]

def Fits (p : Ends Nat E) (k : Signal E) (z y : Signal E) (b : Bool) (c : Signal Nat) :=
  ∀ e, k e = true → (z e ^^ (if b then y e else false)) = delta p c e

theorem Atlas.relative (h : Atlas p d r a k L i u j S) (w : Atlas p d r A K L I u j P)
    (e : ∀ x, a x = true → A x = true) (f : ∀ x, k x = true → K x = true) :
    ∃ b c, Fits p k (volt p u P) (volt p u S) b c := by
  obtain ⟨s,rfl,m⟩ := h.aligned
  rcases two_values s (inherit_quiet s w.land e f w.quiet) with v|v
  · obtain ⟨c,t⟩ := h.land.plane.zero v
    refine ⟨false,c,fun x y => ?_⟩
    simpa using t x (List.mem_filter.mpr ⟨h.land.labels x,y⟩)
  obtain ⟨c,t⟩ := h.land.plane.gauge (v.trans (m.charge h).symm)
  exact ⟨true,c,fun x y => t x (List.mem_filter.mpr ⟨h.land.labels x,y⟩)⟩

end Reach.Bay
