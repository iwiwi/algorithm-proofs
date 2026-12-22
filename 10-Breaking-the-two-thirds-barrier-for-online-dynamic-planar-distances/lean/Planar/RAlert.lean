module
public import Planar.RPeak

@[expose] public section

namespace Planar.RAlert
open Planar.RPeak Planar.QCircuit Planar.QCircuit.Layout Planar.Credit
open scoped Classical

variable {V D F U : Type} {n h f m g H M : Nat} {A : Layout V D} {face : D → F}
  {w : D → Nat} {δ : V → V → Nat} {u : Fin g} {x y v t : V} {i : Nat}
  (C : A.Model face n h f w δ) (L : A.Listing face m) (B : Blocks m g)

def name (L : A.Listing face m) (B : Blocks m g) (δ : V → V → Nat) (u : Fin g) (v : V) :=
  key δ (L.point (B.lo u)) (L.point (B.hi u)) v

def defect (L : A.Listing face m) (B : Blocks m g) (δ : V → V → Nat)
    (u : Fin g) (v x : V) := ∃ i, B.has u i ∧ ¬Via δ v (L.point i) x

def meet (L : A.Listing face m) (B : Blocks m g) (δ : V → V → Nat)
    (u : Fin g) (v x : V) := Meeting δ (L.point (B.lo u)) (L.point (B.hi u)) v x

include C in
theorem defect_bad (p : meet L B δ u v x) (t : defect L B δ u v x) :
    C.reject L (B.lo u) (B.hi u) v := by
  obtain ⟨i,k,q⟩ := t
  exact Classical.byContradiction fun ok => q (C.accepts L p ok k.1 k.2 (B.bound _))

include C in
theorem few (v : V) : (Index.fin g).count
    (fun u => ∃ x, meet L B δ u v x ∧ defect L B δ u v x) ≤ 1 := by
  apply Index.le_one
  rintro a b ⟨x,p,q⟩ ⟨y,s,t⟩
  have a₁ := defect_bad C L B p q
  have b₁ := defect_bad C L B s t
  rcases Nat.lt_trichotomy a.val b.val with h|h|h
  · exact False.elim (C.at_most_one L (B.range a) (Nat.le_of_lt (B.order _ _ h))
      (B.range b) (B.bound b) a₁ b₁)
  · exact Fin.ext h
  · exact False.elim (C.at_most_one L (B.range b) (Nat.le_of_lt (B.order _ _ h))
      (B.range a) (B.bound a) b₁ a₁)

def gap (L : A.Listing face m) (δ : V → V → Nat) (v t : V) (i : Nat) : Int :=
  (δ (L.point i) v:Int) - δ (L.point i) t

include C in
theorem flat (p : meet L B δ u t x) (ok : ¬defect L B δ u t x)
    (same : gap L δ v t (B.lo u) = gap L δ v t (B.hi u))
    (inside : B.has u i) : gap L δ v t i ≤ gap L δ v t (B.lo u) := by
  have k : name L B δ u t = name L B δ u v := by
    unfold gap at same
    unfold name key; omega
  have a := (C.E.transfer C.G C.c k p).1
  have b := p.common.1
  have z : Via δ t (L.point i) x := Classical.byContradiction fun no => ok ⟨_,inside,no⟩
  have q := C.E.triangle (L.point i) x v
  unfold Via at a b z
  unfold gap
  omega

def flank (B : Blocks m g) (p : Nat → Int) (u : Fin g) :=
  high B p u = peak B p ∧ p (B.lo u) ≠ p (B.hi u)

include C in
theorem flanks (v t : V) : (Index.fin g).count (flank B (gap L δ v t)) ≤ 2 := by
  let p := gap L δ v t
  let z := peak B p
  refine Nat.le_trans (Index.count_le _ ?_) (B.two L C.G
    (C.E.pref v t z false) (C.E.other_pref v t z false))
  intro u a
  have a' : max (p (B.lo u)) (p (B.hi u)) = z ∧ p (B.lo u) ≠ p (B.hi u) := a
  by_cases q : p (B.lo u) < z
  · have r : p (B.hi u) = z := by omega
    exact ⟨⟨_,B.at_lo u,Or.inl q⟩,_,B.at_hi u,fun h => h.elim (show ¬p (B.hi u) < z by omega) (fun a => Bool.noConfusion a.2)⟩
  · have r : p (B.hi u) < z := by omega
    exact ⟨⟨_,B.at_hi u,Or.inl r⟩,_,B.at_lo u,fun h => h.elim q (fun a => Bool.noConfusion a.2)⟩

def warn (L : A.Listing face m) (B : Blocks m g) (w : D → Nat) (δ : V → V → Nat)
    (d : D) (v : V) (x : Fin g → V) (u : Fin g) :=
  A.Uses w δ v d (L.point (B.lo u)) ∨ A.Uses w δ v d (L.point (B.hi u)) ∨
    flank B (gap L δ v (A.vertex d)) u ∨ defect L B δ u (A.vertex d) (x u)

include C in
theorem detect {d : D} {x : Fin g → V}
    (p : meet L B δ u (A.vertex d) (x u)) (a : B.meets L (A.Uses w δ v d) u) :
    warn L B w δ d v x u := by
  obtain ⟨i,t,h⟩ := a
  by_cases l : A.Uses w δ v d (L.point (B.lo u))
  · exact Or.inl l
  by_cases r : A.Uses w δ v d (L.point (B.hi u))
  · exact Or.inr (Or.inl r)
  refine Or.inr (Or.inr ?_)
  let F := gap L δ v (A.vertex d)
  have lt (j : Nat) (no : ¬A.Uses w δ v d (L.point j)) : F j < F i := by
    have bd := C.E.triangle (L.point j) (A.vertex d) v
    have f := C.E.forward d v
    unfold Uses at h no
    unfold F gap; omega
  have c := lt _ l
  have e := lt _ r
  by_cases eq : F (B.lo u) = F (B.hi u)
  · right; exact Classical.byContradiction fun ok =>
      (show ¬ F i ≤ F (B.lo u) by omega) (flat C L B p ok eq t)
  · left; exact ⟨inside (C.E.circular C.G L v (A.vertex d)) t c e,eq⟩


variable (I : Index U M) (row : U → V)

def signal (L : A.Listing face m) (B : Blocks m g) (row : U → V)
    (w : D → Nat) (δ : V → V → Nat) (d : D) (x : Fin g → V) (u : Fin g) (r : U) :=
  warn L B w δ d (row r) x u

def extra (L : A.Listing face m) (B : Blocks m g) (w : D → Nat) (δ : V → V → Nat)
    (d : D) (v : V) (u : Fin g) :=
  B.mixed L (A.Uses w δ v d) u ∨ flank B (gap L δ v (A.vertex d)) u ∨
    ∃ y, meet L B δ u (A.vertex d) y ∧ defect L B δ u (A.vertex d) y

include C in
theorem extras (d : D) (v : V) : (Index.fin g).count (extra L B w δ d v) ≤ 5 := by
  let J := Index.fin g
  let a := B.mixed L (A.Uses w δ v d)
  let b := flank B (gap L δ v (A.vertex d))
  let c := fun u => ∃ y, meet L B δ u (A.vertex d) y ∧ defect L B δ u (A.vertex d) y
  have p : J.count a ≤ 2 := B.two L C.G (C.E.use_yes v d) (C.E.use_no v d)
  have q : J.count b ≤ 2 := flanks C L B v (A.vertex d)
  have r : J.count c ≤ 1 := few C L B (A.vertex d)
  have s := J.many (P:=extra L B w δ d v) (Q:=a) (R:=fun u => b u ∨ c u) (fun _ h => h)
  have t := J.many (P:=fun u => b u ∨ c u) (Q:=b) (R:=c) (fun _ h => h)
  change J.count (extra L B w δ d v) ≤ 5
  omega

variable {d : D} {a : Fin g → V}

theorem only (p : meet L B δ u (A.vertex d) (a u))
    (z : warn L B w δ d v a u) (ok : ¬extra L B w δ d v u) :
    name L B δ u v = name L B δ u (A.vertex d) := by
  have someHit : B.meets L (A.Uses w δ v d) u := by
    rcases z with l|r|s|t
    · exact ⟨_,B.at_lo _,l⟩
    · exact ⟨_,B.at_hi _,r⟩
    · exact False.elim (ok (.inr (.inl s)))
    · exact False.elim (ok (.inr (.inr ⟨_,p,t⟩)))
  have all (i) (inside : B.has u i) : A.Uses w δ v d (L.point i) :=
    Classical.byContradiction fun no => ok (.inl ⟨someHit,_,inside,no⟩)
  have l := all _ (B.at_lo _)
  have r := all _ (B.at_hi _)
  unfold Uses at l r
  unfold name key; omega

include C in
theorem deletion (p : ∀ u, meet L B δ u (A.vertex d) (a u))
    (old : Fin g → U → Prop)
    (cap : ∀ u k, I.count (fun r => old u r ∧ name L B δ u (row r) = k) ≤ H) :
    total (fun u => I.count (fun r => old u r ∧ signal L B row w δ d a u r))
      (Index.fin g).list ≤ 5*M + H*g := by
  let bad u r := extra L B w δ d (row r) u
  let J := Index.fin g
  have small : total (fun u => I.count (bad u)) J.list ≤ 5*M := by
    unfold Index.count Index.mass
    rw [total_swap]
    have t : total (fun r => J.count fun u => bad u r) I.list ≤ 5*I.list.length :=
      total_bound _ (fun r _ => extras C L B d (row r))
    rwa [I.length] at t
  have all (u) (_ : u ∈ J.list) :
      I.count (fun r => old u r ∧ signal L B row w δ d a u r) ≤ I.count (bad u) + H := by
    let k := name L B δ u (A.vertex d)
    refine Nat.le_trans (I.many (Q:=bad u)
      (R:=fun r => old u r ∧ name L B δ u (row r) = k) ?_) (Nat.add_le_add_left (cap u k) _)
    intro r h
    by_cases e : bad u r
    · exact .inl e
    · exact .inr ⟨h.1,only L B (p u) h.2 e⟩
  have t := total_le _ _ _ all
  rw [total_add,total_const,J.length] at t
  exact Nat.le_trans t (Nat.add_le_add_right small _)

end Planar.RAlert
