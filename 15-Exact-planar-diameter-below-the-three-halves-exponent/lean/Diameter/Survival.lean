module

public import Diameter.Filter

@[expose] public section

/-!
# Every chosen path survives the angular filter
-/

namespace Diameter.Multiple

open Planar.QCircuit PathOrder Climb

variable {V D F : Type} {A : Layout V D} {face : D → F}
  {w : D → Int} {order ord : D → Nat} {P : Paths A w order} {I : Instance V D}
  {n h f m l r i k : Nat} {L : A.Listing face m} {K : V → Nat}
  {x y : V} {T : Table V D} {e g : Arc V D} {p : Slot V D}

theorem allowed (q : Slice P I L l r) (S : A.Sphere face n h f)
    (ω : Numbered A ord) (mem : x ∈ I.nodes) (ok : Correct P L l r x p)
    (lo : l ≤ i) (hi : i ≤ r) :
    Keep ord p.left p.right ((P.tree (L.point i)).pick x) := by
  by_cases a : i = l
  · subst i; exact .inr (.inl ok.low.symm)
  by_cases b : i = r
  · subst i; exact .inr (.inr (.inl ok.high.symm))
  rw [ok.low,ok.high]
  exact keeps S (base P x) ω
    (q.branch mem (by omega) (by omega) .self)
    (q.branch mem (by omega) (by omega) .self)
    (q.branch mem lo hi .self)
    (outer_cyclic S L _ _ (by omega) (by omega) q.bound)

theorem sponsored (q : Slice P I L l r) (S : A.Sphere face n h f)
    (ω : Numbered A ord) (mem : x ∈ I.nodes) (ok : Correct P L l r x p)
    (openSlot : p.stem = none) {z : D} (atX : A.vertex z = x)
    (allow : Keep ord p.left p.right z) :
    Window (P.reverse x) L l r z ∨ Window (P.reverse x) L l r (A.rev z) := by
  rw [ok.low,ok.high] at allow
  refine charge S L (base P x) ω
    (q.branch mem (by omega) (Nat.le_of_lt q.span) .self)
    (q.branch mem (Nat.le_of_lt q.span) (by omega) .self)
    q.span q.bound atX ?_ allow
  intro eq
  have neg : ¬place P L x l < place P L x r := by
    intro lt
    have k := (ok.direction (ok.low.trans (eq.trans ok.high.symm)) _ .self .self).mpr lt
    simp [openSlot] at k
  have diff : place P L x l ≠ place P L x r := by
    intro h
    exact q.sep (congrArg A.vertex (rank_inj S h))
  change place P L x r < place P L x l
  omega

variable [DecidableEq D]

theorem access (ok : Recorded P L l r K T I.nodes) (p : Open K T x) :
    x ∈ (reduce K ord I T).out.nodes := by
  obtain ⟨u,h,e⟩ := p
  exact retain.mpr ⟨ok.mem h,u,h,e⟩

theorem still_chosen (ok : Recorded P L l r K T I.nodes)
    (lo : l ≤ i) (hi : i ≤ r)
    (a : Present I (L.point i) e.tail) (c : Chosen P (L.point i) x e) :
    let g := short e (see K T e.tail).out
    Present (reduce K ord I T).out (L.point i) g.tail ∧ Chosen P (L.point i) x g := by
  cases hit : (see K T e.tail).out with
  | none =>
    have start := a.resolve_right (by
      intro y
      obtain ⟨p,h,_⟩ := ok.stored _ y
      rw [hit] at h
      contradiction)
    exact ⟨.inl start,c⟩
  | some p =>
    obtain ⟨top,done⟩ := ok.get hit
    rw [short,Option.bind_some]
    split
    next t eq =>
      exact ⟨.inr (access ok (done t eq)),c.extend (top.chosen _ eq _ lo hi)⟩
    next eq => exact ⟨.inr (access ok ⟨p,hit,eq⟩),c⟩

theorem surviving (q : Slice P I L l r) (S : A.Sphere face n h f)
    (ω : Numbered A ord) (ok : Recorded P L l r K T I.nodes) (lo : l ≤ i) (hi : i ≤ r) :
    Preserves P (L.point i) (reduce K ord I T).out := by
  have now := q.live i lo hi
  constructor
  · exact fun u => now.apart (retain.mp u).1
  · intro g m
    obtain ⟨e,p,s⟩ := sent.mp m
    obtain ⟨_,_,_,_,rfl⟩ := send_iff.mp s
    exact ok.short lo hi p q
  intro x m
  obtain ⟨u,p,hit,free⟩ := retain.mp m
  obtain ⟨e,t,a,c⟩ := now.reach _ u
  obtain ⟨b,d⟩ := still_chosen (ord:=ord) ok lo hi a c
  refine ⟨_,sent.mpr ⟨e,t,send_iff.mpr ⟨p,?_,free,?_,rfl⟩⟩,b,d⟩
  · rwa [c.here]
  rw [c.final]
  exact allowed q S ω u (ok.get hit).1 lo hi

end Diameter.Multiple
