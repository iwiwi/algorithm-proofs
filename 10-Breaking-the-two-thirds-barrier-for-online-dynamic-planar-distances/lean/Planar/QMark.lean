module
public import Planar.QGroups

@[expose] public section

namespace Planar.QCircuit
open Planar.Target Planar.Credit
open scoped Classical

variable {U V D F : Type} {n f h m g M : Nat} {A : Layout V D} {face : D → F}

theorem Index.le_one (I : Index U n) {P : U → Prop}
    (single : ∀ a b, P a → P b → a = b) : I.count P ≤ 1 :=
  total_pick I.list I.unique _ single (fun _ _ => Nat.le_refl _)

theorem Index.le_two (I : Index U n) {P : U → Prop}
    (pair : ∀ a b c, P a → P b → P c → b ≠ a → c ≠ a → b = c) : I.count P ≤ 2 := by
  by_cases h : ∃ a, P a
  · obtain ⟨a,p⟩ := h
    have k : I.count (fun b => P b ∧ b ≠ a) ≤ 1 :=
      I.le_one (fun _ _ q r => pair _ _ _ p q.1 r.1 q.2 r.2)
    have t := I.many (P:=P) (Q:=fun b => b=a) (R:=fun b => P b ∧ b ≠ a)
      (fun b g => by by_cases e : b = a <;> simp [e,g])
    rw [I.single] at t
    omega
  · have e : I.count P = 0 := I.zero _ (fun a u => h ⟨a,u⟩)
    omega

namespace Layout
variable {w w' : D → Nat} {δ δ' : V → V → Nat}
  {v : V} {d : D} {u z : Fin g} {i j k : Nat}

namespace Blocks
variable (B : Blocks m g) (L : A.Listing face m)

theorem distinct (ok : A.Valid face) (ne : u ≠ z)
    (a : L.number (B.lo u) ≤ i) (b : i < L.number (B.hi u))
    (c : L.number (B.lo z) ≤ j) (e : j < L.number (B.hi z)) :
    L.dart i ≠ L.dart j := by
  rcases Nat.lt_trichotomy u.val z.val with lt|lt|lt
  · have p := L.strict (B.order _ _ lt) (B.valid (B.at_lo _))
    exact offset_ne (L.along ok (B.bound z)) (by omega) (Nat.le_of_lt e)
  · exact False.elim (ne (Fin.ext lt))
  · have p := L.strict (B.order _ _ lt) (B.valid (B.at_lo _))
    exact Ne.symm (offset_ne (L.along ok (B.bound u)) (by omega) (Nat.le_of_lt b))

theorem two (G : A.Sphere face n h f) {P : V → Prop} (a : A.Connected P)
    (b : A.Connected (Neg P)) : (Index.fin g).count (B.mixed L P) ≤ 2 := by
  apply Index.le_two
  intro u v t a₁ b₁ c₁ vu tu
  obtain ⟨r,p,q,s⟩ := B.crossing L P G.toValid a₁
  obtain ⟨x,i,j,y⟩ := B.crossing L P G.toValid b₁
  obtain ⟨l,d,e,k⟩ := B.crossing L P G.toValid c₁
  have h : A.Bond P := ⟨a,b,_,s⟩
  have same (j) := (L.face_at G.toValid j).symm.trans (L.face_at G.toValid r)
  have eq := h.face_degree G s y k (same x) (same l)
    (B.distinct L G.toValid vu i j p q) (B.distinct L G.toValid tu d e p q)
  exact Classical.byContradiction fun ne => B.distinct L G.toValid ne i j d e eq

end Blocks

namespace Model
variable (C : A.Model face n h f w δ) (L : A.Listing face m) (B : Blocks m g)

def marked (d : D) (v : V) := B.meets L (A.Uses w δ v d)

def exceptional (d : D) (v : V) (u : Fin g) :=
  B.mixed L (A.Uses w δ v d) u ∨ C.reject L (B.lo u) (B.hi u) v

noncomputable def label (u : Fin g) (v : V) := C.name L (B.lo u) (B.hi u) v

theorem few (v : V) (d : D) : (Index.fin g).count (C.exceptional L B d v) ≤ 3 := by
  have a := B.two L C.G (C.E.use_yes v d) (C.E.use_no v d)
  have b : (Index.fin g).count (fun i => C.reject L (B.lo i) (B.hi i) v) ≤ 1 := by
    apply Index.le_one
    intro i j s t
    rcases Nat.lt_trichotomy i.val j.val with h|h|h
    · exact False.elim (C.at_most_one L (B.range i) (Nat.le_of_lt (B.order _ _ h))
        (B.range j) (B.bound j) s t)
    · exact Fin.ext h
    · exact False.elim (C.at_most_one L (B.range j) (Nat.le_of_lt (B.order _ _ h))
        (B.range i) (B.bound i) t s)
  have z := (Index.fin g).many (P:=C.exceptional L B d v)
    (Q:=B.mixed L (A.Uses w δ v d)) (R:=fun i => C.reject L (B.lo i) (B.hi i) v)
    (fun _ h => h)
  omega

theorem common (hit : B.meets L (A.Uses w δ v d) u) (ok : ¬C.exceptional L B d v u) :
    C.label L B u v = .inl (key δ (L.point (B.lo u)) (L.point (B.hi u)) (A.vertex d)) := by
  have all (i) (h : B.has u i) : A.Uses w δ v d (L.point i) :=
    Classical.byContradiction fun no => ok (.inl ⟨hit,_,h,no⟩)
  exact C.shared_key L (all _ (B.at_lo _)) (all _ (B.at_hi _)) (fun no => ok (.inr no))

theorem deletions (I : Index U M) (row : U → V) (old : Fin g → U → Prop) (H : Nat)
    (bound : ∀ u k, I.count (fun r => old u r ∧ C.label L B u (row r) = k) ≤ H)
    (d : D) : total (fun u => I.count (fun r => old u r ∧ B.meets L (A.Uses w δ (row r) d) u))
      (Index.fin g).list ≤ 3*M + H*g := by
  let exc u r := C.exceptional L B d (row r) u
  let J := Index.fin g
  have small : total (fun u => I.count (exc u)) J.list ≤ 3*M := by
    unfold Index.count Index.mass
    rw [total_swap]
    have t : total (fun r => J.count fun u => exc u r) I.list ≤ 3*I.list.length :=
      total_bound _ (fun r _ => C.few L B (row r) d)
    rwa [I.length] at t
  have all (u) (_ : u ∈ J.list) :
      I.count (fun r => old u r ∧ B.meets L (A.Uses w δ (row r) d) u) ≤ I.count (exc u) + H := by
    let k : Int ⊕ V := .inl (key δ (L.point (B.lo u)) (L.point (B.hi u)) (A.vertex d))
    refine Nat.le_trans (I.many (Q:=exc u)
      (R:=fun r => old u r ∧ C.label L B u (row r) = k) ?_) (Nat.add_le_add_left (bound u k) _)
    intro r h
    by_cases p : exc u r
    · exact .inl p
    · exact .inr ⟨h.1,C.common L B h.2 p⟩
  have t := total_le _ _ _ all
  rw [total_add,total_const,J.length] at t
  exact Nat.le_trans t (Nat.add_le_add_right small _)

end Model
end Layout
end Planar.QCircuit
