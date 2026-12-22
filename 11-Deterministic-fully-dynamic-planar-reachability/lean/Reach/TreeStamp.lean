module
public import Reach.ReadDual

@[expose] public section

/-! Consolidating the two occurrences of each edge into a single decision dictionary. -/
namespace Reach.Foil
open Flux Tape Alg RingCode
variable {V E F : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {L : List E} {U : List V} {W : List F} {u : E → Nat} {v : V → Nat} {f : F → Nat}
  {j : Dart E → Nat} {x y : Dart E} {R : Nat}

abbrev Tags := Tree (Bool × Bool)
def store (t : Cotree.Pick) (a : Cotree.Item) :=
  (a.2.2, Cotree.takeTree t a, Cotree.takeReserve t a)
def collect (G : Cotree.Items) (t : Cotree.Pick) := table (G.map (store t))
def tags (S : Sheet) (R : Nat) := collect (graph S) (flag S R)
def decision (T : Tags) (i : Nat) := (T.get i).getD (false,false)
def branch (T : Tags) (u : E → Nat) (e : E) := (decision T (u e)).1 = true
def red (T : Tags) (u : E → Nat) (e : E) := (decision T (u e)).2 = true

theorem reads {B : List E} {st : Decrement.State F E} {G : Cotree.Items} {t : Cotree.Pick}
    (c : Cotree.Image d L f u G) (w : Cotree.realizes d L B f u st t) (e : E) (m : e ∈ L) :
    (branch (collect G t) u e ↔ Decrement.tree L st e) ∧ (red (collect G t) u e ↔ e ∈ B) := by
  classical
  let z := (decide (Decrement.tree L st e),decide (e ∈ B))
  have val (a b) (k : joins d e a b) : store t (f a,f b,u e) = (u e,z) := by
    obtain ⟨l,r⟩ := w a b e m k
    simp only [store,z,Prod.mk.injEq]
    grind
  have got : (collect G t).get (u e) = some z := by
    apply table_unique
    intro x
    constructor
    · intro q
      obtain ⟨a,o,eq⟩ := List.mem_map.mp q
      obtain ⟨a,b,y,k,g,rfl⟩ := (c.mem _).mp o
      have l : y=e := c.distinct (congrArg Prod.fst eq)
      subst y
      rw [val _ _ g] at eq
      exact congrArg Prod.snd eq
    rintro rfl
    have k : joins d e (d e).1 (d e).2 := .inl rfl
    exact List.mem_map.mpr ⟨_,c.record m k,val _ _ k⟩
  simp [branch,red,decision,got,z]

variable [DecidableEq V] [DecidableEq F] [DecidableEq E] [Inhabited E] {S : Sheet}
namespace Table
variable (h : Table p r u v j S)
  (s : Sphere p d L U W) (o : Orders p d r) (all : ∀ e, e ∈ L)
include h

include s o all in
theorem decisions (cub : Cubic p L) (pos : 0 < R) :
    ∃ B a l st, Decrement.Valid d L B a l R st ∧ (∀ b, ¬st.X b) ∧ R*B.length ≤ W.length ∧
      branch (tags S R) u = Decrement.tree L st ∧ red (tags S R) u = (· ∈ B) := by
  obtain ⟨f,B,a,l,st,g,k,m,z,w⟩ := h.classified s o all cub pos
  have i : Inject f := by
    obtain ⟨j,y,b⟩ := h.dual_names s o all
    have e : f = j := by
      funext x
      obtain ⟨q,rfl⟩ := Naming.has_dart s.dualConnected ⟨default⟩ x
      exact (w q).symm.trans (b q)
    rw [e]; exact @y
  have l := fun e => reads (h.image all i w) z e (all e)
  exact ⟨_,_,_,_,g,k,m,funext fun e => propext (l e).1,funext fun e => propext (l e).2⟩
end Table

end Reach.Foil
