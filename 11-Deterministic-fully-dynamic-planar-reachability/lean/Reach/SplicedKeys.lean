module
public import Reach.RayMap

@[expose] public section

/-! Two image swaps give the new cyclic order. Fresh endpoints use their own new key as the corner. -/
namespace Reach.Rotation
open Wagner Flux Tape Model
variable {n : Nat} {G H X Y : Graph n} {x y z : Fin n}

variable {A B : Type} {s : Rig A} {p : A → Fin n} {r : Key n → Key n}
variable {u v e : Key n}

theorem image_trade (f : A → B) (i : Inject f) (x y z) :
    f (trade x y z) = trade (f x) (f y) (f z) := by
  by_cases a : z = x
  · subst z; rw [trade_left,trade_left]
  by_cases b : z = y
  · subst z; rw [trade_right,trade_right]
  rw [trade_else a b,trade_else (mt i a) (mt i b)]

theorem same_trade (x y : A) : trade x x y = y := by
  by_cases m : y = x
  · rw [m,trade_left]
  exact trade_else m m

def attach (G : Graph n) (x y : Fin n) : Graph n := fun a b => G a b ∨ pairOf x y a b

def fixNew (x y : Fin n) (r : Key n → Key n) (e : Key n) :=
  if e = (x,y) ∨ e = (y,x) then e else r e

noncomputable def joinAt (x y : Fin n) (u v : Key n) (r : Key n → Key n) (e : Key n) :=
  trade v (y,x) (trade u (x,y) (fixNew x y r e))

theorem joinAt_old (ne : x ≠ y) (l : e ≠ (x,y)) (k : e ≠ (y,x)) (i : r e ≠ (x,y))
    (j : r e ≠ (y,x)) (u v : Key n) :
    r e = joinAt x y u v r e ∨ joinAt x y u v r e = (x,y) ∨
      joinAt x y u v r e = (y,x) := by
  unfold joinAt
  rw [fixNew,ite_eq_right (fun h => h.elim l k)]
  by_cases p : r e = u
  · subst u; rw [trade_left]
    by_cases t : (x,y) = v
    · subst v; rw [trade_left]; exact .inr (.inr rfl)
    have q : (x,y) ≠ (y,x) := fun h => ne (congrArg Prod.fst h)
    rw [trade_else t q]; exact .inr (.inl rfl)
  rw [trade_else p i]
  by_cases m : r e = v
  · subst v; rw [trade_left]; exact .inr (.inr rfl)
  rw [trade_else m j]; exact .inl rfl

structure Missing (G : Graph n) (x y : Fin n) : Prop where
  diff : x ≠ y
  left : ¬G x y
  right : ¬G y x

theorem Missing.spot (k : Missing G x y) (m : active G e) : e ≠ (x,y) ∧ e ≠ (y,x) :=
  ⟨fun h => k.left (h ▸ m : active G (x,y)),fun h => k.right (h ▸ m : active G (y,x))⟩

theorem Missing.untouched (k : Missing G x y) (m : active G e) (r) :
    fixNew x y r e = r e :=
  ite_eq_right (fun q => q.elim (k.spot m).1 (k.spot m).2)

theorem RayMap.name_unique (l : RayMap s p G r) (m : Missing G x y)
    {b : Rig (A ⊕ Bool)} (w : b.t = (s.union seed).t) :
    Inject (seen b (extend p x y)) := by
  unfold seen; rw [w]
  have q (i) : p i ≠ x ∨ p (s.t i) ≠ y := by
    by_cases k : p i = x
    · exact .inr (fun e => (m.spot (e:=seen s p i) (l.edge i)).1 (Prod.ext k e))
    exact .inl k
  have j (i) : p i ≠ y ∨ p (s.t i) ≠ x := by
    by_cases k : p i = y
    · exact .inr (fun e => (m.spot (e:=seen s p i) (l.edge i)).2 (Prod.ext k e))
    exact .inl k
  rintro (i|(_|_)) (k|(_|_)) e
  · exact congrArg _ (l.one e)
  all_goals simp [extend,Wagner.ends,Rig.union,seed] at e ⊢ <;> have := m.diff <;> grind

theorem RayMap.edges (l : RayMap s p G r) {b : Rig (A ⊕ Bool)}
    (w : b.t = (s.union seed).t) (x y : Fin n) (e) :
    ran (seen b (extend p x y)) e ↔ active (attach G x y) e := by
  unfold seen; rw [w]
  constructor
  · rintro ⟨i|(_|_),rfl⟩
    · exact .inl (l.edge i)
    · exact .inr (.inl ⟨rfl,rfl⟩)
    exact .inr (.inr ⟨rfl,rfl⟩)
  rintro (q|⟨t,u⟩|⟨t,u⟩)
  · obtain ⟨i,k⟩ := (l.hits e).mpr q
    exact ⟨.inl i,k⟩
  · exact ⟨.inr false,Prod.ext t.symm u.symm⟩
  exact ⟨.inr true,Prod.ext t.symm u.symm⟩

theorem RayMap.pair_order (l : RayMap s p G r) (m : Missing G x y)
    (i : A ⊕ Bool) :
    seen (s.union seed) (extend p x y) ((s.union seed).r i) =
      fixNew x y r (seen (s.union seed) (extend p x y) i) := by
  cases i with
  | inl z =>
    change seen s p (s.r z) = fixNew x y r (seen s p z)
    rw [m.untouched (e:=seen s p z) (l.edge z),l.order]
  | inr t =>
    cases t
    · exact (ite_eq_left (show (x,y) = (x,y) ∨ (x,y) = (y,x) from .inl rfl)).symm
    exact (ite_eq_left (show (y,x) = (x,y) ∨ (y,x) = (y,x) from .inr rfl)).symm

end Reach.Rotation
