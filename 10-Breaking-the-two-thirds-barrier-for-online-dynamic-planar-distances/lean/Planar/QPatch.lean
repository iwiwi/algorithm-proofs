module
public import Planar.QCache

@[expose] public section

namespace Planar.QMinimum
open Tree

variable {d e : Score} {n m k h a b i j l r : Nat} {f g : Owners} {t s : Tree}
  {v w : Cache} {z : Option Nat} {x : Option Cell} {A B : Set}

theorem Least.transfer (p : Least d A f x) (same : ∀ j, A j → ∀ i, f j = some i → d i j = e i j)
    (eq : ∀ j, A j → f j = g j) : Least e A g x := by
  refine ⟨?_,?_⟩
  · intro y h
    obtain ⟨q,c⟩ := p.sound _ h
    exact ⟨q,(eq _ q).symm.trans c⟩
  · intro y q
    have a : Offers A f y := ⟨q.1,(eq _ q.1).trans q.2⟩
    obtain ⟨p',u,b⟩ := p.least y a
    have c := p.sound _ u
    refine ⟨p',u,?_⟩
    unfold value
    rw [←same _ c.1 _ c.2,←same _ a.1 _ a.2]
    exact b

theorem Built.offset (p : Built (transpose d) n t a b) (u : Nat → Int) :
    Built (transpose (fun i j => u i + d i j)) n t a b := by
  induction p with
  | void => exact .void _ _
  | tip => exact .tip _
  | branch l h _ _ x y =>
    exact .branch l (fun k b => Min.offset (h k b) u) x y

theorem Cache.Ready.transfer (p : Ready d f a b t w) (u : Built (transpose d) n t a b)
    (same : ∀ j, t.rows j → ∀ i, f j = some i → d i j = e i j)
    (eq : ∀ j, t.rows j → f j = g j) : Ready e g a b t w := by
  induction p with
  | clear h => exact .clear (fun j v => (eq j v).symm.trans (h j v))
  | one h ok => exact .one (fun j v => (eq j v).symm.trans (h j v)) (ok.transfer same eq)
  | @fork a b t _ _ _ long _ _ ok l r =>
    have q (j) (v : t.left.rows j) := (u.parts long).mpr (.inl v)
    have z (j) (v : t.right.rows j) := (u.parts long).mpr (.inr v)
    exact .fork long (l (u.left_part long) (fun j v => same _ (q j v)) (fun j v => eq _ (q j v)))
      (r (u.right_part long) (fun j v => same _ (z j v)) (fun j v => eq _ (z j v)))
      (ok.transfer same eq)

namespace Cache

def outside (l r a b : Nat) := b ≤ l ∨ r ≤ a
def covered (l r a b : Nat) := l ≤ a ∧ b ≤ r

instance (l r a b) : Decidable (outside l r a b) := by unfold outside;infer_instance
instance (l r a b) : Decidable (covered l r a b) := by unfold covered;infer_instance

def patch (d : Score) (l r : Nat) (z : Option Nat) :
    Nat → Nat → Nat → Tree → Tree → Cache → Cache
  | 0,a,b,_,s,w => if outside l r a b then w else paint s z
  | h+1,a,b,t,s,w =>
    if outside l r a b then w else if covered l r a b then paint s z else
      let c := (a+b)/2
      let (u,v) := push t w
      glue d (patch d l r z h a c t.left s.left u)
        (patch d l r z h c b t.right s.right v)

/-- On each disjoint interval the live-column tree is preserved literally.
    A change on a covered interval may replace it entirely. -/
inductive Local (l r : Nat) : Nat → Nat → Tree → Tree → Prop where
  | same {a b : Nat} {t : Tree} : Local l r a b t t
  | middle {a b : Nat} {t s : Tree} (meet : ¬outside l r a b) (all : covered l r a b) :
      Local l r a b t s
  | split {a b : Nat} {t s : Tree} (meet : ¬outside l r a b)
      (first : Local l r a ((a+b)/2) t.left s.left)
      (last : Local l r ((a+b)/2) b t.right s.right) : Local l r a b t s

theorem Local.eq (h : Local l r a b t s) (q : outside l r a b) : t = s := by
  cases h with
  | same => rfl
  | middle u | split u => contradiction

theorem Local.parts (h : Local l r a b t s) (q : ¬covered l r a b) :
    Local l r a ((a+b)/2) t.left s.left ∧ Local l r ((a+b)/2) b t.right s.right := by
  cases h with
  | same => exact ⟨.same,.same⟩
  | middle _ u => contradiction
  | split _ x y => exact ⟨x,y⟩

theorem change_local (d : Score) (m : Nat) (z : Bool) (lo : a ≤ i) (hi : i < b)
    (size : b-a ≤ 2^h) :
    Local i (i+1) a b t (change d m i z h a b t) := by
  have hit : ¬outside i (i+1) a b := by unfold outside;omega
  induction h generalizing a b t with
  | zero =>
    rw [Nat.pow_zero] at size
    exact .middle hit (by unfold covered;omega)
  | succ h ih =>
    rw [Nat.pow_succ] at size
    rw [change]
    split
    · dsimp only
      split
      · rename_i u
        exact .split hit (ih (t:=t.left) lo u (by omega) (by unfold outside;omega)) .same
      · exact .split hit .same (ih (t:=t.right) (by omega) hi (by omega) (by unfold outside;omega))
    · exact .middle hit (by unfold covered;omega)

def Overlay (l r : Nat) (z : Option Nat) (f g : Owners) (s : Tree) :=
  ∀ j, s.rows j → g j = if l ≤ j ∧ j < r then z else f j

theorem within (p : Built (transpose d) n s a b) (ok : Overlay l r z f g s)
    (fit : ∀ j, s.rows j → ∀ i, g j = some i → i < n) (q : covered l r a b) :
    Ready d g a b s (paint s z) := by
  have h j (w : s.rows j) : g j = z := by
    rw [ok j w,ite_eq_left];have := p.range j w;unfold covered at q;omega
  cases z with
  | none => exact .clear h
  | some i => exact painted p (fun j w => fit j w _ (h j w)) h

theorem Ready.patch (p : Ready d f a b t w) (u : Built (transpose d) n t a b)
    (v : Built (transpose d) n s a b)
    (old : ∀ j, t.rows j → ∀ i, f j = some i → i < n)
    (fit : ∀ j, s.rows j → ∀ i, g j = some i → i < n)
    (ok : Overlay l r z f g s) (locality : Local l r a b t s) (size : b-a ≤ 2^h) :
    Ready d g a b s (Cache.patch d l r z h a b t s w) := by
  induction h generalizing t s a b w with
  | zero =>
    rw [Cache.patch,Nat.pow_zero] at *
    split
    · rename_i q
      obtain rfl := locality.eq q
      refine p.transfer u (fun _ _ _ _ => rfl) (fun j x => ?_)
      rw [ok j x,ite_eq_right];have := v.range j x;unfold outside at q;omega
    · exact within v ok fit (by unfold covered;unfold outside at *;omega)
  | succ h ih =>
    rw [Nat.pow_succ] at size
    rw [Cache.patch]
    by_cases q : outside l r a b
    · rw [ite_eq_left q]
      obtain rfl := locality.eq q
      refine p.transfer u (fun _ _ _ _ => rfl) (fun j x => ?_)
      rw [ok j x,ite_eq_right];have := v.range j x;unfold outside at q;omega
    rw [ite_eq_right q]
    by_cases all : covered l r a b
    · rw [ite_eq_left all];exact within v ok fit all
    rw [ite_eq_right all]
    have long : a+1 < b := by unfold outside at q;unfold covered at all;omega
    have a₀ := p.push u long old
    have a₁ := locality.parts all
    have l₁ j (x : s.left.rows j) := (v.parts long).mpr (.inl x)
    have r₁ j (x : s.right.rows j) := (v.parts long).mpr (.inr x)
    refine Ready.glue v long ?_ ?_
    · exact ih a₀.1 (u.left_part long) (v.left_part long)
        (fun j x => old _ ((u.parts long).mpr (.inl x))) (fun j x => fit _ (l₁ j x))
        (fun j x => ok _ (l₁ j x)) a₁.1 (by omega)
    · exact ih a₀.2 (u.right_part long) (v.right_part long)
        (fun j x => old _ ((u.parts long).mpr (.inr x))) (fun j x => fit _ (r₁ j x))
        (fun j x => ok _ (r₁ j x)) a₁.2 (by omega)

end Cache
end Planar.QMinimum
