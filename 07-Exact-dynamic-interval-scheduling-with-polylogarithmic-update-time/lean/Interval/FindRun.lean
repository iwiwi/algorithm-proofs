module

public import Interval.Trim

@[expose] public section

/-!
Read a point or sample a mark in a closed range. A range search
follows one path until the split, then at most two single paths.
-/
namespace Interval.Direct.Rope

variable {τ : Domain}

def get (x : Point τ) : Rope τ → Tag τ
  | .run e => e
  | .node _ _ _ k l r => if x.lt k then get x l else get x r

def read (t : Rope τ) (x : Point τ) : Value τ := (get x t).getD ⟨0,x⟩

def fromKey (p : Point τ) : Rope τ → Tag τ
  | .run e => e
  | .node _ _ _ k l r =>
    if p.lt k then pick (fromKey p l) r.sample else fromKey p r

def untilKey (q : Point τ) : Rope τ → Tag τ
  | .run e => e
  | .node _ _ _ k l r =>
    if q.lt k then untilKey q l else pick l.sample (untilKey q r)

def extract (p q : Point τ) : Rope τ → Tag τ
  | .run e => e
  | .node _ _ _ k l r =>
    if q.lt k then extract p q l
    else if p.lt k then pick (fromKey p l) (untilKey q r)
    else extract p q r

def Hit (X : Times τ) (F : Picture) (a b : Nat) : Tag τ → Prop
  | none => ∀ x, a ≤ x → x < b → F x = none
  | some v => Safe X (some v) ∧ ∃ x, a ≤ x ∧ x < b ∧ F x = some (v.val X)

variable {X : Times τ} {F : Picture} {a b c B : Nat} {t : Rope τ} {x p q : Point τ}
  {e g : Tag τ}

theorem Hit.glue (ac : a ≤ c) (cb : c ≤ b) (left : Hit X F a c e)
    (right : Hit X F c b g) : Hit X F a b (pick e g) := by
  cases e with
  | some u =>
    obtain ⟨safe, y, ay, yc, h⟩ := left
    exact ⟨safe, y, ay, by omega, h⟩
  | none =>
    cases g with
    | some v =>
      obtain ⟨safe, y, cy, yb, h⟩ := right
      exact ⟨safe, y, by omega, yb, h⟩
    | none =>
      intro y ay yb
      by_cases h : y < c
      · exact left y ay h
      exact right y (by omega) yb

theorem Hit.run {l r : Nat} (al : a ≤ l) (lr : l < r) (rb : r ≤ b)
    (safe : Safe X e) (same : ∀ x, a ≤ x → x < b → tagVal X e = F x) :
    Hit X F l r e := by
  cases e with
  | none => exact fun x lx xr => (same x (by omega) (by omega)).symm
  | some v => exact ⟨safe,l,Nat.le_refl _,lr,(same l al (by omega)).symm⟩

theorem Shows.sample_ok (s : Shows X F a b t) : Hit X F a b t.sample := by
  induction s with
  | run ne safe same => exact .run (Nat.le_refl _) ne (Nat.le_refl _) safe same
  | fork _ L R _ il ir => exact .glue (Nat.le_of_lt L.lt) (Nat.le_of_lt R.lt) il ir

theorem Shows.edge_ok (s : Shows X F a b t) : Safe X t.edge ∧ tagVal X t.edge = F (b-1) := by
  induction s with
  | run ne safe same => exact ⟨safe, same _ (by omega) (by omega)⟩
  | fork _ _ _ _ _ ir => exact ir

theorem Shows.get_ok (s : Shows X F a b t) (ok : x.Ok X)
    (ax : a ≤ x.val X) (xb : x.val X < b) :
    Safe X (get x t) ∧ tagVal X (get x t) = F (x.val X) := by
  induction s with
  | run _ safe same => exact ⟨safe, same _ ax xb⟩
  | fork low _ _ _ il ir =>
    simp only [Rope.fork, get, Point.lt_iff ok low.ok]
    split
    · exact il ax (by omega)
    · exact ir (by omega) xb

theorem Shows.suffix_ok (s : Shows X F a b t) (ok : p.Ok X)
    (ap : a ≤ p.val X) (pb : p.val X < b) : Hit X F (p.val X) b (fromKey p t) := by
  induction s with
  | run _ safe same => exact .run ap pb (Nat.le_refl _) safe same
  | fork low _ R _ il ir =>
    simp only [Rope.fork, fromKey, Point.lt_iff ok low.ok]
    split
    next pm => exact .glue (Nat.le_of_lt pm) (Nat.le_of_lt R.lt) (il ap pm) R.sample_ok
    · exact ir (by omega) pb

theorem Shows.prefix_ok (s : Shows X F a b t) (ok : q.Ok X)
    (aq : a ≤ q.val X) (qb : q.val X < b) : Hit X F a (q.val X+1) (untilKey q t) := by
  induction s with
  | run _ safe same => exact .run (Nat.le_refl _) (by omega) qb safe same
  | fork low L _ _ il ir =>
    simp only [Rope.fork, untilKey, Point.lt_iff ok low.ok]
    split
    next qm => exact il aq qm
    · exact .glue (Nat.le_of_lt L.lt) (by omega) L.sample_ok (ir (by omega) qb)

theorem Shows.extract_ok (s : Shows X F a b t) (op : p.Ok X) (oq : q.Ok X)
    (ap : a ≤ p.val X) (pq : p.val X ≤ q.val X) (qb : q.val X < b) :
    Hit X F (p.val X) (q.val X+1) (extract p q t) := by
  induction s with
  | run _ safe same => exact .run ap (by omega) qb safe same
  | fork low L R _ il ir =>
    simp only [Rope.fork, extract, Point.lt_iff op low.ok, Point.lt_iff oq low.ok]
    split
    next qm => exact il ap qm
    split
    next pm =>
      exact .glue (Nat.le_of_lt pm) (by omega) (L.suffix_ok op ap pm)
        (R.prefix_ok oq (by omega) qb)
    · exact ir (by omega) qb

def output (F : Picture) (x : Nat) : Out := (F x).getD ⟨0,x⟩

structure Full (X : Times τ) (B : Nat) (f : Transition) (t : Rope τ) : Prop where
  rep : ∃ F, Shows X F 0 (B+1) t ∧ ∀ x, x ≤ B → output F x = f x

theorem Full.look {f : Transition} (s : Full X B f t) (ok : x.Ok X)
    (xb : x.val X ≤ B) : Represents X x (t.read x) (f (x.val X)) := by
  obtain ⟨F, page, same⟩ := s.rep
  obtain ⟨safe, val⟩ := page.get_ok ok (Nat.zero_le _) (by omega)
  rw [← same _ xb, output, ← val, read]
  cases h : get x t <;> rw [h, Safe] at safe
  case none => exact ⟨rfl, ok, fun _ => rfl, fun e => False.elim (Nat.lt_irrefl _ e)⟩
  case some v =>
    exact ⟨rfl, safe.2.low.ok, fun e => False.elim ((Nat.ne_of_gt safe.1) e), fun _ => safe.2⟩

end Interval.Direct.Rope
