module

public import Interval.LiveKeys

@[expose] public section

namespace Interval.Live
open Direct
open Direct.Rope
variable {τ : Domain}


/-- Nearest separator to the chosen end. -/
def border (right : Bool) : Rope τ → Option (Point τ) × Nat
  | .run _ => (none,1)
  | .node _ _ _ k l r =>
    let s := if right then border right r else border right l
    (some (s.1.getD k),s.2+1)

def front : Rope τ → Tag τ × Nat
  | .run v => (v,1)
  | .node _ _ _ _ l _ =>
    let z := front l
    (z.1,z.2+1)

def sameTag : Tag τ → Tag τ → Bool
  | none,none => true
  | some u,some v => decide (u.count = v.count ∧ u.last = v.last)
  | _,_ => false

variable {X : Times τ} {F G : Picture} {a b c : Nat}
  {l r t : Rope τ} {k : Point τ} {u v : Tag τ}

theorem sameTag_ok (hu : Safe X u) (hv : Safe X v) :
    sameTag u v = true ↔ tagVal X u = tagVal X v := by
  cases u <;> cases v <;> simp [sameTag,tagVal,Value.val]
  simp [Point.eq_iff hu.2.low.ok hv.2.low.ok]

theorem front_ok (s : Shows X F a b t) :
    Safe X (front t).1 ∧ tagVal X (front t).1 = F a ∧ (front t).2 ≤ t.height+1 := by
  induction s with
  | run ne safe same => exact ⟨safe,same _ (Nat.le_refl _) ne,Nat.le_refl _⟩
  | fork _ _ _ _ il _ =>
    refine ⟨il.1,il.2.1,?_⟩
    simp only [fork,front,height_node]; omega

theorem border_time (s : Shows X F a b t) (right : Bool) :
    (border right t).2 ≤ t.height+1 := by
  induction s with
  | run => exact Nat.le_refl _
  | fork _ _ _ _ il ir =>
    simp only [fork,border,height_node]; split <;> omega

def EndRun (X : Times τ) (F : Picture) (a b : Nat) (t : Rope τ) (right : Bool) :
    Option (Point τ) → Prop
  | none => ∀ x, a ≤ x → x < b → F x = F (if right then b-1 else a)
  | some k => k.Low X ∧ a < k.val X ∧ k.val X < b ∧ k.val X ∈ keys X t ∧
      ∀ x, (if right then k.val X else a) ≤ x →
        x < (if right then b else k.val X) → F x = F (if right then b-1 else a)

theorem front_run (s : Shows X F a b t) :
    EndRun X F a b t false (border false t).1 := by
  induction s with
  | run ab _ same =>
    intro x ax xb
    exact (same _ ax xb).symm.trans (same _ (Nat.le_refl _) ab)
  | @fork a b k l r low L R bal il ir =>
    have := L.lt
    have := R.lt
    simp only [border,fork,Bool.false_eq_true,if_false,EndRun,keys,List.mem_append,List.mem_cons]
    cases h : (border false l).1 <;> rw [h,EndRun] at il
    · exact ⟨low,L.lt,R.lt,.inr (.inl rfl),il⟩
    · obtain ⟨ok,ay,yk,m,body⟩ := il
      exact ⟨ok,ay,Nat.lt_trans yk R.lt,.inl m,body⟩

theorem back_run (s : Shows X F a b t) :
    EndRun X F a b t true (border true t).1 := by
  induction s with
  | run ab _ same =>
    intro x ax xb
    simp only [if_true]
    exact (same _ ax xb).symm.trans (same _ (by omega) (by omega))
  | @fork a b k l r low L R bal il ir =>
    simp only [border,fork,if_true,EndRun,keys,List.mem_append,List.mem_cons]
    cases h : (border true r).1 <;> rw [h,EndRun] at ir
    · exact ⟨low,L.lt,R.lt,.inr (.inl rfl),ir⟩
    · obtain ⟨ok,ky,yb,m,body⟩ := ir
      exact ⟨ok,Nat.lt_trans L.lt ky,yb,.inr (.inr m),body⟩

theorem stretch (s : Shows X F a b t) (le : b ≤ c)
    (const : ∀ x, b ≤ x → x < c → F x = F (b-1)) :
    Shows X F a c t := by
  induction s with
  | @run a b _ ab safe same =>
    refine .run (by omega) safe (fun x ax xc => ?_)
    by_cases h : x < b
    · exact same x ax h
    · exact (same _ (by omega) (by omega)).trans (const x (by omega) xc).symm
  | fork key L _ bal _ ir => exact .fork key L (ir le const) bal

theorem Page.stretch (s : Page X F a b t) (le : b ≤ c)
    (const : ∀ x, b ≤ x → x < c → F x = F (b-1)) :
    Page X F a c t := ⟨Live.stretch s.valid le const,s.tight⟩

end Interval.Live
