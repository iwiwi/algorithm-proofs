module

public import Interval.LiveScan

@[expose] public section

namespace Interval.Live
open Direct
open Direct.Rope
variable {τ : Domain}

namespace Eval

theorem point_chain {x y z : Point τ} (a : x.lt y) (b : y.lt z) : x.lt z := by
  cases x <;> cases y <;> cases z <;> simp [Point.lt] at *
  rcases a with l | ⟨e,i⟩ <;> rcases b with r | ⟨f,j⟩
  · exact .inl (τ.chain l r)
  · exact .inl (f ▸ l)
  · exact .inl (e ▸ r)
  · exact .inr ⟨e.trans f,by omega⟩

theorem point_total {x y : Point τ} (a : ¬x.lt y = true) (b : ¬y.lt x = true) : x = y := by
  cases x <;> cases y <;> simp [Point.lt] at *
  have e := τ.antisymm a.1 b.1
  exact ⟨e,by have := a.2 e; have := b.2 e.symm; omega⟩

theorem point_rev {x y z : Point τ} (a : ¬x.lt y = true) (b : ¬y.lt z = true) :
    ¬x.lt z = true := by
  intro c
  by_cases p : y.lt x = true
  · exact b (point_chain p c)
  · exact b ((point_total a p) ▸ c)

theorem later_assoc (x y z : Point τ) : later (later x y) z = later x (later y z) := by
  unfold later
  by_cases a : x.lt y = true <;> by_cases b : y.lt z = true <;> simp [a,b]
  · simp [point_chain a b]
  · exact fun h => False.elim (point_rev a b h)

def locate (x : Point τ) : Locator τ → Proc (Option (Point τ))
  | .blank => output none
  | .job y t => output (if x.lt y then some t else none)
  | .node _ _ l r =>
    if x.lt l.limit then descend (locate x l) else descend (locate x r)

theorem locate_ok (x : Point τ) (s : Locator τ) :
    Visits (locate x s) (s.find x).1 (s.find x).2 := by
  induction s with
  | blank | job => exact output_ok _
  | node _ _ _ _ il ir =>
    rw [locate,Locator.find]
    split
    · dsimp only; rw [Nat.add_comm]; exact il.down
    · dsimp only; rw [Nat.add_comm]; exact ir.down

def earlier (y : Point τ) : Locator τ → Point τ → Proc (Point τ)
  | .blank,acc => output (later acc .bot)
  | .job x t,acc => output (later acc (if t.lt y then x else .bot))
  | .node _ k l r,acc =>
    if k.lt y then descend (earlier y r (later acc l.limit))
    else descend (earlier y l acc)

theorem earlier_ok (y : Point τ) (s : Locator τ) (acc : Point τ) :
    Visits (earlier y s acc) (later acc (s.before y).1) (s.before y).2 := by
  induction s generalizing acc with
  | blank | job => exact output_ok _
  | node _ _ _ _ il ir =>
    rw [earlier,Locator.before]
    split
    · dsimp only; rw [← later_assoc,Nat.add_comm]; exact (ir _).down
    · dsimp only; rw [Nat.add_comm]; exact (il _).down

def high (s : Locator τ) : Proc Bool :=
  let a := locate .bot s
  match a.value with
  | none => ⟨false,a.code⟩
  | some r =>
    let b := locate r s
    ⟨b.value.isSome,a.code ⋄ b.code⟩

theorem high_ok (s : Locator τ) : Visits (high s) s.tall s.tallCost := by
  obtain ⟨a,b,c⟩ := locate_ok .bot s
  simp only [high,a,Locator.tall,Locator.tallCost]
  cases (s.find .bot).1 with
  | none => exact ⟨rfl,by simpa using! b,c⟩
  | some r =>
    obtain ⟨d,e,f⟩ := locate_ok r s
    exact ⟨by simp [d],by simp only [Trace.time,b,e],by simp only [Trace.high]; omega⟩

end Eval
end Interval.Live
