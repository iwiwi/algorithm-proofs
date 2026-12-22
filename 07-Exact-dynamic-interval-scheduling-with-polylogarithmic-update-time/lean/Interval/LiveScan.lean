module

public import Interval.LiveInventory

@[expose] public section

namespace Interval.Live
open Direct
open Direct.Rope
variable {τ : Domain}

namespace Eval

/- Tail loops run in the registers of the bounded case that
invoked them. A visit precedes every descent. -/
abbrev Visits {α : Type} (r : Proc α) (x : α) (n : Nat) := Exact r x n 0

def output {α : Type} (x : α) : Proc α := ⟨x,.visit⟩
def descend {α : Type} (r : Proc α) : Proc α := ⟨r.value,.visit ⋄ r.code⟩

theorem output_ok {α : Type} (x : α) : Visits (output x) x 1 :=
  ⟨rfl,rfl,Nat.le_refl _⟩

theorem Exact.down {α : Type} {r : Proc α} {x : α} {n : Nat} (p : Exact r x n 0) :
    Visits (descend r) x (1+n) :=
  ⟨p.eq,by rw [← p.ticks]; rfl,by simpa [descend,Trace.high] using! p.space⟩

def point (x : Point τ) : Rope τ → Proc (Tag τ)
  | .run v => output v
  | .node _ _ _ k l r =>
    if x.lt k then descend (point x l) else descend (point x r)

theorem point_ok (x : Point τ) (t : Rope τ) :
    Visits (point x t) (Rope.get x t) (Tick.get x t) := by
  induction t with
  | run => exact output_ok _
  | node _ _ _ _ _ _ il ir =>
    rw [point,Rope.get,Tick.get]
    split
    · exact il.down
    · exact ir.down

def inverse (k : Nat) (z : Point τ) : Rope τ → Point τ → Proc (Point τ)
  | .run none,a => output (if k = 0 ∧ a.lt z then z else a)
  | .run (some _),a => output a
  | .node _ _ _ y l r,a =>
    if past k z (l.edge.getD ⟨0,y.prev⟩) then descend (inverse k z l a)
    else descend (inverse k z r y)

theorem inverse_ok (k : Nat) (z : Point τ) (t : Rope τ) (a : Point τ) :
    Visits (inverse k z t a) (Rope.seek k z t a) (Tick.seek k z t) := by
  induction t generalizing a with
  | run v => cases v <;> exact output_ok _
  | node _ _ _ y _ _ il ir =>
    rw [inverse,Rope.seek,Tick.seek]
    split
    · exact (il a).down
    · exact (ir y).down

theorem pick_assoc (x y z : Tag τ) : pick (pick x y) z = pick x (pick y z) := by
  cases x <;> rfl

def suffix (x : Point τ) : Rope τ → Tag τ → Proc (Tag τ)
  | .run v,acc => output (pick v acc)
  | .node _ _ _ k l r,acc =>
    if x.lt k then descend (suffix x l (pick r.sample acc))
    else descend (suffix x r acc)

def prefixPart (x : Point τ) : Rope τ → Tag τ → Proc (Tag τ)
  | .run v,acc => output (pick acc v)
  | .node _ _ _ k l r,acc =>
    if x.lt k then descend (prefixPart x l acc)
    else descend (prefixPart x r (pick acc l.sample))

theorem suffix_ok (x : Point τ) (t : Rope τ) (acc : Tag τ) :
    Visits (suffix x t acc) (pick (Rope.fromKey x t) acc) (Tick.fromKey x t) := by
  induction t generalizing acc with
  | run => exact output_ok _
  | node _ _ _ k l r il ir =>
    rw [suffix,Rope.fromKey,Tick.fromKey]
    split
    · rw [pick_assoc]; exact (il _).down
    · exact (ir _).down

theorem prefixPart_ok (x : Point τ) (t : Rope τ) (acc : Tag τ) :
    Visits (prefixPart x t acc) (pick acc (Rope.untilKey x t)) (Tick.untilKey x t) := by
  induction t generalizing acc with
  | run => exact output_ok _
  | node _ _ _ k l r il ir =>
    rw [prefixPart,Rope.untilKey,Tick.untilKey]
    split
    · exact (il _).down
    · rw [← pick_assoc]; exact (ir _).down

def span (x y : Point τ) : Rope τ → Proc (Tag τ)
  | .run v => output v
  | .node _ _ _ k l r =>
    if y.lt k then descend (span x y l)
    else if x.lt k then
      let a := suffix x l none
      let b := prefixPart y r none
      ⟨pick a.value b.value,.visit ⋄ a.code ⋄ b.code⟩
    else descend (span x y r)

theorem span_ok (x y : Point τ) (t : Rope τ) :
    Visits (span x y t) (Rope.extract x y t) (Tick.extract x y t) := by
  induction t with
  | run => exact output_ok _
  | node _ _ _ k l r il ir =>
    rw [span,Rope.extract,Tick.extract]
    split
    · exact il.down
    split
    · obtain ⟨a,b,c⟩ := suffix_ok x l none
      obtain ⟨d,e,f⟩ := prefixPart_ok y r none
      refine ⟨?_,by simp only [Trace.time,b,e],by simp only [Trace.high]; omega⟩
      simp only [a,d]
      cases Rope.fromKey x l <;> rfl
    · exact ir.down

end Eval
end Interval.Live
