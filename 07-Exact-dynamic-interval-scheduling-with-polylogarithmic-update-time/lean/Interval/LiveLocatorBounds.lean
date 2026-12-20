module

public import Interval.LivePointBounds

@[expose] public section

namespace Interval.Live
open Direct
open OrderedKeys (Tree Token Slots finish LegalStream)
variable {τ : Domain}

namespace Width

inductive Directory : Locator τ → Prop where
  | blank : Directory .blank
  | job {p y} : Side p → Center y → Directory (.job p y)
  | node {p k l r} : Side p → Side k → Directory l → Directory r →
      Directory (.node p k l r)

variable {x y z : Point τ} {d i j : Nat} {s l r : Locator τ}

theorem Directory.left (ok : Directory s) : Directory s.left := by
  cases ok with
  | node _ _ a _ => exact a
  | _ => exact .blank

theorem Directory.right (ok : Directory s) : Directory s.right := by
  cases ok with
  | node _ _ _ b => exact b
  | _ => exact .blank

theorem Directory.limit (ok : Directory s) : Side s.limit := by
  cases ok with
  | blank => trivial
  | job h _ | node h _ _ _ => exact h

theorem Directory.fork (a : Directory l) (b : Directory r) (k : Side x) :
    Directory (Locator.fork x l r) := .node (a.limit.later b.limit) k a b

theorem Directory.one (b : Bool) (v : Job τ.T) : Directory (Locator.one b v) :=
  .job (show 2 ≤ 2 by decide) rfl

theorem Directory.find (a : Directory s) (x : Point τ) :
    ∀ k, (s.find x).1 = some k → Center k := by
  induction a with
  | blank => simp [Locator.find]
  | job _ h =>
    intro k e
    simp only [Locator.find] at e
    split at e
    · rw [← Option.some.inj e]; exact h
    · contradiction
  | node _ _ _ _ il ir =>
    simp only [Locator.find]
    split <;> assumption

theorem Directory.lookup (a : Directory s) (x : Point τ) (pos : 0 < d) :
    Response d x (s.lookup x) := by
  unfold Locator.lookup
  cases e : (s.find x).1 with
  | none => exact ⟨Nat.zero_le _,fun _ => rfl,fun h => (Nat.lt_irrefl _ h).elim⟩
  | some v => exact ⟨pos,fun h => (Nat.noConfusion h),fun _ => a.find x v e⟩

theorem Directory.before (a : Directory s) (x : Point τ) : Side (s.before x).1 := by
  induction a with
  | blank => trivial
  | job h _ => simp only [Locator.before]; split <;> first | assumption | trivial
  | node _ _ left _ il ir =>
    rw [Locator.before]
    split
    · exact left.limit.later ir
    · exact il

structure Data (d : Nat) (t : Table τ) : Prop where
  mask : Page d t.mask
  full : Page d t.full

structure View (d : Nat) (u : Face τ) : Prop where
  pos : 0 < d
  table : Data d u.table
  starts : Directory u.starts
  ends : Directory u.ends

variable {u v : Face τ} {t : Table τ}

theorem Data.mono (p : Data i t) (le : i ≤ j) :
    Data j t := ⟨p.mask.mono le,p.full.mono le⟩

theorem Data.blank (d : Nat) (τ : Domain) : Data d (Live.blank τ) :=
  ⟨.run True.intro,.run True.intro⟩

theorem View.read (p : View d u) (x : Point τ) :
    Response d x (u.read x) := by
  have h := p.table.full.get x
  simp only [Face.read,Live.get]
  cases e : Rope.get x u.table.full with
  | none => exact p.starts.lookup _ p.pos
  | some v => rw [e] at h; exact Stored.reply h x

theorem View.seek (p : View d u) (k : Nat) (a : Side z) :
    Side (u.seek k z) := by
  unfold Face.seek Live.search Locator.tailSearch
  split
  · exact p.table.full.search _ a
  apply Side.later (p.table.full.search (z:=.bot) 1 True.intro)
  split
  · exact p.starts.limit.later a
  · exact p.starts.before _

theorem View.ask (p : View d u) (x y : Point τ) (a b : Value τ)
    (hit : u.ask x y a b = some z) : Center z := by
  unfold Face.ask at hit
  split at hit
  · contradiction
  split at hit
  · unfold Face.oneProbe at hit
    cases e : (u.ends.find a.last).1 with
    | none => rw [e] at hit; contradiction
    | some k =>
      rw [e] at hit
      have eq : k = z := (Option.filter_eq_some_iff.mp hit).1 |> Option.some.inj
      rw [← eq]; exact p.ends.find _ _ e
  · obtain ⟨q,h,rfl⟩ := Option.map_eq_some_iff.mp hit
    have m := p.table.mask.extract x y
    rw [h] at m
    exact Stored.last m

theorem View.probe (p : View i u) (q : View j v) (x y : Point τ)
    (hit : Live.probe u v x y = some z) : Center z := by
  simp only [Live.probe] at hit
  split at hit
  next k e =>
    rw [← Option.some.inj hit]
    exact (q.read k).center (p.ask _ _ _ _ e)
  · exact q.ask _ _ _ _ hit

end Width
end Interval.Live
