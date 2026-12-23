module
public import Two.Frontier.ActiveChange

@[expose] public section
namespace Two
open Keys

/-- Endpoints of one change, before and after the operation. -/
structure Change (α : Type) where
  src : α
  dst : α

namespace Change
variable {α β γ : Type}
def same (x : α) : Change α := ⟨x,x⟩
def map (x : Change α) (f : α → β) : Change β := ⟨f x.src,f x.dst⟩
def zip (x : Change α) (y : Change β) (f : α → β → γ) : Change γ :=
  ⟨f x.src y.src,f x.dst y.dst⟩

def Grows (P : Int) (s : Change Keys) :=
  Inside P s.src ∧ Inside P s.dst ∧ ∀ x ∈ s.src, x ∈ s.dst

def inc (s : Change Keys) := s.dst.size - s.src.size

def flow (P : Int) (f : Change (Int → Int)) (s : Change Keys) :=
  s.zip f (fun t g => transmit P g t)

def bill (s : Change Keys) (n : Nat) := s.dst.size+n-s.src.size

variable {P : Int} {s t : Change Keys} {f g : Change (Int → Int)} {d : Keys}

theorem Grows.diff (u : s.Grows P) : (s.dst.diff s.src).size = s.inc := by
  have a : s.src.diff s.dst = empty := by ext; simp; exact u.2.2 _
  have h := card_split s.dst s.src
  rw [a] at h
  have e : empty.size = 0 := rfl
  unfold inc
  omega

theorem Grows.rise (u : s.Grows P) : s.src.size+s.inc = s.dst.size :=
  Nat.add_sub_of_le (card_mono u.2.2)

theorem Grows.union (u : s.Grows P) (v : t.Grows P) : (s.zip t Keys.union).Grows P :=
  ⟨u.1.union v.1,u.2.1.union v.2.1,fun _ h => (mem_union ..).mpr
    (((mem_union ..).mp h).imp (u.2.2 _) (v.2.2 _))⟩

theorem Grows.inc_union (u : s.Grows P) (v : t.Grows P) :
    (s.zip t Keys.union).inc ≤ s.inc + t.inc := by
  rw [←(u.union v).diff,←u.diff,←v.diff]
  exact Nat.le_trans (card_mono (by simp [zip]; grind)) (card_union ..)

theorem Grows.same {r : Keys} (v : Inside P r) : (Change.same r).Grows P :=
  ⟨v,v,fun _ => id⟩

structure Motion (P : Int) (f : Change (Int → Int)) (d : Keys) : Prop where
  start : Circle P f.src
  stop : Circle P f.dst
  safe : Inside P d
  shift : ShiftOn P d f.src f.dst

structure Partial (P : Int) (s : Change Keys) (f : Change (Int → Int)) (d : Keys) : Prop where
  up : s.Grows P
  start : Circle P f.src
  stop : Circle P f.dst
  safe : Inside P d
  edits : Alters P s.src d f.src f.dst

theorem Motion.onKeys (m : f.Motion P d) (u : s.Grows P) : s.Partial P f d :=
  ⟨u,m.start,m.stop,m.safe,m.shift.alters _⟩

theorem Partial.before (e : s.Partial P f d) :
    (Two.gain P s.src s.dst f.src f.dst).size + (f.flow P s).src.size ≤
      (f.flow P s).dst.size + d.size := by
  have := e.edits.loss e.up.1 e.up.2.2
  have := card_split (transmit P f.dst s.dst) (transmit P f.src s.src)
  simp only [gain,flow,zip]
  omega

def price (P : Int) (s : Change Keys) (f : Change (Int → Int)) (d : Keys) :=
  (f.flow P s).bill (5*d.size)

theorem Partial.price (hp : 0 < P) (e : s.Partial P f d) :
    visits P d s.dst f.src f.dst ≤ s.price P f d ∧
      s.price P f d + (transmit P f.src s.src).size =
        (transmit P f.dst s.dst).size + 5*d.size := by
  have := e.edits.visits hp e.up.1 e.up.2.1 e.safe e.start e.stop e.up.2.2
  simp only [Change.price,bill,flow,zip]
  omega

theorem Grows.add (u : s.Grows P) :
    Inside P (s.dst.diff s.src) := fun _ h => u.2.1 _ ((mem_diff ..).mp h).1

end Change
end Two
