module

public import Two.Ends

@[expose] public section

namespace Two

open Keys Machine Cell

theorem Keys.card_add (s : Keys) (x : Int) : (s.add x).size ≤ s.size+1 :=
  card_cover (l:=x::s.list) (by simp)

theorem Keys.card_diff (s t : Keys) : (s.diff t).size ≤ s.size :=
  card_mono (fun _ m => ((mem_diff ..).mp m).1)

theorem Keys.card_keep (s : Keys) (p : Int → Bool) : (s.keep p).size ≤ s.size :=
  card_mono (fun _ m => ((mem_keep ..).mp m).1)

theorem Keys.card_change {s t d : Keys}
    (h : ∀ z ∈ s, z ∉ d → z ∈ t) : s.size ≤ t.size + d.size := by
  apply Nat.le_trans _ (card_union t d)
  apply card_mono
  intro z m
  by_cases e : z ∈ d
  · exact (mem_union ..).mpr (.inr e)
  · exact (mem_union ..).mpr (.inl (h _ m e))

structure Edit where
  key : Int
  add : Bool
  val : Nat

def Edit.bytes (e : Edit) := pair (num e.key) (pair (bit e.add) (num e.val))

def Edit.Within (P : Int) (e : Edit) :=
  0 < e.key ∧ e.key < P*P ∧ (e.val : Int) < e.key/P

def Edit.Fresh (e : Edit) (t : Tape) := e.add = true → e.key ∉ t.dom

namespace Tape

def erase (t : Tape) (x : Int) := t.restrict (t.dom.diff (one x))

def change (t : Tape) (e : Edit) :=
  if e.add then make (t.dom.add e.key) (fun x => if x = e.key then e.val else t.start x)
  else t.erase e.key

def Minor (t u : Tape) :=
  ∀ x ∈ t.dom, x ∈ u.dom ∧ t.start x = u.start x

variable {P x y : Int} {e : Edit} {t u v : Tape}

theorem Minor.refl (t : Tape) : Minor t t := fun _ m => ⟨m,rfl⟩

theorem Minor.trans (a : Minor t u) (b : Minor u v) : Minor t v :=
  fun x m => ⟨(b x (a x m).1).1, (a x m).2.trans (b x (a x m).1).2⟩

theorem Minor.size (a : Minor t u) : t.size ≤ u.size :=
  card_mono (fun _ m => (a _ m).1)

theorem Minor.within (a : Minor t u) (h : Within P u) : Within P t := by
  intro x m
  rw [(a x m).2]
  exact h _ (a x m).1

theorem Minor.eq (a : Minor t u) (b : Minor u t) : t = u := by
  apply ext (Keys.ext (fun x => ⟨fun m => (a _ m).1,fun m => (b _ m).1⟩))
  exact fun _ m => (a _ m).2

theorem same (a : ∀ x, x ∈ t.dom ↔ x ∈ u.dom) (b : ∀ x ∈ t.dom, t.start x = u.start x) :
    t = u := ext (Keys.ext a) b

@[simp] theorem mem_erase (t : Tape) (x y : Int) :
    x ∈ (t.erase y).dom ↔ x ∈ t.dom ∧ x ≠ y := by simp [erase]

theorem start_erase (t : Tape) (x y : Int) (m : x ∈ (t.erase y).dom) :
    (t.erase y).start x = t.start x := restrict_start _ m

theorem erase_minor (t : Tape) (x : Int) : Minor (t.erase x) t :=
  fun _ m => ⟨((mem_erase ..).mp m).1,start_erase _ _ _ m⟩

theorem erase_off (a : x ∉ t.dom) : t.erase x = t :=
  (t.erase_minor x).eq (fun y m => by
    have e : y ∈ (t.erase x).dom := (mem_erase ..).mpr ⟨m,fun z => a (z ▸ m)⟩
    exact ⟨e,(start_erase _ _ _ e).symm⟩)

theorem Within.erase (h : Within P t) (x : Int) : Within P (t.erase x) :=
  (t.erase_minor x).within h

theorem change_dom (t : Tape) (e : Edit) :
    (t.change e).dom = if e.add then t.dom.add e.key else t.dom.diff (one e.key) := by
  unfold change; split <;> rfl

theorem change_key (t : Tape) (e : Edit) :
    (e.key ∈ (t.change e).dom ↔ e.add = true) ∧
      (t.change e).start e.key = if e.add then e.val else 0 := by
  cases h : e.add <;> simp [change,h,erase,restrict,make]

theorem change_off (t : Tape) (e : Edit) (u : x ≠ e.key) :
    (x ∈ (t.change e).dom ↔ x ∈ t.dom) ∧ (t.change e).start x = t.start x := by
  have a : (if x ∈ t.dom then t.start x else 0) = t.start x := by
    split
    · rfl
    next k => exact (t.vacant x k).symm
  cases h : e.add <;> simp [change,h,erase,restrict,make,u,a]

theorem Within.change (h : Within P t) (v : e.Within P) : Within P (t.change e) := by
  intro z m
  by_cases d : z = e.key
  · subst z
    rw [(change_key ..).2,ite_eq_left ((change_key ..).1.mp m)]
    exact v
  · rw [(change_off t e d).2]
    exact h _ ((change_off t e d).1.mp m)

theorem change_size (t : Tape) (e : Edit) : (t.change e).size ≤ t.size+1 :=
  card_change (d:=one e.key) (fun _ m d =>
    (change_off t e (by simpa using d)).1.mp m)

theorem erase_edits (t : Tape) (x : Int) : t.Edits (t.erase x) (one x) := by
  intro z m
  have ne : z ≠ x := by simpa using m
  have k := t.change_off ⟨x,false,0⟩ ne
  exact ⟨k.1.symm,k.2.symm⟩

theorem change_edits (t : Tape) (e : Edit) : t.Edits (t.change e) (one e.key) := by
  intro z m
  have k := t.change_off e (by simpa using m : z ≠ e.key)
  exact ⟨k.1.symm,k.2.symm⟩

end Tape
end Two
