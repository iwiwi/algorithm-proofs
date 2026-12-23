module

public import Two.Table

@[expose] public section

variable {δ : Nat}

namespace Two.Machine

open Cell

variable {I : Type} {D : Context I} {m : I → Nat} {l r p : I → Int}
  {s : I → Keys} {v : I → Int → Cell}

/-- A first-class persistent table with the indicated mathematical contents. -/
abbrev Stored (δ : Nat) (D : Context I) (s : I → Keys) (v : I → Int → Cell) :=
  Fast δ D (fun i => (s i).table (v i))

abbrev SetRead (δ : Nat) (D : Context I) (s : I → Keys) :=
  Stored δ D s (fun _ _ => .nil)

def Stored.pull (h : Stored δ D s v) {J : Type} (f : J → I) :
    Stored δ (D.pull f) (fun j => s (f j)) (fun j => v (f j)) := Work.pull h f

def Stored.atCtx (h : Stored δ D s v) {J : Type} {E : Context J} {f : J → I}
    (a : Access E D f) : Stored δ E (fun j => s (f j)) (fun j => v (f j)) :=
  Work.atCtx h a

def Stored.value (h : Stored δ D s v) (x : Word δ D l) (mem : ∀ i, l i ∈ s i) :
    Fast δ D (fun i => v i (l i)) := by
  have t := Fast.get (d:=fun i => (s i).entries (v i)) h x
  apply Work.left (b:=fun _ => .nil)
  exact t.eq fun i => by simp [Keys.entries,mem]

def Stored.member (h : Stored δ D s v) (x : Word δ D l) : Test δ D (fun i => l i ∈ s i) :=
  (Fast.isNil (Fast.get (d:=fun i => (s i).entries (v i)) h x)).neg.iff
    (fun _ => Keys.nonempty ..)

def findKey (s : Keys) (l r : Int) : Cell :=
  if s.next l r ≤ r then num (s.next l r) else .nil

theorem findKey_ok (s : Keys) (v : Int → Cell) (l r : Int) :
    Seek (s.entries v) false l r (findKey s l r) := by
  have h := Keys.next_spec s l r
  unfold findKey
  split
  next e =>
    have u := Keys.next_found e
    exact .inr ⟨_,rfl,u.2,e,(Keys.nonempty ..).mpr u.1,
      fun j a b f => h.le _ ((Keys.nonempty ..).mp f) a b⟩
  next e =>
    refine .inl ⟨rfl,?_⟩
    intro i a b
    have ne : i ∉ s := fun w => e (Int.le_trans (h.le _ w a b) b)
    simp [Keys.entries,ne]

def Stored.next (h : Stored δ D s v) (a : Word δ D l) (b : Word δ D r) :
    Word δ D (fun i => (s i).next (l i) (r i)) := by
  have t := Fast.seek (d:=fun i => (s i).entries (v i)) h a b false
    (fun _ => findKey_ok ..)
  have endp := b.add (Word.int _ 1)
  have hi := a.max endp
  have lo := a.min endp
  constructor
  · apply Fast.freeze t
    intro F k result
    have t := result.raiseTo δ (Nat.zero_le _)
    have endp := endp.atCtx k
    apply (Fast.isNil t).choose
    · intro J E f e hx
      refine (endp.read.atCtx e).eq ?_
      intro j
      have g := hx j
      have z := (Keys.next_spec (s (f j)) (l (f j)) (r (f j))).hit
      simp [findKey] at g
      congr 1
      simp only [id_eq]
      omega
    · intro J E f e hx
      refine (t.atCtx e).eq ?_
      intro j
      have g := hx j
      unfold findKey at g ⊢
      split at g
      next t => simp [t]
      · contradiction
  · apply lo.small.inside hi.small <;> intro i <;>
      have := (Keys.next_spec (s i) (l i) (r i)).hit <;> omega

def Stored.ceil (h : Stored δ D s v) (wp : Word δ D p) (wl : Word δ D l) :
    Word δ D (fun i => (s i).ceil (p i) (l i)) := by
  apply wl.bind (Nat.le_refl _)
  intro wl
  have e := Access.plus D (fun i => num (l i))
  have wp := wp.atCtx e
  have h := Stored.atCtx h e
  have x := wl.mod wp
  have z := Word.int (δ:=δ) (D.plus (fun i => num (l i))) 1
  have a := h.next x (wp.sub z)
  have b := h.next (Word.int _ 0) (x.sub z)
  have y := wl.sub x
  apply a.bind (Nat.le_refl _)
  intro u
  exact (u.lt (wp.plus _)).word ((y.plus _).add u) (((y.add wp).add b).plus _)

def Stored.add (h : Stored δ D s v) (a : Word δ D l) (val : Fast δ D (fun i => v i (l i))) :
    Stored δ D (fun i => (s i).add (l i)) v := by
  have k := Fast.set (d:=fun i => (s i).entries (v i)) h a (val.both (Fast.nil _))
  refine k.eq ?_
  intro i
  unfold Keys.table
  congr 1
  funext z
  by_cases e : z = l i
  · subst z; simp [put,Keys.entries]
  · simp [put,Keys.entries,e]

def Stored.empty (D : Context I) (v : I → Int → Cell) :
    Stored δ D (fun _ => Keys.empty) v :=
  (Fast.empty D).eq (fun _ => (Keys.empty_table _).symm)

theorem put_read {s t : Keys} {v w : Int → Cell} {x : Int}
    (e : ∀ z, z ≠ x → s.entries v z = t.entries w z) :
    dict (put (s.entries v) x (t.entries w x)) = t.table w := by
  unfold Keys.table
  congr 1
  funext z
  by_cases b : z = x
  · subst z; simp [put]
  · simp [put,e z b,b]

end Two.Machine
