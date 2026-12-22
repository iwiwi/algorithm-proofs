module
public import Planar.SArray

@[expose] public section

namespace Planar.SCPU
open Cell

universe u
variable {I : Type u} {A : I → Type}

structure Cursor (L : (i : I) → List (A i)) where
  i : I
  xs : List (A i)
  sub : xs <:+ L i

structure Item (L : (i : I) → List (A i)) where
  i : I
  x : A i
  xs : List (A i)
  sub : x::xs <:+ L i

variable {L : (i : I) → List (A i)}

theorem Item.mem (a : Item L) : a.x ∈ L a.i := a.sub.subset List.mem_cons_self
theorem Item.tail (a : Item L) : a.xs <:+ L a.i := by
  obtain ⟨j,t⟩ := a.sub
  exact ⟨j++[a.x],by rw [List.append_assoc];exact t⟩

namespace Cursor

def initial (L : (i : I) → List (A i)) (i : I) : Cursor L := ⟨i,L i,⟨[],rfl⟩⟩
def live (a : Cursor L) := !a.xs.isEmpty
abbrev Live (L : (i : I) → List (A i)) := {a : Cursor L // live a = true}
def step : Live L → Item L
  | ⟨⟨_,[],_⟩,q⟩ => False.elim (Bool.noConfusion q)
  | ⟨⟨i,x::xs,s⟩,_⟩ => ⟨i,x,xs,s⟩

def next (j : Live L) : Cursor L :=
  let a := step j
  ⟨a.i,a.xs,a.tail⟩

def ctx (G : Ctx I) (L : (i : I) → List (A i)) (code : ∀ i, A i → Cell) :=
  (G.use (@Cursor.i I A L)).extend (fun a => seq (code a.i) a.xs)

theorem progress (G : Ctx I) (code : ∀ i, A i → Cell) :
    (ctx G L code).Test live := by
  apply Ctx.Test.same (ctx G L code).here.right.empty.neg
  rintro ⟨i,xs,h⟩
  cases xs <;> rfl

abbrev moving (G : Ctx I) (L : (i : I) → List (A i)) (code : ∀ i, A i → Cell) :=
  (ctx G L code).on (fun a => live a = true)

theorem move (G : Ctx I) (code : ∀ i, A i → Cell) :
    (moving G L code).Fast (fun j => (ctx G L code).env (next j)) := by
  let H := moving G L code
  refine (H.here.left.pair H.here.right.right).same ?_
  rintro ⟨⟨i,xs,s⟩,t⟩
  cases xs with
  | nil => cases t
  | cons => rfl

theorem same (G : Ctx I) (code : ∀ i, A i → Cell) (a : Live L) :
    (ctx G L code).size (next a) = (ctx G L code).size a := by
  obtain ⟨⟨i,xs,s⟩,t⟩ := a
  cases xs with
  | nil => cases t
  | cons => rfl

end Cursor

namespace Ctx
variable {G : Ctx I} {code : ∀ i, A i → Cell}

def atItem (G : Ctx I) (L : (i : I) → List (A i)) (code : ∀ i, A i → Cell) :=
  (G.use (@Item.i I A L)).extend (fun a => code a.i a.x)

def withTail (G : Ctx I) (L : (i : I) → List (A i)) (code : ∀ i, A i → Cell)
    (val : ∀ i, List (A i) → Cell) :=
  (G.atItem L code).extend (fun a => val a.i a.xs)

theorem item_access (G : Ctx I) (L : (i : I) → List (A i)) (code : ∀ i, A i → Cell) :
    Access G (G.atItem L code) Item.i := extend_access ..

theorem item_code (G : Ctx I) (L : (i : I) → List (A i)) (code : ∀ i, A i → Cell) :
    (G.atItem L code).Fast (fun j => code j.i j.x) := localVal ..

theorem tail_access (G : Ctx I) (L : (i : I) → List (A i)) (code : ∀ i, A i → Cell)
    (val : ∀ i, List (A i) → Cell) :
    Access (G.atItem L code) (G.withTail L code val) id :=
  ⟨fun _ => rfl,prior ..⟩

theorem tail_code (G : Ctx I) (L : (i : I) → List (A i)) (code : ∀ i, A i → Cell)
    (val : ∀ i, List (A i) → Cell) :
    (G.withTail L code val).Fast (fun j => val j.i j.xs) := localVal ..

end Ctx

namespace Cursor
variable (G : Ctx I) (code : ∀ i, A i → Cell) (v : ∀ i, List (A i) → Cell)

def lifted (a : Cursor L) := v a.i a.xs

def returning (G : Ctx I) (L : (i : I) → List (A i)) (code : ∀ i, A i → Cell)
    (v : ∀ i, List (A i) → Cell) :=
  (moving G L code).extend (fun a => lifted v (next a))

theorem stack :
    Ctx.Access (G.withTail L code v) (returning G L code v) step := by
  let H := returning G L code v
  constructor
  · rintro ⟨⟨i,xs,z⟩,t⟩
    cases xs with
    | nil => cases t
    | cons => rfl
  · apply Ctx.Fast.same ((H.here.left.left.pair H.here.left.right.left).pair H.here.right)
    rintro ⟨⟨i,xs,z⟩,t⟩
    cases xs with
    | nil => cases t
    | cons => rfl

def spend (bill : Item L → Nat) (a : Cursor L) :=
  if e : live a = true then bill (step ⟨a,e⟩) else 0

theorem descent {G : Ctx I} {code : ∀ i, A i → Cell}
    (empty : G.Fast (fun i => v i [])) {bill : Item L → Nat}
    {effort : ∀ i, List (A i) → Nat}
    (cons : (G.withTail L code v).Paid (fun j => v j.i (j.x::j.xs)) bill)
    (positive : ∀ i, 1 ≤ effort i [])
    (drop : ∀ j : Item L, bill j+1+effort j.i j.xs ≤ effort j.i (j.x::j.xs)) :
    (ctx G L code).Paid (lifted v) (fun j => effort j.i j.xs) := by
  apply Ctx.unroll (s:=spend bill) (progress G code) next ((move G code).paid _) _ _
    (same G code)
  · rintro ⟨⟨i,xs,h⟩,a⟩
    cases xs with
    | nil => cases a
    | cons x xs => exact drop ⟨i,x,xs,h⟩
  · rintro ⟨i,xs,h⟩ z
    cases xs with
    | nil => exact positive i
    | cons => cases z
  · let H := (ctx G L code).on (fun j => live j = false)
    have u : Ctx.Access G H (fun j => j.val.i) := ⟨fun _ => rfl,H.here.left⟩
    apply Ctx.Fast.paid
    apply Ctx.Fast.same (empty.pull u)
    rintro ⟨⟨i,xs,h⟩,a⟩
    cases xs with
    | nil => rfl
    | cons => cases a
  · have h := cons.pull (stack G code v)
    apply Ctx.Paid.same (h.le ?_) ?_
    · intro j; simp only [spend,dite_eq_left j.property];exact Nat.le_refl _
    · rintro ⟨⟨i,xs,e⟩,a⟩
      cases xs with
      | nil => cases a
      | cons => rfl

end Cursor

namespace Ctx
variable {G : Ctx I} {code : ∀ i, A i → Cell}

theorem fold (xs : G.Fast (fun i => seq (code i) (L i)))
    (v : ∀ i, List (A i) → Cell) (empty : G.Fast (fun i => v i []))
    {bill : Item L → Nat} {effort : ∀ i, List (A i) → Nat}
    (cons : (G.withTail L code v).Paid (fun j => v j.i (j.x::j.xs)) bill)
    (positive : ∀ i, 1 ≤ effort i [])
    (drop : ∀ j : Item L, bill j+1+effort j.i j.xs ≤ effort j.i (j.x::j.xs)) :
    G.Paid (fun i => v i (L i)) (fun i => effort i (L i)) :=
  (Cursor.descent v empty cons positive drop).pull
    (r:=Cursor.initial L) ⟨fun _ => rfl,xs.add⟩

end Ctx


namespace Ctx
open Planar.Credit
variable {G : Ctx I} {code : ∀ i, A i → Cell}

theorem foldSum (xs : G.Fast (fun i => seq (code i) (L i)))
    (v : ∀ i, List (A i) → Cell) (empty : G.Fast (fun i => v i []))
    (s : ∀ i, A i → Nat)
    (cons : (G.withTail L code v).Paid (fun j => v j.i (j.x::j.xs)) (fun j => s j.i j.x)) :
    G.Paid (fun i => v i (L i)) (fun i => (L i).length + total (s i) (L i)) := by
  have q := fold (effort:=fun i l => l.length+total (s i) l+1) xs v empty cons
    (fun _ => Nat.le_refl _) (by intro j; simp only [List.length_cons,total]; omega)
  exact q.weaken ⟨0,by simp [scale]⟩

theorem foldLinear (xs : G.Fast (fun i => seq (code i) (L i)))
    (v : ∀ i, List (A i) → Cell) (empty : G.Fast (fun i => v i []))
    (cons : (G.withTail L code v).Fast (fun j => v j.i (j.x::j.xs))) :
    G.Paid (fun i => v i (L i)) (fun i => (L i).length) := by
  have q := fold (effort:=fun _ l => l.length+1) (bill:=fun _ => 0) xs v empty cons
    (fun _ => Nat.le_refl _) (by intro j; simp only [List.length_cons]; omega)
  exact q.weaken ⟨0,by simp [scale]⟩

theorem mapAll (xs : G.Fast (fun i => seq (code i) (L i)))
    (v : ∀ i, A i → Cell) (s : ∀ i, A i → Nat)
    (entry : (G.atItem L code).Paid (fun j => v j.i j.x) (fun j => s j.i j.x)) :
    G.Paid (fun i => seq (v i) (L i)) (fun i => (L i).length+total (s i) (L i)) := by
  let f := fun i => seq (v i)
  apply foldSum xs f G.null s
  exact (entry.pull (tail_access G L code f)).pair ((tail_code G L code f).paid _)

theorem mapLinear (xs : G.Fast (fun i => seq (code i) (L i)))
    (v : ∀ i, A i → Cell) (entry : (G.atItem L code).Fast (fun j => v j.i j.x)) :
    G.Paid (fun i => seq (v i) (L i)) (fun i => (L i).length) := by
  let f := fun i => seq (v i)
  apply foldLinear xs f G.null
  exact (entry.pull (tail_access G L code f)).pair (tail_code G L code f)

theorem keepList (xs : G.Fast (fun i => seq (code i) (L i)))
    (p : ∀ i, A i → Bool) (filter : (G.atItem L code).Test (fun j => p j.i j.x)) :
    G.Paid (fun i => seq (code i) ((L i).filter (p i))) (fun i => (L i).length) := by
  let f := fun i (l : List (A i)) => seq (code i) (l.filter (p i))
  apply foldLinear xs f G.null
  let p₁ := G.tail_access L code f
  let q := G.tail_code L code f
  apply Fast.same (cond (filter.pull p₁) (((G.item_code L code).pull p₁).pair q) q)
  intro j
  simp [f,List.filter_cons];split <;> rfl

theorem length (xs : G.Fast (fun i => seq (code i) (L i))) (h : G.Count (fun i => (L i).length)) :
    G.Paid (fun i => nat (L i).length) (fun i => (L i).length) := by
  let f := fun i (l : List (A i)) => nat l.length
  apply foldLinear xs f (Idx.const _ 0).1
  let H := G.withTail L code f
  have lim : H.Count (fun j => j.xs.length) :=
    (Count.use h (Item.i (L:=L))).mono (fun j => j.tail.length_le)
  have a : H.Idx (fun j => j.xs.length) := ⟨tail_code ..,lim⟩
  exact (a.add (Idx.const _ 1)).1

end Ctx

end Planar.SCPU
