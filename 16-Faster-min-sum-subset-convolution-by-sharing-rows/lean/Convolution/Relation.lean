module

public import Convolution.Trie

@[expose] public section
set_option autoImplicit false

/-! Representation of mathematical objects by finite machine values.
A table is represented by its lookup behavior at all represented keys. -/

namespace MSSC

-- The compiler uses the same program constructors for every represented type.
@[nospecialize] class Model (A : Type) where
  fits : A → Datum → Prop

export Model (fits)
variable {A B : Type} [Model A] [Model B]

inductive Linked {T : Type} [Model T] : List T → List Datum → Prop
  | nil : Linked [] []
  | cons {x : T} {d : Datum} {xs : List T} {ds : List Datum} :
      fits x d → Linked xs ds → Linked (x::xs) (d::ds)

instance : Model Nat := ⟨fun x d => d = .num x⟩
instance : Model Int := ⟨fun x d => d = .signed x⟩
instance : Model Bool := ⟨fun x d => d = .flag x⟩
instance : Model (A × B) := ⟨fun p d => ∃ u v, d = .pair u v ∧ fits p.1 u ∧ fits p.2 v⟩
instance : Model (List A) := ⟨fun xs d => ∃ l, d = .store l ∧ Linked xs l⟩
instance : Model (A → B) := ⟨fun f d => ∀ x z, fits x z → fits (f x) (d.lookup z)⟩

theorem fits_nat {x : Nat} {d : Datum} : fits x d ↔ d = .num x := Iff.rfl
theorem fits_int {x : Int} {d : Datum} : fits x d ↔ d = .signed x := Iff.rfl
theorem fits_bool {x : Bool} {d : Datum} : fits x d ↔ d = .flag x := Iff.rfl
theorem fits_pair {x : A} {y : B} {d u v : Datum}
    (hx : fits x u) (hy : fits y v) (he : d = .pair u v := by rfl) :
    fits (x,y) d := ⟨u,v,he,hx,hy⟩
theorem fits_cons {x : A} {u v : Datum} {xs : List A} (hx : fits x u) (hl : fits xs v) :
    fits (x::xs) (.cons u v) := by
  obtain ⟨l,rfl,h⟩ := hl
  exact ⟨u::l,rfl,.cons hx h⟩

theorem fits_nil : fits ([] : List A) .nil := ⟨[],rfl,.nil⟩

namespace Linked

variable {xs ys : List A} {l r : List Datum}

theorem length (h : Linked xs l) : xs.length = l.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem cost {f : A → Nat} {g : Datum → Nat}
    (h : Linked xs l) (e : ∀ x z, fits x z → f x = g z) :
    mass xs f = mass l g := by
  induction h with
  | nil => rfl
  | cons hx _ ih => simp [mass] at ih ⊢; rw [e _ _ hx,ih]

theorem append (h : Linked xs l) (g : Linked ys r) : Linked (xs++ys) (l++r) := by
  induction h with
  | nil => exact g
  | cons hx _ ih => exact .cons hx ih

theorem zip {ys : List B} (h : Linked xs l) (g : Linked ys r) :
    Linked (xs.zip ys) (l.zipWith Datum.pair r) := by
  induction h generalizing ys r with
  | nil => exact .nil
  | cons hx _ ih =>
    cases g with
    | nil => exact .nil
    | cons hy g => exact .cons (fits_pair hx hy) (ih g)

theorem flatten {ls : List (List A)} (h : Linked ls l) :
    Linked ls.flatten (l.flatMap Datum.items) := by
  induction h with
  | nil => exact .nil
  | cons hx _ ih =>
    obtain ⟨u,rfl,h⟩ := hx
    rw [List.flatten_cons,List.flatMap_cons,Datum.get_items]
    exact h.append ih

theorem map_nat (l : List Nat) : Linked l (l.map Datum.num) := by
  induction l with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (fits_nat.mpr rfl) ih

theorem map_int (l : List Int) : Linked l (l.map Datum.signed) := by
  induction l with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (fits_int.mpr rfl) ih

end Linked

theorem ints_exact {l : List Int} {w : Datum} (h : fits l w) :
    w = .store (l.map Datum.signed) := by
  obtain ⟨u,rfl,h⟩ := h
  apply congrArg Datum.store
  induction h with
  | nil => rfl
  | cons hx _ ih => rw [fits_int.mp hx,ih,List.map_cons]

end MSSC
