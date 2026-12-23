module

public import Two.Wire

@[expose] public section

variable {δ : Nat}

namespace Two.Machine

open Cell

variable {I J α : Type} {D : Context I} {E : Context J} {e : J → I}
  {m : I → Nat}

def Stream.foldRight (γ : Nat) {xs : I → List α} {rep : I → α → Cell}
    (u : Stream δ D m xs rep) (acc : I → List α → Cell)
    (start : Work δ D m (fun i => acc i [])) (bill : I → α → Nat)
    (cost : Budget D m (fun i => charge (xs i) (bill i)))
    (step : ∀ {J : Type} {E : Context J} {e : J → I}, Access E D e →
      ∀ {ls rs : J → List α} {x : J → α}, (∀ j, xs (e j) = ls j ++ x j::rs j) →
        Fast γ E (fun j => rep (e j) (x j)) →
        Fast γ E (fun j => acc (e j) (rs j)) →
        Work δ E (fun j => bill (e j) (x j)) (fun j => acc (e j) (x j::rs j))) :
    Work δ D m (fun i => acc i (xs i)) := by
  let ys := fun i => (xs i).reverse
  let rev := fun i (l : List α) => acc i l.reverse
  have k : Work δ D m (fun i => rev i (ys i)) := by
    refine u.reverse.read.fold (acc:=rev) start bill ?_ (by simpa [charge] using cost)
    have ctx := Access.item D ys rep rev
    have eq (j : Item ys) : xs j.i = j.r.reverse ++ j.x::j.l.reverse := by
      have y := congrArg List.reverse j.eq
      simpa [ys] using y
    have q := step ctx (ls:=fun j => j.r.reverse) (x:=Item.x)
      (rs:=fun j => j.l.reverse) eq (foldEnv.item ..) (foldEnv.value ..)
    exact q.eq (by intro j; simp [rev])
  simpa [ys,rev] using k

end Two.Machine
