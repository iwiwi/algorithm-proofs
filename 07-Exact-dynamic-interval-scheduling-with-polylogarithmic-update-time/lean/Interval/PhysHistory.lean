module

public import Interval.PhysWords

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Width
open OrderedKeys (Token Tree Slots finish)
variable {τ : Domain}

namespace Phys

open OrderedKeys (LegalStream)

def AllWords (w : Params) (q : State τ) : List (Edit τ.T) → Prop
  | [] => Words w.n q
  | e::es => Words w.n q ∧ AllWords w (edit w q e).state es

theorem fields_continue {w : Params} {q : State τ} {u : Store τ} {xs : Pool τ.T}
    {es : List (Edit τ.T)} {a : Nat}
    (i : Invariant (effective w) u xs es a)
    (rep : Matches w.n q u) (shape : Shape (effective w).w u.core.slots)
    (f : HostFields w.n u.core) (legal : LegalStream w.n xs es) :
    AllWords w q es := by
  induction es generalizing xs a q u with
  | nil => exact words_ok (w:=effective w) i (effective_ok w).1 rep shape f
  | cons e es ih =>
    obtain ⟨ok,next⟩ := legal
    have small := (effective_ok w).1
    obtain ⟨_,_,_,_,inv,_⟩ := advance_ok small i ok
    have step := edit_ok i rep shape ok
    exact ⟨words_ok (w:=effective w) i small rep shape f,ih inv step.rep (shape_edit shape e)
      (HostFields.advance (w:=effective w) f i small ok) next⟩

theorem all_words (w : Params) (xs : Pool τ.T) (es : List (Edit τ.T))
    (valid : Valid w.n xs) (legal : LegalStream w.n xs es) :
    AllWords w (start w xs).state es := by
  obtain ⟨_,_,_,_,i,_⟩ := openStore_ok (effective_ok w).1 valid es
  exact fields_continue i (start_ok w xs valid).rep (shape_init ..)
    (HostFields.first (w:=effective w) valid.2.2) legal

/-- Fold of the actual resource readings. All counters in this
observer are specification variables, including the prefix total. -/
structure Usage where
  work : Nat
  peak : Nat
  disposal : Nat

def usage (w : Params) (r : Result (State τ)) : List (Edit τ.T) → Usage
  | [] => ⟨r.work,r.peak,outstanding r.state⟩
  | e::es =>
    let a := usage w (edit w r.state e) es
    ⟨r.work+a.work,max r.peak a.peak,a.disposal⟩

theorem aggregate {w : Params} {r : Result (State τ)} {xs : Pool τ.T}
    {es : List (Edit τ.T)} {budget : Nat} (h : Verified w xs r budget es) :
    let u := usage w r es
    u.work+u.disposal ≤ budget ∧ u.peak ≤ K*w.n := by
  induction es generalizing r xs budget with
  | nil =>
    change Current w xs r budget [] at h
    exact ⟨h.pay,h.peak⟩
  | cons e es ih =>
    obtain ⟨now,next⟩ := h
    have := now.peak
    have := now.pay
    obtain ⟨a,b⟩ := ih next
    simp only [usage]
    omega

/-- All inputs are on the public problem interface. No world or rank
compression, allocator invariant, charge or future knowledge is an input
to either machine operation. -/
theorem deterministic (n : Nat) (pos : 0 < n) (xs : Pool τ.T) (es : List (Edit τ.T))
    (valid : Valid n xs) (legal : LegalStream n xs es) :
    let w := byCapacity n pos
    let r := start w xs
    let budget := K*(n.log2+2)*(xs.length+1) + K*(n.log2+2)^3*es.length
    let u := usage w r es
    Verified w xs r budget es ∧ AllWords w r.state es ∧
      u.work+u.disposal ≤ budget ∧ u.peak ≤ K*n ∧
      Width.span n < 2^(80+4*(n.log2+1)) := by
  have h := by_capacity n pos xs es valid legal
  exact ⟨h,all_words (byCapacity n pos) xs es valid legal,(aggregate h).1,
    (aggregate h).2,binary n⟩

end Phys
end Interval.Live
