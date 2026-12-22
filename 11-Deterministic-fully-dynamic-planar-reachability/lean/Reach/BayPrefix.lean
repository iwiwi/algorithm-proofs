module
public import Reach.BayGapRun

@[expose] public section

/-! The prefix routine handles a rank beyond the list by returning the total parity. -/
namespace Reach.Bay
open Flux Tape Alg
variable {E F : Type} {p : Ends Nat E} {d : Ends F E} {r : Dart E → Dart E}
  {a : Signal Nat} {k : Signal E} {u : E → Nat} {j : Dart E → Nat}
  {L : List E} {W : List F} {i : F → F} {x y z : Dart E} {w : List (Dart E)}
  {t : F} {b : Bool} {n m g : Nat}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I}
  {S : I → Sheet} {D : I → Lookup} {P : I → Pair} {t : I → Row}
  {A B : I → Wave.Arcs} {v w : I → List Nat} {n m x y : I → Nat}

open Words
def addBit (s : Stream) (x : Bool) : Stream := (s.1 ^^ x, (s.1 ^^ x)::s.2)
def line (v : List Bool) : Stream := (parity v id,Feed.sweep false v)
def cache (v : List Bool) := ((line v).1, vector (line v).2)

theorem prefix_fold (v : List Bool) (b : Bool) (a : List Bool) :
    v.foldl addBit (b,b::a) = (b ^^ parity v id,(Feed.sweep b v).reverse ++ a) := by
  induction v generalizing a b with
  | nil => simp [parity,Feed.sweep]
  | cons x v ih =>
    rw [List.foldl_cons,addBit,ih]
    simp [parity,Feed.sweep]

variable {v : I → List Bool} {z : I → Bool} {W : I → Stream}

theorem make_line (q : Quick Γ v) :
    Makes Γ (fun i => line (v i)) (fun i => (v i).length) := by
  have f := flag Γ false
  have w := q.foldCopy (F:=addBit) (f.pair (f.cons (empty _)))
    (fun _ l _ _ _ _ => stream_ok l _) (fun _ _ _ h r =>
      let d := Sweeps.xor_fast h.first r
      d.pair (d.cons h.second))
  apply w.join
  intro J Δ π p s
  have m : Soft Δ (fun j => ((v (π j)).foldl addBit (false,[false])).2.length)
      (fun j => (v (π j)).length) := Soft.point (by intro j; simp [prefix_fold,Feed.sweep_len])
  exact ((s.first.cost _).pair (s.second.reverse.slow m)).congr (by
    intro j; simp [prefix_fold,line])

theorem make_cache (q : Quick Γ v) (l : bounded Γ.size (fun i => (v i).length)) :
    Makes Γ (fun i => cache (v i)) (fun i => (v i).length) := by
  apply (make_line q).join
  intro J Δ π p s
  have m : Soft Δ (fun j => (line (v (π j))).2.length)
      (fun j => (v (π j)).length) := Soft.point (by intro j; simp [line,Feed.sweep_len])
  exact (s.first.cost _).pair ((s.second.vector (m.bound (p.small l))).slow m)

theorem fast_prefix (q : Quick Γ (fun i => cache (v i))) (r : Quick Γ n) :
    Quick Γ (fun i => accum (v i) (n i)) := by
  apply ((read_vector (L:=fun i => Feed.sweep false (v i)) q.second r).getD q.first).congr
  intro i
  have h := Feed.sweep_eq false (v i) (n i)
  simpa [cache,line,List.getD_eq_getElem?_getD] using h

end Reach.Bay
