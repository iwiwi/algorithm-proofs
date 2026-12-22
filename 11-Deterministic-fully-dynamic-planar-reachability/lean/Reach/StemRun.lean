module
public import Reach.StemTiming

@[expose] public section

/-! Construction and lookup costs for the interval index. -/
namespace Reach.DF
open Alg Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {V X Y : Type} {E L R : Wave.Arcs} {c k i j x y z p u v w : Nat}
variable {A B : I → State} {Z : I → Call} {U : I → Nat} {G : I → Wave.Arcs}
  {W : I → List Nat} {D : I → Tree LR.Key}

variable {F : I → Tree Entry}

theorem entry_length (A : State) (E : Wave.Arcs) : (entries A E).length ≤ E.length := by
  rw [entries,List.length_map]; exact List.length_filter_le ..

theorem make_entries (t : Quick Γ A) (e : Quick Γ G) :
    Makes Γ (fun i => entries (A i) (G i)) (fun i => (G i).length) :=
  e.chooseMap (p:=fun i => isBranch (A i)) (m:=fun i => entry (A i))
    (fun _ _ _ p _ u => readBranch (p.get t) u)
    (fun _ _ _ p _ u => u.second.pair (readArm (p.get t) u))

theorem make_stems (t : Quick Γ A) (e : Quick Γ G) :
    Makes Γ (fun i => stems (A i) (G i)) (fun i => (G i).length) := by
  apply (make_entries t e).join
  intro J Δ π p u
  exact (Range.build overIndex false (h:=Prod.fst) (fun q => q.first) u).relax
    (fun _ => entry_length ..)

theorem quick_stem (t : Quick Γ A) (d : Quick Γ F) (p : Quick Γ Z) :
    Quick Γ (fun i => findStem (A i) (F i) (Z i)) :=
  ((Range.fast_seek overIndex false (h:=Prod.fst) (fun q => q.first) d
    (readLeaf t p)).getD ((constant _ 0).pair (readArm t p))).first

variable {j k : I → Nat} {d : I → Bool}

theorem quick_slot (t : Quick Γ B) (x : Quick Γ j) (y : Quick Γ k) :
    Quick Γ (fun i => slot (B i) (j i) (k i)) :=
  (x.mul t.second.succ.succ).add y

theorem quick_first (t : Quick Γ B) (x : Quick Γ j) :
    Quick Γ (fun i => first (B i) (j i)) :=
  quick_slot t (readPre t x) t.second.succ

theorem quick_last (t : Quick Γ B) (x : Quick Γ j) :
    Quick Γ (fun i => last (B i) (j i)) :=
  quick_slot t (readPost t x) (constant _ 0)

theorem quick_insert (t : Quick Γ B) (s : Quick Γ d) (x : Quick Γ j) (y : Quick Γ k) :
    Quick Γ (fun i => insert (B i) (d i) (j i) (k i)) :=
  quick_slot t (s.ifTrue (readPre t x) (readPost t x)) (t.second.sub (readPre t y))

theorem quick_clock {T : I → Tree Bool} (a : Quick Γ A) (b : Quick Γ B)
    (t : Quick Γ T) (f : Quick Γ F) (x : Quick Γ j) (y : Quick Γ k) :
    Quick Γ (fun i => clockRank (A i) (B i) (T i) (F i) (j i) (k i)) := by
  have w := quick_insert b (Hub.fast_sign t ((constant _ 0).code (y.code x)))
    (read_real (quick_stem a f (y.pair x))) (read_ghost y x)
  exact (((readPre a x).lt (readPre a y)).ifTrue
    (((readPar a y).eqNat x).ifTrue (quick_first b (read_real y)) w)
    (((readPar a x).eqNat y).ifTrue (quick_last b (read_real x))
      (quick_first b (read_ghost x y)))).congr (by intro i; simp [clockRank])

end Reach.DF
