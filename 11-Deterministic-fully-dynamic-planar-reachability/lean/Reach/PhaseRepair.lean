module
public import Reach.LiveAnswer

@[expose] public section

/-! During the phase a current component can reuse a bank left
by the previous step. Heights and edit counts can use arbitrary
constants. No compatibility between current and snapshot drawings
is used for the tree width. -/
namespace Reach.Patch
open Flux Tape Thirds Cost
variable {V E F Y J B : Type} {p : Ends V E} {q : Ends Y J}
    {i : Y → V} {j : J → E} {s : State F E} {n : Nat}

theorem Piece.current_width (z : Piece p s q i j) (m : Managed p (1+4*radius n) s)
    (fresh : s.additions ≤ radius n) : Width q (localTree s j) (arena n) := by
  have cap : max 3 (2*(1+4*radius n)+s.additions) ≤ arena n := by
    have := radius_pos n; unfold arena; omega
  exact fun a f => (z.width m a f).sub cap (fun _ k => k)

variable [DecidableEq Y] [DecidableEq J] [DecidableEq B]
    {d : Ends B J} {r : Dart J → Dart J} {U : List Y} {L : List J} {D : List B}
    {S : PredV E} {initial : Live E} {next : Live E → Operation E → Live E}
    {inv : Live E → Prop} {state : Live E}
    {u : Point Y J → Nat} {dirty : PredV Nat} {bank : Cache}
    {dir : Signal (Dart J)} {lam beta e k space : Nat}

theorem Phase.repair (run : Phase p S (1+4*radius n) initial next inv)
    (member : inv state) (few : state.additions ≤ radius n)
    (z : Piece p state q i j) (map : Sphere q d L U D) (o : Orders q d r)
    (ne : simpleEnds q) (all : ∀ e, e ∈ L) (sub : Cubic q L) (size : U.length ≤ n)
    (tree : VertexTree Y) (hierarchy : tree.valid q (localTree state j))
    (top : tree.set = ones) (height : tree.height+1 ≤ lam*scale n 1)
    (inj : Inject u) (limit : ∀ x, u x < space)
    (ok : Consistent bank) (mark : Budget dirty k)
    (access : FitsBank tree q d r L u space n dir bank dirty)
    (ed : edits bank (tree.expand q u) + k ≤ beta*scale n e) :
    Done tree q d r U L u space n dir bank lam beta e :=
  apply_repair tree hierarchy top map o ne all sub (z.spans (run.valid _ member))
    inj limit (z.current_width (run.valid _ member) few) size height ok mark access ed

end Reach.Patch
