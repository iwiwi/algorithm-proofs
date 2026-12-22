module
public import Reach.PivotBreadth

@[expose] public section

/-! Correctness of the complete finite same-contour compressor. -/
namespace Reach.Sweeps
open Alg Contours Signs Gap Same Prune Publish Brush
variable {n i j k p x y z a b d : Nat} {A B : Wave.Arcs} {H : Rel Nat}
  {pos : Nat → Nat} {l : List Arc} {v w : List Nat} {c : Frame Nat} {T : PredV Nat}
  {E : Net Nat} {s t : Sheet Nat} {u : Bool}
variable {L M : List Task} {t r : Task} {U : List Bundle}

theorem paper_table (h : Family (Real H pos n)) (a : Correct n H pos t)
    (d : Same.depth t.2.length < k) :
    ∃ w, Represents n H pos t.2 w ∧ ∀ x y, reads n (paper n pos t k) x y ↔ covers n w x y := by
  induction k generalizing t with
  | zero => omega
  | succ k ih =>
    by_cases small : t.2.length < 4
    · have j := Brush.tiny a.2 a.1 small
      refine ⟨_,j,fun x y => ?_⟩
      rw [reads_step,process,ite_eq_left small]
      simpa only [List.not_mem_nil,false_and,exists_false,or_false] using
        (reads_blocks (x:=x) (y:=y) j.good)
    have big := Nat.le_of_not_gt small
    let o := prepare t.1 pos n t.2
    have r : Ready n H pos t.2 t.1 o := ready h a.2 a.1 big
    have p := Same.decrease big r.tight
    have q := Same.decrease big r.short
    obtain ⟨l,u,f⟩ := ih (t:=(o.left,o.r)) ⟨r.earlier,r.left⟩ (Nat.lt_of_lt_of_le p (by omega))
    obtain ⟨m,z,g⟩ := ih (t:=(o.right,o.s)) ⟨r.later,r.right⟩ (Nat.lt_of_lt_of_le q (by omega))
    have j := r.attach _ _ u z
    have b : ∀ b ∈ [o.c,o.d], Quality n t.2 b :=
      fun _ e => j.good _ (List.mem_append_left _ (List.mem_append_left _ e))
    have e : process n pos t = expand t.2 o := ite_eq_right small
    refine ⟨_,j,fun x y => ?_⟩
    rw [reads_step,e,covers_append,covers_append,←reads_blocks b,←f,←g]
    simp only [expand,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,
      or_and_right,exists_or,exists_eq_left,or_assoc]

theorem enough (n : Nat) : Same.depth n < Bracket.depth n := by
  have j : n.log2 < (digits n).length + 1 := by
    by_cases a : n = 0
    · simp [a]
    apply Nat.lt_of_not_ge
    intro e
    have := (Nat.le_log2 a).mp e
    have := Bracket.digits_cover n
    omega
  have := Same.higher_mantissa n
  unfold Same.depth Bracket.depth
  omega

def diagonal (n : Nat) (pos : Nat → Nat) (l : List Arc) :=
  paper n pos (l,List.range n) (Bracket.depth n)

theorem origin (l pos n) : Correct n (present l) pos (l,List.range n) :=
  ⟨⟨fun _ => List.mem_range.mp, List.pairwise_lt_range⟩,fun _ _ _ _ => Iff.rfl⟩

theorem diagonal_ok (h : Family (Real (present l) pos n)) (x y : Nat) :
    reads n (diagonal n pos l) x y ↔ x < n ∧ y < n ∧ Path (present l) (pos x) (pos y) := by
  obtain ⟨w,u,e⟩ := paper_table h (origin ..) (k:=Bracket.depth n) (by
    simp only [List.length_range]; exact enough _)
  rw [diagonal,e,u.pairs]
  simp only [List.mem_range]

theorem diagonal_cost (h : Family (Real (present l) pos n)) :
    tally need (diagonal n pos l) ≤ Bracket.depth n * (6*n) := by
  simpa only [diagonal,rowsAt,List.length_range] using paper_bound h (origin ..) (Bracket.depth n)

end Reach.Sweeps
