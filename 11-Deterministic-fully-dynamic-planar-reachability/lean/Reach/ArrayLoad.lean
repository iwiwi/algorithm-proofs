module
public import Reach.PairCons

@[expose] public section

/-! Load the array in its original order. An empty array bypasses the repeat loop. -/
namespace Reach.Word
open Model
variable {w s t u i j k n : Nat} {M N Q : Mem} {p : Code}
variable {f g : Block} {a b c : Nat} {op : BOp}
variable {lo a b c e i j p q r x0 y0 z0 : Nat} {x y z : Data} {d h : Term}
variable {D : Nat} {L R : List (Nat × Nat)}

def arrayLoop := Block.loop 8 4 loadItem
def arrayLoad := Block.cond 8 4 .skip arrayLoop

theorem backInd {X : Type} {motive : List X → Prop} (L : List X)
    (nil : motive []) (append_singleton : ∀ L z, motive L → motive (L++[z])) : motive L := by
  rw [←List.reverse_reverse L]
  generalize L.reverse = r
  induction r with
  | nil => exact nil
  | cons z r ih => rw [List.reverse_cons]; exact append_singleton _ z ih

theorem array_loop (g : Good w s lo M) (d : 12 ≤ D) (b : D+2*L.length ≤ lo)
    (e : M 4 = D) (p : M 8 = D+2*L.length) (q : Flat M D (flatten L))
    (h : M ptr + 6*L.length < s) (l : Stored lo M (M 9) (Alg.put R)) (k : L ≠ []) :
    ∃ N, Act w s lo 8 arrayLoop M N (23*L.length) ∧ N ptr = M ptr + 6*L.length ∧
      Stored lo N (N 9) (Alg.put (L++R)) := by
  induction L using backInd generalizing M R with
  | nil => contradiction
  | append_singleton L z ih =>
    rw [List.length_append,List.length_singleton] at b p h ⊢
    rw [flatten_append] at q
    obtain ⟨q₀,q₁⟩ := q.cut
    rw [flat_len] at q₁
    have z₁ : Flat M (D+2*L.length) [z.1,z.2] := q₁
    obtain ⟨U,A,t,x,y,r⟩ := load_item (i:=D+2*L.length) g (by omega) (by omega)
      (by omega) (by omega) (by omega) z₁ l
    have v : U 4 = D := (A.low g (by omega) (by decide : 4 < 8) (by decide)).trans e
    have w := g.slot (by omega : 8 < lo)
    have u := g.slot (by omega : 4 < lo)
    rw [List.append_assoc,List.singleton_append]
    by_cases l₀ : L = []
    · subst L
      have h₀ : U 8 ≤ U 4 := by rw [x,v]; simp
      exact ⟨U,⟨A.ok,A.frame,(Spent.ofAct A).stop w u h₀⟩,t,r⟩
    have n : 0 < L.length := List.length_pos_iff.mpr l₀
    obtain ⟨N,B,q₂,z₂⟩ := ih A.ok (by omega) v x
      (y.flat d (by rw [flat_len]; omega) q₀) (by omega) r l₀
    exact ⟨N,⟨B.ok,A.frame.seq B.frame,
      ((Spent.ofAct A).again w u (by omega) (Spent.ofAct B)).bump (by omega)⟩,by omega,z₂⟩

theorem array_load (g : Good w s lo M) (d : 12 ≤ D) (b : D+2*L.length ≤ lo)
    (e : M 4 = D) (p : M 8 = D+2*L.length) (q : Flat M D (flatten L))
    (h : M ptr + 6*L.length < s) (l : Stored lo M (M 9) (Alg.put ([] : List (Nat × Nat)))) :
    ∃ N, Act w s lo 8 arrayLoad M N (23*L.length+2) ∧ N ptr = M ptr + 6*L.length ∧
      Stored lo N (N 9) (Alg.put L) := by
  have v := g.slot (by omega : 8 < lo)
  have z := g.slot (by omega : 4 < lo)
  by_cases n : L = []
  · subst L
    exact ⟨M,⟨g,.refl ..,(Exec.skip (M:=M) (w:=w) (s:=s)).spent.yes v z
      (by rw [p,e]; simp) _⟩,rfl,l⟩
  obtain ⟨N,A,t,r⟩ := array_loop g d b e p q h l n
  have nn := List.length_pos_iff.mpr n
  rw [List.append_nil] at r
  exact ⟨N,⟨A.ok,A.frame,((Spent.ofAct A).no v z (by omega) .skip).bump (by omega)⟩,t,r⟩

end Reach.Word
