module
public import Reach.DirectRAM

@[expose] public section

/-! Copy the initial array backwards past the fixed register window. Only the three free command words are used as scratch registers. -/
namespace Reach.Word
open Model
variable {w s t u i j k n : Nat} {M N Q : Mem} {p : Code}
variable {f g : Block} {a b c : Nat} {op : BOp}
variable {lo a b c e i j p q r x0 y0 z0 : Nat} {x y z : Data} {d h : Term}
variable {D : Nat} {L R : List (Nat × Nat)}

def reverseWord (D : Nat) : Block :=
  .lit 2 1 ;; .calc .minus 0 0 2 ;; .lit 2 (D-5) ;; .calc .plus 2 0 2 ;;
    .load 1 0 ;; .save 2 1 ;; .lit 1 5

def reverseLoop (D : Nat) := Block.loop 0 1 (reverseWord D)

def shift (D : Nat) : Block :=
  (.lit 0 2 ;; .calc .times 0 4 0 ;; .lit 1 5 ;; .calc .plus 0 0 1) ;;
    .cond 0 1 .skip (reverseLoop D)

theorem reverse_one (d : 5 ≤ D) (t : M 0 = 5+i+1) (r : D+i < s) (m : s ≤ 2^w) :
    ∃ N, Exec w s (reverseWord D) M 7 N ∧ N 0 = 5+i ∧ N 1 = 5 ∧
      N (D+i) = M (5+i) ∧ (∀ j, 3 ≤ j → j ≠ D+i → N j = M j) := by
  have a := word_lit (s:=s) w M 2 1 (by omega) (by omega)
  let U := put M 2 1
  have b := op_at (s:=s) w U .minus 0 0 2 (5+i) (by omega) (by omega) (by omega)
    (by simp [U,put,t]) (by simp [U,binary,put,t]) (by omega)
  let V := put U 0 (5+i)
  have c := word_lit (s:=s) w V 2 (D-5) (by omega) (by omega)
  let W := put V 2 (D-5)
  have e := op_at (s:=s) w W .plus 2 0 2 (D+i) (by omega) (by omega) (by omega)
    (by simp) (by simp [W,V,put,binary]; omega) (by omega)
  let Y := put W 2 (D+i)
  have f := load_at (s:=s) w Y 1 0 (5+i) (M (5+i)) (by omega) (by omega) (by omega)
    (by simp [Y,W,V,put]) (by simp [Y,W,V,U,put,show 5+i ≠ 2 by omega])
  let Z := put Y 1 (M (5+i))
  have g := save_at (s:=s) w Z 2 1 (D+i) (M (5+i)) (by omega) (by omega) r
    (by simp [Z,Y,put]) (by simp [Z,put])
  have h := word_lit (s:=s) w (put Z (D+i) (M (5+i))) 1 5 (by omega) (by omega)
  refine ⟨_,.seq a (.seq b (.seq c (.seq e (.seq f (.seq g h))))),?_,?_,?_,?_⟩
  · simp [Z,Y,W,V,put]; omega
  · exact put_eq ..
  · rw [put_ne (by omega : 1 ≠ D+i),put_eq]
  intro j u v
  simp [Z,Y,W,V,U,put,v,show j ≠ 0 by omega,show j ≠ 1 by omega,show j ≠ 2 by omega]

end Reach.Word
