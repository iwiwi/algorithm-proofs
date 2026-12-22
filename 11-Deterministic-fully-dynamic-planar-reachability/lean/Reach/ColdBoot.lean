module
public import Reach.ArrayLoad

@[expose] public section

/-! The heap starts beyond a size-dependent buffer. Its start address is recomputed directly from register 3 on every reset. -/
namespace Reach.Word
open Model
variable {w s t u i j k n : Nat} {M N Q : Mem} {p : Code}
variable {f g : Block} {a b c : Nat} {op : BOp}
variable {lo a b c e i j p q r x0 y0 z0 : Nat} {x y z : Data} {d h : Term}
variable {D : Nat} {L R : List (Nat × Nat)}

def floorAt (D n : Nat) := D+16*(n+2)

def coldHead (D : Nat) : Block :=
  .lit zero 0 ;; .lit one 1 ;; .lit ptr 16 ;; .calc .times ptr ptr 3 ;;
  .lit 8 (D+32) ;; .calc .plus ptr ptr 8 ;; .lit 8 2 ;;
  .calc .times 8 8 4 ;; .lit 4 D ;; .calc .plus 8 8 4

theorem cold_head (d : 12 ≤ D) (h : floorAt D n < s) (t : s ≤ 2^w)
    (k : M 3 = n) (e : M 4 = i) (b : D+2*i ≤ floorAt D n) :
    ∃ N, Exec w s (coldHead D) M 10 N ∧ Good w s (floorAt D n) N ∧
      N ptr = floorAt D n ∧ N 3 = n ∧ N 4 = D ∧ N 8 = D+2*i ∧
      ∀ j, 12 ≤ j → N j = M j := by
  unfold floorAt at h b ⊢
  have a := word_lit (s:=s) w M 5 0 (by omega) (by omega)
  let A := put M 5 0
  have f := word_lit (s:=s) w A 6 1 (by omega) (by omega)
  let B := put A 6 1
  have v := word_lit (s:=s) w B 7 16 (by omega) (by omega)
  let C := put B 7 16
  have c := op_at (s:=s) w C .times 7 7 3 (16*n) (by omega) (by omega) (by omega)
    (by simp) (by simp [C,B,A,put,binary,k]) (by omega)
  let H := put C 7 (16*n)
  have g := word_lit (s:=s) w H 8 (D+32) (by omega) (by omega)
  let F := put H 8 (D+32)
  have y := op_at (s:=s) w F .plus 7 7 8 (D+16*(n+2)) (by omega) (by omega) (by omega)
    (by simp) (by simp [F,H,put,binary]; omega) (by omega)
  let U := put F 7 (D+16*(n+2))
  have r := word_lit (s:=s) w U 8 2 (by omega) (by omega)
  let V := put U 8 2
  have o := op_at (s:=s) w V .times 8 8 4 (2*i) (by omega) (by omega) (by omega)
    (by simp) (by simp [V,U,F,H,C,B,A,put,binary,e]) (by omega)
  let W := put V 8 (2*i)
  have q := word_lit (s:=s) w W 4 D (by omega) (by omega)
  let R := put W 4 D
  have m := op_at (s:=s) w R .plus 8 8 4 (D+2*i) (by omega) (by omega) (by omega)
    (by simp) (by simp [R,W,put,binary,Nat.add_comm]) (by omega)
  let N := put R 8 (D+2*i)
  have p : N ptr = D+16*(n+2) := by simp [N,R,W,V,U,put,ptr]
  refine ⟨N,.seq a (.seq f (.seq v (.seq c (.seq g (.seq y (.seq r (.seq o (.seq q m)))))))),
    ⟨?_,?_,by unfold first; omega,Nat.le_of_eq p.symm,p.symm ▸ h,t⟩,p,?_,?_,put_eq ..,?_⟩
  · simp [N,R,W,V,U,F,H,C,B,A,put,zero]
  · simp [N,R,W,V,U,F,H,C,B,put,one]
  · simp [N,R,W,V,U,F,H,C,B,A,put,k]
  · simp [N,R,put]
  intro j u
  simp [N,R,W,V,U,F,H,C,B,A,put,show j ≠ 4 by omega,show j ≠ 5 by omega,
    show j ≠ 6 by omega,show j ≠ 7 by omega,show j ≠ 8 by omega]

end Reach.Word
