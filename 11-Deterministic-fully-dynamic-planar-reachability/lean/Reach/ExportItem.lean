module
public import Reach.LoadGraph

@[expose] public section

/-! Destruct the nonempty-list payload without touching the reserved buffer, then write its two endpoint words. -/
namespace Reach.Word
open Model
variable {w s t u i j k n : Nat} {M N Q : Mem} {p : Code}
variable {f g : Block} {a b c : Nat} {op : BOp}
variable {lo a b c e i j p q r x0 y0 z0 : Nat} {x y z : Data} {d h : Term}
variable {D : Nat} {L R : List (Nat × Nat)}

def extract := getR 9 9 ;; unpackPair 9 10 ;; unpackPair 10 11

theorem extract_one (g : Good w s lo M) (r : 12 ≤ lo)
    (l : Stored lo M (M 9) (Alg.put ((a,b)::L))) :
    ∃ N, Act w s lo 9 extract M N 8 ∧ N ptr = M ptr ∧ Quiet lo M N ∧
      N 11 = a ∧ N 10 = b ∧ Stored lo N (N 9) (Alg.put L) := by
  change Stored lo M (M 9) (.pair (.atom 1) (.pair (.pair (.atom a) (.atom b)) (Alg.put L))) at l
  obtain ⟨U,A,t,x,p⟩ := right_action g (by decide) (Nat.le_refl _) (by omega) l
  obtain ⟨V,B,q,y,z,k⟩ := split_action (b:=10) A.ok (by decide) (by decide) (by omega) x
  obtain ⟨N,C,u,v,w,e⟩ := split_action (b:=11) B.ok (by decide) (by decide) (by omega) y
  refine ⟨N,A.chain (B.chain (C.trim (by decide))),by omega,?_,v.value,w.value,?_⟩
  · intro j h b; rw [e _ (by omega) (by omega),k _ (by omega) (by omega),p _ (by omega)]
  rw [e 9 (by decide) (by decide)]; exact C.old z

def emit (b : Nat) := Block.save 8 b ;; inc 8 8

theorem emit_one (g : Good w s lo M) (r : 12 ≤ i) (l : i < lo) (v : M 8 = i)
    (u : b < 12) :
    ∃ N, Act w s lo 8 (emit b) M N 2 ∧ N ptr = M ptr ∧ N 8 = i+1 ∧ N i = M b ∧
      ∀ j, j ≠ 8 → j ≠ i → N j = M j := by
  have h := save_at w M 8 b i (M b) (g.slot (by omega)) (g.slot (by omega)) (g.slot l) v rfl
  have a := act_reg g (by decide : first ≤ 8) (by omega : 8 ≤ i) l h
  have q : put M i (M b) 8 = i := (put_ne (by omega) ..).trans v
  have t := a.ok.inc (i:=8) (j:=8) (by omega) (by omega)
    (by rw [q]; exact Nat.lt_of_le_of_lt (Nat.le_trans l g.floor) g.room)
  rw [q] at t
  have c := act_reg a.ok (by decide : first ≤ 8) (Nat.le_refl _) (by omega) t
  refine ⟨_,a.chain c,(move_ptr (by decide : first ≤ 8) ..).trans
    (move_ptr (by unfold first; omega : first ≤ i) ..),put_eq ..,
    (put_ne (by omega) ..).trans (put_eq ..),?_⟩
  exact fun j k m => (put_ne (Ne.symm k) ..).trans (put_ne (Ne.symm m) ..)

def emitPair := emit 11 ;; emit 10

theorem emit_pair (g : Good w s lo M) (r : 12 ≤ i) (l : i+2 ≤ lo) (v : M 8 = i) :
    ∃ N, Act w s lo 8 emitPair M N 4 ∧ N ptr = M ptr ∧ N 8 = i+2 ∧
      Flat N i [M 11,M 10] ∧ (∀ j, j ≠ 8 → j < i → N j = M j) := by
  obtain ⟨U,A,t,x,y,k⟩ := emit_one g r (by omega) v (by decide : 11 < 12)
  obtain ⟨N,B,u,z,w,f⟩ := emit_one A.ok (by omega) (by omega) x (by decide : 10 < 12)
  refine ⟨N,A.chain B,u.trans t,z,flat_two ((f _ (by omega) (by omega)).trans y)
    (w.trans (k _ (by decide) (by omega))),?_⟩
  exact fun j h m => (f j h (by omega)).trans (k j h (by omega))

end Reach.Word
