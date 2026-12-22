module
public import Reach.WordUnpack

@[expose] public section

/-! A fixed block and static register budget per term. Branches and feedback evaluate their tests explicitly. -/
namespace Reach.Word
open Model
variable {w s t u i j k n : Nat} {M N Q : Mem} {p : Code}
variable {f g : Block} {a b c : Nat} {op : BOp}
variable {lo a b c e i j p q r x0 y0 z0 : Nat} {x y z : Data} {d h : Term}

namespace Term

def width : Term → Nat
  | .seq f g | .both f g | .cond f g => 3 + max f.width g.width
  | .repeat f => 3 + f.width
  | _ => 3

theorem registers (t : Term) : 3 ≤ t.width := by
  cases t <;> simp [width]

def block : Term → Nat → Block
  | .pass,_ => .skip
  | .lit x,i => .lit i x
  | .fst,i => .load i i
  | .snd,i => getR i i
  | .math op,i => unpackPair i (i+1) ;; .calc op i (i+1) i
  | .seq f g,i => f.block i ;; g.block i
  | .both f g,i =>
    move (i+1) i ;; f.block (i+1) ;; move (i+2) i ;; g.block (i+2) ;; pack i (i+1) (i+2)
  | .cond f g,i => unpack i ;; .cond (i+1) (i+2) (f.block i) (g.block i)
  | .repeat f,i => .loop (i+1) (i+2) (f.block i ;; unpack i)

end Term

def Sim (w : Nat) (d : Term) (x : Data) (t : Nat) (y : Data) :=
  ∀ {s lo i : Nat} {M : Mem}, Good w s lo M → Safe w M → first ≤ i →
    i+d.width ≤ lo → M ptr+2*t < s → Stored lo M (M i) x →
    ∃ N, Act w s lo i (d.block i) M N (10*t) ∧ N ptr ≤ M ptr + 2*t ∧ Stored lo N (N i) y

theorem sim_pass : Sim w .pass x 1 x := by
  intro s lo i M g _ _ _ _ r
  exact ⟨M,⟨g,.refl ..,_,.skip,by omega⟩,by omega,r⟩

theorem sim_lit (v : a < 2^w) : Sim w (.lit a) x 1 (.atom a) := by
  intro s lo i M g _ f k _ _
  have b : i < lo := by simp [Term.width] at k; omega
  have c := Exec.lit (M:=M) (w:=w) (x:=a) (g.slot b)
  rw [Nat.mod_eq_of_lt v] at c
  exact ⟨_,(act_reg g f (Nat.le_refl _) b c).weaken (by decide),
    by rw [move_ptr f]; omega,by rw [put_eq]; exact .atom⟩

theorem sim_fst : Sim w .fst (.pair x y) 1 x := by
  intro s lo i M g _ f k _ p
  simp only [Term.width] at k
  obtain ⟨_,a,u,v,_⟩ := left_action g f (Nat.le_refl _) (by omega) p
  exact ⟨_,a.weaken (by decide),by rw [u]; omega,v⟩

theorem sim_snd : Sim w .snd (.pair x y) 1 y := by
  intro s lo i M g _ f k _ p
  simp only [Term.width] at k
  obtain ⟨_,a,u,v,_⟩ := right_action g f (Nat.le_refl _) (by omega) p
  exact ⟨_,a.weaken (by decide),by rw [u]; omega,v⟩

theorem sim_math (t : op = .minus → b ≤ a) (l : binary op a b < 2^w) :
    Sim w (.math op) (.pair (.atom a) (.atom b)) 1 (.atom (binary op a b)) := by
  intro s lo i M g _ f k _ p
  simp only [Term.width] at k
  obtain ⟨U,m,u,r,q,_⟩ := split_action g f (Nat.lt_succ_self _) (by omega) p
  have i₁ : i < lo := by omega
  have z := Exec.calc (M:=U) (op:=op) (w:=w) (g.slot i₁)
    (g.slot (by omega : i+1<lo)) (g.slot i₁)
  rw [r.value,q.value,exact_binary t l] at z
  have d := m.chain (act_reg m.ok f (Nat.le_refl i) i₁ z)
  exact ⟨_,d.weaken (by decide),by rw [move_ptr f,u]; omega,by rw [put_eq]; exact .atom⟩

end Reach.Word
