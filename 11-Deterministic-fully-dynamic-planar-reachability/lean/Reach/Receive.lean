module
public import Reach.RAMState

@[expose] public section

/-! Command registers and their tuple representation. The heap pointer and state pointer are kept for queries. -/
namespace Reach.Word
open Model
variable {w s t u i j k n : Nat} {M N Q : Mem} {p : Code}
variable {f g : Block} {a b c : Nat} {op : BOp}
variable {lo a b c e i j p q r x0 y0 z0 : Nat} {x y z : Data} {d h : Term}
variable {D : Nat} {L R : List (Nat × Nat)}
variable {o : Op n}

def tagOf : Kind → Nat
  | .insert => 1
  | .delete => 2
  | .ask => 3

def request (x : Data) (o : Op n) := Alg.put (x,tagOf o.kind,o.a.val,o.b.val)

theorem tag_size (k : Kind) : tagOf k ≤ 3 := by cases k <;> decide

theorem tag_test (k : Kind) : 3 ≤ tagOf k ↔ k = .ask := by cases k <;> decide

theorem command_words (M : Mem) (o : Op n) :
    command M o 0 = tagOf o.kind ∧ command M o 1 = o.a.val ∧ command M o 2 = o.b.val ∧
      ∀ i, 3 ≤ i → command M o i = M i := by
  cases o with
  | mk k a b =>
    cases k <;> refine ⟨rfl,rfl,rfl,?_⟩ <;> intro i h <;>
      simp [command,put,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega]

theorem Live.commanded (r : Live w s D n M x) (o : Op n) :
    Live w s D n (command M o) x ∧ command M o ptr = M ptr ∧
      Frame (floorAt D n) 0 M (command M o) := by
  obtain ⟨e,u,v,f⟩ := command_words M o
  have p := f ptr (by decide)
  have a := r.ok
  have h : 3 < s ∧ n < s := by
    have := a.floor; have := a.room
    unfold floorAt at *; omega
  have g : Frame (floorAt D n) 0 M (command M o) :=
    ⟨Nat.le_of_eq p.symm,by
      intro i k l y
      exact f i (by unfold floorAt at y; omega)⟩
  refine ⟨⟨⟨(f _ (by decide)).trans a.zeroed,(f _ (by decide)).trans a.unit,a.regs,
    by rw [p]; exact a.floor,by rw [p]; exact a.room,a.words⟩,?_,
    (f _ (by decide)).trans r.count,by rw [f 4 (by decide)]; exact r.data.later g a.regs⟩,p,g⟩
  intro j
  have := a.words
  have := tag_size o.kind
  match j with
  | 0 => rw [e]; omega
  | 1 => rw [u]; omega
  | 2 => rw [v]; omega
  | k+3 => rw [f _ (by omega)]; exact r.safe _

def receive := move 8 ptr ;; make 9 1 2 ;; make 9 0 9 ;; make 9 4 9

theorem Live.pack (r : Live w s D n M x) (d : 12 ≤ D) (h : M ptr + 6 < s) :
    ∃ N, Act w s (floorAt D n) 8 receive M N 19 ∧ N ptr = M ptr+6 ∧
      N 8 = M ptr ∧ Ready w s D n N (Alg.put (x,M 0,M 1,M 2)) := by
  have l : 12 ≤ floorAt D n := by unfold floorAt; omega
  have g := r.ok
  have e := g.copy (i:=8) (j:=ptr) (by omega) g.regs (r.safe _)
  have A := act_reg g (by decide : first ≤ 8) (Nat.le_refl _) (by omega) e
  let U := put M 8 (M ptr)
  have p : U ptr = M ptr := move_ptr (by decide : first ≤ 8) ..
  have u (i) (t : i ≤ 4) : Stored (floorAt D n) U (U i) (.atom (M i)) := by
    rw [show U i = M i from put_ne (by omega) ..]; exact .atom
  obtain ⟨V,B,p₁,f₁,k₁⟩ := act_make (a:=9) A.ok (by decide) (by omega)
    (by omega) (by omega) (by decide) (by change U ptr + 2 < s; omega)
    (u 1 (by decide)) (u 2 (by decide))
  have v : Stored (floorAt D n) V (V 0) (.atom (M 0)) := by
    rw [k₁ 0 (by omega) (by decide) (by decide)]; exact B.old (u _ (by decide))
  change V ptr = U ptr+2 at p₁
  obtain ⟨W,C,p₂,f₂,k₂⟩ := act_make (a:=9) B.ok (by decide) (by omega)
    (by omega) (by omega) (by decide) (by omega) v f₁
  have t : Stored (floorAt D n) W (W 4) x := by
    rw [k₂ 4 (by omega) (by decide) (by decide),k₁ 4 (by omega) (by decide) (by decide),
      put_ne (by decide : 8 ≠ 4)]
    exact C.old (B.old (A.old r.data))
  obtain ⟨N,F,p₃,f₃,k₃⟩ := act_make (a:=9) C.ok (by decide) (by omega)
    (by omega) (by omega) (by decide) (by omega) t f₂
  have all := A.chain ((B.chain (C.chain F)).trim (by decide))
  refine ⟨N,all,by omega,?_,F.ok,all.safe r.safe,?_,f₃⟩
  · rw [k₃ 8 (by omega) (by decide) (by decide),k₂ 8 (by omega) (by decide) (by decide),
      k₁ 8 (by omega) (by decide) (by decide),put_eq]
  exact (all.low g (by omega) (by decide : 3 < 8) (by decide)).trans r.count

end Reach.Word
