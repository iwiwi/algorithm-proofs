module
public import Reach.ReadTwin

@[expose] public section

/-! The live buffer lies between the fixed register window and the heap floor. Three pair allocations cons a pair of words onto an immutable list. -/
namespace Reach.Word
open Model
variable {w s t u i j k n : Nat} {M N Q : Mem} {p : Code}
variable {f g : Block} {a b c : Nat} {op : BOp}
variable {lo a b c e i j p q r x0 y0 z0 : Nat} {x y z : Data} {d h : Term}
variable {D : Nat} {L R : List (Nat × Nat)}

def Quiet (lo : Nat) (M N : Mem) :=
  ∀ i, 12 ≤ i → i < lo → N i = M i

theorem Quiet.flat {l : List Nat} (h : Quiet lo M N) (d : 12 ≤ D) (r : D+l.length ≤ lo)
    (q : Flat M D l) : Flat N D l := q.same (fun _ k u => h _ (by omega) (by omega))

theorem Quiet.trans (h : Quiet lo M N) (k : Quiet lo N Q) : Quiet lo M Q :=
  fun _ z t => (k _ z t).trans (h _ z t)

def consTwin := make 10 10 11 ;; make 9 10 9 ;; make 9 one 9

theorem cons_twin (g : Good w s lo M) (r : 12 ≤ lo) (h : M ptr + 6 < s)
    (a : M 10 = i) (b : M 11 = j) (l : Stored lo M (M 9) (Alg.put L)) :
    ∃ N, Act w s lo 9 consTwin M N 18 ∧ N ptr = M ptr+6 ∧ Quiet lo M N ∧
      Stored lo N (N 9) (Alg.put ((i,j)::L)) := by
  subst i j
  obtain ⟨U,A,t,p,k⟩ := act_make (a:=10) (b:=10) (c:=11) g (by decide) (by omega)
    (by omega) (by omega) (by decide) (by omega) (.atom (x:=M 10)) (.atom (x:=M 11))
  have l₁ : Stored lo U (U 9) (Alg.put L) := by
    rw [k _ (by omega) (by decide) (by decide)]; exact A.old l
  obtain ⟨V,B,u,q,m⟩ := act_make (a:=9) A.ok (by decide) (by omega) (by omega)
    (by omega) (by decide) (by omega) p l₁
  have o : Stored lo V (V one) (.atom 1) := by rw [B.ok.unit]; exact .atom
  obtain ⟨N,C,v,z,f⟩ := act_make (a:=9) B.ok (by decide) (by omega)
    (by unfold one; omega) (by omega) (by decide) (by omega) o q
  refine ⟨N,(A.trim (by decide)).chain (B.chain C),by omega,?_,z⟩
  intro i e y
  have n : i ≠ ptr := by unfold ptr; omega
  rw [f i y (by omega) n,m i y (by omega) n,k i y (by omega) n]

def loadItem := twin ;; consTwin

theorem load_item (g : Good w s lo M) (r : 12 ≤ lo) (h : M ptr + 6 < s)
    (p : M 8 = i+2) (d : 12 ≤ i) (b : i+2 ≤ lo) (f : Flat M i [a,c])
    (l : Stored lo M (M 9) (Alg.put L)) :
    ∃ N, Act w s lo 8 loadItem M N 22 ∧ N ptr = M ptr + 6 ∧ N 8 = i ∧ Quiet lo M N ∧
      Stored lo N (N 9) (Alg.put ((a,c)::L)) := by
  obtain ⟨U,A,t,e,k,y,u⟩ := read_twin g r p d b
  obtain ⟨N,B,z,q,v⟩ := cons_twin A.ok r (by omega)
    (k.trans (f 0 (by simp))) (y.trans (f 1 (by simp))) (L:=L)
    (by rw [u 9 (by decide) (by decide) (by decide)]; exact A.old l)
  refine ⟨N,A.chain (B.trim (by decide)),by omega,?_,Quiet.trans ?_ q,v⟩
  · exact (B.low A.ok (by omega) (by decide : 8 < 9) (by decide)).trans e
  intro j l h; exact u j (by omega) (by omega) (by omega)

end Reach.Word
