module
public import Reach.ExportItem

@[expose] public section

/-! Record count and list tags are checked in the machine state, including the final empty case. -/
namespace Reach.Word
open Model
variable {w s t u i j k n : Nat} {M N Q : Mem} {p : Code}
variable {f g : Block} {a b c : Nat} {op : BOp}
variable {lo a b c e i j p q r x0 y0 z0 : Nat} {x y z : Data} {d h : Term}
variable {D : Nat} {L R : List (Nat × Nat)}

def tag (L : List (Nat × Nat)) := if L.isEmpty then 0 else 1

theorem list_tag (h : Stored lo M i (Alg.put L)) :
    i + 1 < M ptr ∧ M i = tag L := by
  cases L with
  | nil =>
    change Stored lo M i (.pair (.atom 0) (.atom 0)) at h
    exact ⟨h.openPair.2.1,h.openPair.2.2.1.value⟩
  | cons z r =>
    change Stored lo M i (.pair (.atom 1) (.pair (Alg.put z) (Alg.put r))) at h
    exact ⟨h.openPair.2.1,h.openPair.2.2.1.value⟩

theorem Good.counted (g : Good w s lo M) (h : 12 ≤ lo) (i : Nat) :
    Good w s lo (put M 4 i) ∧ Frame lo 4 M (put M 4 i) := by
  have p : put M 4 i ptr = M ptr := put_ne (by decide) ..
  refine ⟨⟨(put_ne (by decide) ..).trans g.zeroed,(put_ne (by decide) ..).trans g.unit,g.regs,
    by rw [p]; exact g.floor,by rw [p]; exact g.room,g.words⟩,?_,?_⟩
  · rw [p]; exact Nat.le_refl _
  intro j _ _ q; exact put_ne (by omega) ..

def advance := inc 4 4 ;; Block.load 10 9

theorem counted_tag (g : Good w s lo M) (r : 12 ≤ lo) (h : M 4 + 1 < s)
    (v : Stored lo M (M 9) (Alg.put L)) :
    ∃ N, Act w s lo 4 advance M N 2 ∧ N 4 = M 4 + 1 ∧ N 10 = tag L ∧
      (∀ j, j ≠ 4 → j ≠ 10 → N j = M j) ∧ Stored lo N (N 9) (Alg.put L) := by
  have A := g.inc (i:=4) (by omega) (by omega) h
  let U := put M 4 (M 4+1)
  have q : Act w s lo 4 (inc 4 4) M U 1 := ⟨(g.counted r _).1,(g.counted r _).2,A.spent⟩
  have v' : Stored lo U (U 9) (Alg.put L) := by
    rw [show U 9 = M 9 from put_ne (by decide) ..]; exact q.old v
  obtain ⟨l,e⟩ := list_tag v'
  have B := load_at w U 10 9 (U 9) (tag L) (g.slot (by omega)) (g.slot (by omega))
    (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans l q.ok.room)) rfl e
  have z := act_reg q.ok (by decide : first ≤ 10) (Nat.le_refl _) (by omega) B
  refine ⟨_,q.chain (z.trim (by decide)),(put_ne (by decide) ..).trans (put_eq ..),put_eq ..,?_,?_⟩
  · exact fun j l h => (put_ne (Ne.symm h) ..).trans (put_ne (Ne.symm l) ..)
  rw [put_ne (by decide : 10 ≠ 9)]; exact z.old v'

structure Writing (w s lo D n : Nat) (M : Mem) (R L : List (Nat × Nat)) : Prop where
  ok : Good w s lo M
  count : M 3 = n
  used : M 4 = R.length
  cursor : M 8 = D + 2*R.length
  data : Stored lo M (M 9) (Alg.put L)
  test : M 10 = tag L
  written : Flat M D (flatten R)

def exportItem := extract ;; emitPair ;; advance

theorem Writing.step {z : Nat × Nat} (p : Writing w s lo D n M R (z::L))
    (r : 12 ≤ D) (b : D+2*R.length+2 ≤ lo) :
    ∃ N, Spent w s exportItem M N 14 ∧ Writing w s lo D n N (R++[z]) L := by
  obtain ⟨U,A,t,x,y,u,v⟩ := extract_one p.ok (by omega) p.data
  have q : U 8 = D+2*R.length :=
    (A.low p.ok (by omega) (by decide : 8 < 9) (by decide)).trans p.cursor
  obtain ⟨V,B,_,d,f,k⟩ := emit_pair A.ok (by omega) b q
  have a : V 4 = R.length := (k 4 (by decide) (by omega)).trans
    ((A.low p.ok (by omega) (by decide : 4 < 9) (by decide)).trans p.used)
  have j : Stored lo V (V 9) (Alg.put L) := by
    rw [k 9 (by decide) (by omega)]; exact B.old v
  obtain ⟨N,C,h,g,i,o⟩ := counted_tag B.ok (by omega)
    (by have := B.ok.floor; have := B.ok.room; omega) j
  refine ⟨N,(Spent.ofAct A).join ((Spent.ofAct B).join (Spent.ofAct C)),C.ok,?_,?_,?_,o,g,?_⟩
  · exact (i 3 (by decide) (by decide)).trans ((k 3 (by decide) (by omega)).trans
      ((A.low p.ok (by omega) (by decide : 3 < 9) (by decide)).trans p.count))
  · rw [h,a,List.length_append,List.length_singleton]
  · rw [i 8 (by decide) (by decide),d,List.length_append,List.length_singleton]; omega
  rw [flatten_append]
  apply Flat.combine
  · apply p.written.same
    intro j hj hj'
    rw [flat_len] at hj'
    rw [i _ (by omega) (by omega),k _ (by omega) (by omega),x _ (by omega) (by omega)]
  rw [flat_len]; rw [y,u] at f
  exact f.same (fun _ h _ => i _ (by omega) (by omega))

end Reach.Word
