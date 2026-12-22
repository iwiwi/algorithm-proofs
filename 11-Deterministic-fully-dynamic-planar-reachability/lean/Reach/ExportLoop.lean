module
public import Reach.ExportStep

@[expose] public section

/-! The write loop scans each live entry exactly once. Its result has no dependency on the previous heap. -/
namespace Reach.Word
open Model
variable {w s t u i j k n : Nat} {M N Q : Mem} {p : Code}
variable {f g : Block} {a b c : Nat} {op : BOp}
variable {lo a b c e i j p q r x0 y0 z0 : Nat} {x y z : Data} {d h : Term}
variable {D : Nat} {L R : List (Nat × Nat)}

def writeLoop := Block.loop 10 zero exportItem
def writeHead (D : Nat) : Block := .lit 4 0 ;; .lit 8 D ;; .load 10 9
def exportList (D : Nat) := writeHead D ;; Block.cond 10 zero .skip writeLoop

theorem Writing.loop (p : Writing w s lo D n M R L) (d : 12 ≤ D)
    (h : D+2*(R.length+L.length) ≤ lo) (u : L ≠ []) :
    ∃ N, Spent w s writeLoop M N (15*L.length) ∧ Writing w s lo D n N (R++L) [] := by
  induction L generalizing R M with
  | nil => contradiction
  | cons z L ih =>
    rw [List.length_cons] at h ⊢
    obtain ⟨U,A,v⟩ := p.step d (by omega)
    have q := p.ok.slot (by omega : 10 < lo)
    have r := p.ok.slot (by unfold zero; omega : zero < lo)
    by_cases e : L = []
    · subst L
      exact ⟨U,A.stop q r (by rw [v.test,v.ok.zeroed]; exact Nat.le_refl _),v⟩
    obtain ⟨N,B,t⟩ := ih v (by rw [List.length_append,List.length_singleton]; omega) e
    have k : ¬ U 10 ≤ U zero := by
      rw [v.test,v.ok.zeroed]
      simp [tag,e]
    rw [List.append_assoc,List.singleton_append] at t
    exact ⟨_,(A.again q r k B).bump (by omega),t⟩

theorem write_head (p : Ready w s D n M (Alg.put L)) (d : 12 ≤ D) :
    ∃ N, Exec w s (writeHead D) M 3 N ∧ Writing w s (floorAt D n) D n N [] L := by
  have g := p.ok
  have l : D < floorAt D n := by unfold floorAt; omega
  have a := word_lit w M 4 0 (g.slot (by omega)) (by have := g.words; have := g.slot l; omega)
  let U := put M 4 0
  have q : Act w s (floorAt D n) 4 (.lit 4 0) M U 1 :=
    ⟨(g.counted (by omega) _).1,(g.counted (by omega) _).2,a.spent⟩
  have b := word_lit w U 8 D (g.slot (by omega)) (g.bound (g.slot l))
  have B := act_reg q.ok (by decide : first ≤ 8) (Nat.le_refl _) (by omega) b
  let V := put U 8 D
  have t : Stored (floorAt D n) V (V 9) (Alg.put L) := by
    rw [show V 9 = M 9 by simp [V,U,put]]; exact B.old (q.old p.data)
  obtain ⟨r,e⟩ := list_tag t
  have c := load_at w V 10 9 (V 9) (tag L) (g.slot (by omega)) (g.slot (by omega))
    (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans r B.ok.room)) rfl e
  have C := act_reg B.ok (by decide : first ≤ 10) (Nat.le_refl _) (by omega) c
  refine ⟨_,.seq a (.seq b c),C.ok,?_,?_,?_,?_,put_eq ..,flat_empty _ _⟩
  · simp [V,U,put,p.count]
  · simp [V,U,put]
  · simp [V,put]
  rw [put_ne (by decide : 10 ≠ 9)]; exact C.old t

theorem export_list (p : Ready w s D n M (Alg.put L)) (d : 12 ≤ D)
    (b : D+2*L.length ≤ floorAt D n) :
    ∃ N, Spent w s (exportList D) M N (15*L.length+5) ∧ Safe w N ∧ N 3 = n ∧
      N 4 = L.length ∧ Flat N D (flatten L) := by
  obtain ⟨U,A,q⟩ := write_head p d
  have a := p.ok.slot (by omega : 10 < floorAt D n)
  have r := p.ok.slot (by unfold zero; omega : zero < floorAt D n)
  by_cases e : L = []
  · subst L
    have y : U 10 ≤ U zero := by rw [q.test,q.ok.zeroed]; exact Nat.le_refl _
    exact ⟨U,A.spent.join (Exec.skip.spent.yes a r y writeLoop),A.safe p.safe,q.count,q.used,q.written⟩
  obtain ⟨N,B,v⟩ := q.loop d (by simpa) e
  have k : ¬ U 10 ≤ U zero := by rw [q.test,q.ok.zeroed]; simp [tag,e]
  exact ⟨N,(A.spent.join (B.no a r k .skip)).bump (by omega),B.safe (A.safe p.safe),
    v.count,v.used,v.written⟩

def reload (D : Nat) := exportList D ;; load D

theorem reload_graph (p : Ready w s D n M (Alg.put L)) (d : 12 ≤ D)
    (b : D+2*L.length ≤ floorAt D n) (h : floorAt D n + 6*L.length+4 < s) :
    ∃ N, Spent w s (reload D) M N (38*L.length+29) ∧ Ready w s D n N (graph n L) ∧
      N ptr = floorAt D n + 6*L.length+4 := by
  obtain ⟨U,A,t,c,e,f⟩ := export_list p d b
  obtain ⟨N,B,v,y⟩ := load_graph d h p.ok.words c e b t f
  exact ⟨_,(A.join B).bump (by omega),v,y⟩

end Reach.Word
