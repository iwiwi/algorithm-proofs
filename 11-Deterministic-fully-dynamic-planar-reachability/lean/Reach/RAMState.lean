module
public import Reach.ExportLoop

@[expose] public section

/-! Live machine states, cold evaluation, and installation of the permanent root in register 4. -/
namespace Reach.Word
open Model
variable {w s t u i j k n : Nat} {M N Q : Mem} {p : Code}
variable {f g : Block} {a b c : Nat} {op : BOp}
variable {lo a b c e i j p q r x0 y0 z0 : Nat} {x y z : Data} {d h : Term}
variable {D : Nat} {L R : List (Nat × Nat)}

structure Live (w s D n : Nat) (M : Mem) (x : Data) : Prop where
  ok : Good w s (floorAt D n) M
  safe : Safe w M
  count : M 3 = n
  data : Stored (floorAt D n) M (M 4) x

def install := move 4 9

theorem Ready.install (r : Ready w s D n M x) (l : 12 ≤ D) :
    ∃ N, Exec w s Word.install M 1 N ∧ Live w s D n N x ∧ N ptr = M ptr := by
  have a : 12 ≤ floorAt D n := by unfold floorAt; omega
  have e := r.ok.copy (by omega : 4 < floorAt D n) (by omega : 9 < floorAt D n) (r.safe _)
  obtain ⟨g,h⟩ := r.ok.counted a (M 9)
  exact ⟨_,e,⟨g,e.safe r.safe,(put_ne (by decide) ..).trans r.count,by
    rw [put_eq]; exact r.data.later h r.ok.regs⟩,put_ne (by decide) ..⟩

theorem Ready.run (r : Ready w s D n M x) (l : 9+d.width ≤ D) (v : Eval (2^w) d x t y)
    (q : M ptr + 2*t < s) :
    ∃ N, Act w s (floorAt D n) 9 (d.block 9) M N (10*t) ∧
      Ready w s D n N y ∧ N ptr ≤ M ptr + 2*t := by
  have a : 9+d.width ≤ floorAt D n := by unfold floorAt; omega
  obtain ⟨N,e,p,k⟩ := simulate v r.ok r.safe (by decide : first ≤ 9) a q r.data
  exact ⟨_,e,⟨e.ok,e.safe r.safe,(e.low r.ok (by omega) (by decide : 3 < 9) (by decide)).trans r.count,
    k⟩,p⟩

def cold (d : Term) := d.block 9 ;; install
def init (D : Nat) (d : Term) := loadInput D ;; cold d
def refresh (D : Nat) (d : Term) := reload D ;; cold d

theorem Ready.cold (r : Ready w s D n M x) (l : 9+d.width ≤ D) (v : Eval (2^w) d x t y)
    (q : M ptr + 2*t < s) :
    ∃ N, Spent w s (Word.cold d) M N (10*t+1) ∧ Live w s D n N y ∧ N ptr ≤ M ptr + 2*t := by
  obtain ⟨U,A,z,u⟩ := r.run l v q
  obtain ⟨N,B,h,e⟩ := z.install (by have := d.registers; omega)
  exact ⟨_,(Spent.ofAct A).join B.spent,h,by omega⟩

theorem init_run (l : 9+d.width ≤ D) (A : List (Fin n × Fin n))
    (v : Eval (2^w) d (graph n (raw A)) t x) (h : floorAt D n + 6*A.length+4 + 2*t < s)
    (u : s ≤ 2^w) (b : D+2*A.length ≤ floorAt D n) :
    ∃ N, Spent w s (init D d) (input A) N (39*A.length+10*t+32) ∧
      Live w s D n N x ∧ N ptr ≤ floorAt D n + 6*A.length+4+2*t := by
  obtain ⟨U,a,g,p⟩ := load_input (D:=D) (by have := d.registers; omega) A (by omega) u b
  obtain ⟨N,e,f,q⟩ := g.cold l v (by omega)
  exact ⟨_,(a.join e).bump (by omega),f,by omega⟩

theorem Ready.refresh (p : Ready w s D n M (Alg.put L)) (l : 9+d.width ≤ D)
    (v : Eval (2^w) d (graph n L) t y) (h : floorAt D n + 6*L.length+4+2*t < s)
    (b : D+2*L.length ≤ floorAt D n) :
    ∃ N, Spent w s (Word.refresh D d) M N (38*L.length+10*t+30) ∧
      Live w s D n N y ∧ N ptr ≤ floorAt D n + 6*L.length+4+2*t := by
  obtain ⟨U,a,g,r⟩ := reload_graph p (by have := d.registers; omega) b (by omega)
  obtain ⟨N,e,f,q⟩ := g.cold l v (by omega)
  exact ⟨_,(a.join e).bump (by omega),f,by omega⟩

end Reach.Word
