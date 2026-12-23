module

public import Fast.VUpdate

@[expose] public section
namespace Fast.Vec
open Inv Inv.RAM Fast.Tab

def useKey (z : E) : Code :=
  .bind 33 (E.reg 32/E.reg 22) (.bind 34 (.read 2 (.reg 33)) (update z))

def readPoint (z : E) : Code :=
  .branch (less (.reg 27) (.reg 0)) (.bind 32 (.read 0 (.reg 27)) (useKey z))
    (.bind 32 (.reg 27) (useKey z))

/-- The expression for retrieving the current strip's contribution can be
specialized either to one binary digit or to the packed multilevel result. -/
def Query (a : Inv.Scale) (xs : List ℕ) (b d : ℕ) (m : Heap) (r : Tape) (z : E) :=
  ∀ i, i < a.N → ∀ v, Scan a xs b d m v i →
    ∀ t, (∀ j, j ≤ 23 ∨ 54 < j → t j=r j) → Point xs b i t →
      Eval a.w a.s t v z (piece (xs.take i) b d (value xs i/b))

variable {a : Inv.Scale} {m v : Heap} {r : Tape} {i b d : ℕ} {xs ys : List ℕ} {z : E}

theorem useKey_run (g : Context a xs b d) (f : Regs a b d r)
    (hi : i < a.N) (s : Scan a xs b d m v i) (query : Query a xs b d m r z)
    (ht : z.cost ≤ 100) :
    Run a.w a.s (useKey z) (put (put r 27 i) 32 (value xs i)) v (afterPoint xs b d i v) 210 := by
  let x := value xs i
  let u := x/b
  let v0 := put (put r 27 i) 32 x
  let v1 := put v0 33 u
  let v2 := put v1 34 (seen (xs.take i) b u)
  have f0 := (f.set 27 i (by decide)).set 32 x (by decide)
  have ex : Eval a.w a.s v0 v (.reg 32) x := .regEq put_eq (a.small (g.lt hi).le)
  have eb : Eval a.w a.s v0 v (.reg 22) b := .regEq f0.base (a.small g.bn)
  have eu : Eval a.w a.s v1 v (.reg 33) u := .regEq put_eq (a.small (g.key hi).le)
  have el := eu.load (Fits.place (g.key hi).le) (s.counts _ (g.key hi).le)
    (a.small ((seen_le _ _ _ _).trans hi.le))
  have p : Point xs b i v2 := by constructor <;> simp +decide [v2,v1,v0,u,x]
  have eq := query i hi v s v2 (by
    intro j e
    simp only [v2,v1,v0,put_ne (show j ≠ 34 by omega),put_ne (show j ≠ 33 by omega),
      put_ne (show j ≠ 32 by omega),put_ne (show j ≠ 27 by omega)]) p
  have f2 := (f0.set 33 u (by decide)).set 34 (seen (xs.take i) b u) (by decide)
  exact (Run.bind (ex.div eb g.bp) (.bind el (update_run g f2 p hi s eq ht))).more (by decide)

theorem readPoint_run (g : Context a (padded ys a.N) b d) (f : Regs a b d r)
    (hy : Input a r m ys) (hi : i < a.N) (s : Scan a (padded ys a.N) b d m v i)
    (query : Query a (padded ys a.N) b d m r z) (ht : z.cost ≤ 100) :
    Run a.w a.s (readPoint z) (put r 27 i) v (afterPoint (padded ys a.N) b d i v) 230 := by
  have ei : Eval a.w a.s (put r 27 i) v (.reg 27) i := .regEq put_eq (a.small hi.le)
  have en : Eval a.w a.s (put r 27 i) v (.reg 0) ys.length :=
    .regEq (by simp +decide [hy.n]) (a.small hy.enough)
  have hv := useKey_run g f hi s query ht
  by_cases h : i < ys.length
  · have he : v 0 i = value (padded ys a.N) i := by
      rw [s.input,hy.data,value,padded,List.getElem?_append_left h]
      simp [start]
    exact (Run.yes (ei.lt en h) (by decide)
      (.bind (ei.load (Fits.place hi.le) he (a.small (g.lt hi).le)) hv)).more (by decide)
  have h' := Nat.le_of_not_gt h
  have he : i=value (padded ys a.N) i := by
    have el : i<(padded ys a.N).length := by rw [g.length]; exact hi
    rw [value,List.getElem?_eq_getElem el]
    simp only [Option.getD_some,padded,List.getElem_append_right h',List.getElem_range',Nat.one_mul]
    omega
  exact (Run.no (ei.ge en h') (.bind (ei.change he) hv)).more (by decide)

def wipe (j : Bank) : Code := .repeat 40 (E.reg 3+1) (.store j curr 0)

theorem wipe_run (j : Bank) (hn : r 3=a.N) (m : Heap) :
    ∃ v, Run a.w a.s (wipe j) r m v (20*a.N) ∧ Only j m v ∧
      ∀ i, i ≤ a.N → v j i=0 := by
  have e : Eval a.w a.s r m (.reg 3) a.N := .regEq hn (a.small le_rfl)
  have en := e.add .one (a.linear (by have := a.npos; omega))
  obtain ⟨u,rw,ew⟩ := write_vector (r0:=40) (b:=j) (d:=0) (a:=curr) (f:=0)
    (fun _ => 0) en (fun i v _ _ => by
      have hi := Nat.le_of_lt_succ i.isLt
      rw [zero_add]
      exact ⟨.regEq put_eq (a.small hi),Fits.place hi,.zero⟩)
    (c:=20*a.N) (by change 3+2+2*(a.N+1)+(a.N+1)*(1+1+1) ≤ _; have := a.npos; omega)
  exact ⟨_,rw,ew.only,fun i hi => by simpa using ew.atIndex ⟨i,Nat.lt_succ_of_le hi⟩⟩

end Fast.Vec
