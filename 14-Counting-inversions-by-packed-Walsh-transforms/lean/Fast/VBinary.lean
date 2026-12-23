module

public import Fast.VRead

@[expose] public section
namespace Fast.Vec
open Inv Inv.RAM Fast.Tab

def sweep (z : E) : Code :=
  wipe 2 ▷ wipe 4 ▷ .repeat 27 (.reg 3) (readPoint z)

variable {a : Inv.Scale} {m v : Heap} {r : Tape} {i b d : ℕ} {xs ys : List ℕ} {z : E}

theorem sweep_run (g : Context a (padded ys a.N) b d) (f : Regs a b d r)
    (hy : Input a r m ys) (acc : Accounted a (padded ys a.N) b m)
    (query : Query a (padded ys a.N) b d m r z) (ht : z.cost ≤ 100) :
    ∃ v, Run a.w a.s (sweep z) r m v (300*a.N) ∧ v 0=m 0 ∧
      Accounted a (padded ys a.N) (b*d) v := by
  obtain ⟨u,ru,eu,zu⟩ := wipe_run 2 f.n m
  obtain ⟨w,rw,ew,zw⟩ := wipe_run 4 f.n u
  have h0 : Scan a (padded ys a.N) b d m w 0 := by
    refine ⟨(ew _ (by decide)).trans (eu _ (by decide)),
      (ew _ (by decide)).trans (eu _ (by decide)),?_,?_,by simp,?_⟩
    · intro i hi; simp [ew 2 (by decide),zu i hi,seen]
    · intro i hi
      rw [List.take_zero,zw _ hi.le]
      exact accurate_zero _ _ _
    intro i _ hi
    rw [ew 9 (by decide),eu 9 (by decide)]
    exact acc _ hi
  have en : Eval a.w a.s r w (.reg 3) a.N := .regEq f.n (a.small le_rfl)
  obtain ⟨v,rv,ev⟩ := Run.loopState (i:=27) (p:=readPoint z)
    (fun j v => Scan a (padded ys a.N) b d m v j) 230 en h0
    (fun i hi v s => ⟨_,readPoint_run g f hy hi s query ht,s.step g hi⟩)
    (t:=245*a.N) (by change 1+2+2*a.N+a.N*230 ≤ _; have := a.npos; omega)
  exact ⟨v,(ru.seq (rw.seq rv)).more (by have := a.npos; omega),ev.input,ev.done⟩

/-- An even quotient counts all previous occurrences of its odd sibling. -/
def single : E := E.read 2 (E.reg 33+1) * less (E.reg 33%2) 1

theorem sibling (xs : List ℕ) (b u : ℕ) :
    piece xs b 2 u = seen xs b (u+1) * (if u%2<1 then 1 else 0) := by
  induction xs with
  | nil => simp [piece,seen]
  | cons x xs ih =>
    unfold piece seen at *
    rw [List.countP_cons,List.countP_cons,ih,add_mul]
    simp only [beq_iff_eq,decide_eq_true_eq]
    split_ifs <;> omega

theorem single_query (g : Context a xs b 2) (m : Heap) (r : Tape) :
    Query a xs b 2 m r single := by
  intro i hi v s t _ p
  let u := value xs i/b
  have hu := g.key hi
  have eu : Eval a.w a.s t v (.reg 33) u := .regEq p.key (a.small hu.le)
  have er := eu.rem .two (by decide)
  have ej := (eu.add .one (a.small hu)).load (Fits.place hu) (s.counts _ hu)
    (a.small ((seen_le _ _ _ _).trans hi.le))
  have et : Eval a.w a.s t v (less (E.reg 33%2) 1) (if u%2<1 then 1 else 0) := by
    split
    · exact er.lt .one (by assumption)
    exact er.ge .one (by omega)
  rw [sibling]
  exact ej.mul et (a.small ((Nat.mul_le_mul (seen_le _ _ _ _) (show (if u%2<1 then 1 else 0) ≤ 1
    by split <;> decide)).trans (by simpa using hi.le)))

def lowBit : Code :=
  .bind 22 (pow2 (.reg 51)) (.bind 23 2 (sweep single))

theorem lowBit_run (hy : Input a r m ys) (rn : r 3=a.N) (hi : i < a.K)
    (acc : Accounted a (padded ys a.N) (2^i) m) :
    ∃ v, Run a.w a.s lowBit (put r 51 i) m v (310*a.N) ∧ v 0=m 0 ∧
      Accounted a (padded ys a.N) (2^(i+1)) v := by
  have ei : Eval a.w a.s (put r 51 i) m (.reg 51) i :=
    .regEq put_eq (a.small (hi.le.trans a.kn.le))
  have eb := ei.pow (a.shift hi.le)
  let r' := put (put (put r 51 i) 22 (2^i)) 23 2
  have g : Context a (padded ys a.N) (2^i) 2 :=
    ⟨hy.perm,by positivity,Nat.pow_le_pow_right (by decide) hi.le,by decide,a.np⟩
  have f : Regs a (2^i) 2 r' := by constructor <;> simp +decide [r',rn]
  obtain ⟨v,hv,ev,av⟩ := sweep_run g f
    (((hy.set _ _ (by decide)).set _ _ (by decide)).set _ _ (by decide)) acc
    (single_query g _ _) (by decide)
  rw [pow_succ]
  exact ⟨v,(Run.bind eb (.bind .two hv)).more (by change 3+(1+_+1)+1 ≤ _; have := a.npos; omega),
    ev,av⟩

end Fast.Vec
