module

public import RangeMode.AgIncrement

@[expose] public section

namespace RangeMode.AG
open RAM Machine

/-- Turn a whole fixed program into a relocatable block, replacing
each halt by a jump to the end of the block. -/
def hook (k n : Nat) (i : Instr) : Instr :=
  if i=.halt then jump (k+n) else relocate k i

def Block.embed (q : Program) : Block where
  len := q.length
  code k := q.map (hook k q.length)
  length _ := List.length_map _

variable {a : Arena} {p q : Program} {k t : Nat} {s v : State}

theorem still {w : Nat} (hf : run q w s 1=s) (n : Nat) : run q w s n=s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_comm,run_add,hf,ih]

theorem transfer {j : Nat} (hp : At p k ((Block.embed q).code k))
    (hs : run q a.w s j=v) (hh : q[v.pc]?=some .halt)
    (hw : Within a.hi q a.w s (j+1))
    (hm : ∀ i≤j, EqTo a.lo (run q a.w s i).mem s.mem) :
    ∃ u≤j+1, Trace a p (advance k s) ⟨k+q.length,v.reg,v.mem⟩ u := by
  induction j generalizing s with
  | zero =>
    change s=v at hs; subst s
    have ht : p[(advance k v).pc]?=some (jump (k+q.length)) := by
      apply hp v.pc; simp [Block.embed,hh,hook]
    exact ⟨1,Nat.le_refl _,test_yes (Nat.le_refl _) ht⟩
  | succ j ih =>
    have hf : ∀ i, q[s.pc]?=some i →
        p[(advance k s).pc]?=some (hook k q.length i) := by
      intro i hi; apply hp s.pc; simp [Block.embed,hi]
    cases he : q[s.pc]? with
    | none =>
      have he' : run q a.w s 1=s := by simp [run,he]
      rw [still he'] at hs; subst v; rw [he] at hh; contradiction
    | some i =>
      have hx := hf i he
      have he' : run q a.w s 1=exec a.w s i := by simp [run,he]
      by_cases hi : i=.halt
      · subst i
        have ht : run q a.w s 1=s := he'
        rw [still ht] at hs; subst v
        rw [hook,ite_eq_left rfl] at hx
        exact ⟨1,by omega,test_yes (Nat.le_refl _) hx⟩
      rw [hook,ite_eq_right hi] at hx
      have hh' (l : Nat) : run q a.w (exec a.w s i) l=run q a.w s (1+l) := by
        rw [run_add,he']
      have hv : Trace a p (advance k s) (advance k (exec a.w s i)) 1 := by
        rw [relocate_step]
        apply Trace.step hx (relocate_ok (hw 0 (by omega) _ he) (Nat.le_refl _) _)
        rw [←relocate_step,←he']; exact hm 1 (by omega)
      rw [Nat.add_comm,run_add,he'] at hs
      obtain ⟨u,hu,ht⟩ := ih hs (by
        intro l hl ins hfetch
        rw [hh'] at hfetch ⊢
        exact hw (1+l) (by omega) ins hfetch) (by
        intro l hl
        rw [hh']
        intro x hx
        exact (hm _ (by omega) x hx).trans ((congrArg (fun z : State => z.mem x) he'.symm).trans
          (hm 1 (by omega) x hx)).symm)
      exact ⟨_,by omega,hv.thenDo ht⟩

theorem Finishes_embed (hf : Finishes q a.w s t v)
    (hw : Within a.hi q a.w s t) (hm : ∀ i≤t, EqTo a.lo (run q a.w s i).mem s.mem)
    (h0 : s.pc=0) :
    Goes a (Block.embed q) s.reg s.mem v.reg v.mem t := by
  intro k p hp _
  have he : t-1+1=t := Nat.sub_add_cancel hf.1
  obtain ⟨u,hu,ht⟩ := transfer (a:=a) hp hf.2.1 hf.2.2 (by rw [he]; exact hw)
    (fun i hi => hm _ (by omega))
  rw [advance,h0,Nat.add_zero] at ht
  exact ⟨_,by omega,ht⟩

def guardedQuery (q : Program) (K : Nat) :=
  (bySize K (Block.embed q) initAsk).program

theorem ReadyIndex.guarded {q : Program} {A : List Nat} {h c K : Nat} {m : Tape}
    (hq : ReadyIndex q A h m (c*parameter A.length)) (hK : 2^K≤A.length) :
    ReadyIndex (guardedQuery q K) A h m ((K+7+c)*parameter A.length) := by
  refine ⟨hq.1,?_⟩
  intro l z hl hz
  have hv := hq.1.start hl hz
  obtain ⟨t,out,hf,ht,hw,hm,he,hx⟩ := hq.2 l z hl hz
  let a := Arena.mk (words 20 A.length) h (h+c*parameter A.length)
  have hg := Finishes_embed (a:=a) hf hw hm rfl
  rw [he] at hg
  obtain ⟨j,hj,hf',hw',hp'⟩ := (hg.above hv.1 (width_one _) rfl rfl hK initAsk).finish hv
  have hu : K+7+c*parameter A.length≤(K+7+c)*parameter A.length := by
    rw [Nat.add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (parameter_pos _)) _
  exact ⟨j,_,hf',by omega,within_mono hw' (Nat.add_le_add_left
    (by omega : c*parameter A.length≤_) h),hp',rfl,hx⟩

end RangeMode.AG
