module

public import RangeMode.AgFirstIndex

@[expose] public section

namespace RangeMode.AG
open RAM Machine

namespace Monitor.Task

open Cross.Wide (factorW)

variable {q : Program} {c : Nat}

def start (q : Program) (c : Nat) : Env (Task q c) where
  a i := ⟨words 20 i.n,0,i.capacity⟩
  d := 1
  r i := input [i.n]
  m i := Positions.key i.A
  seen := capacity

theorem room : Room (start q c) :=
  ⟨fun i => Nat.lt_trans (show 2<i.capacity by have := i.order; omega) i.fits,
    fun _ => Nat.le_refl _,fun i => Nat.le_of_lt i.fits⟩

theorem length : Know (start q c) n :=
  Know.reg (start q c) 0 (Nat.zero_lt_one)

theorem twice : Word (start q c) (fun i => 2*i.n) :=
  fun i => Nat.lt_trans (show 2*i.n<i.capacity by have := i.order; omega) i.fits

theorem cost : Word (start q c) t :=
  fun i => Nat.lt_trans (by
    have := i.room_for; simp only [simSpace,stateSize,u] at this; omega) i.fits

theorem clock : Eval (start q c) t (fun i => 2*i.n) := by
  let L (i : Task q c) := i.n.log2+1
  let r (i : Task q c) := (L i/factorW Bulk.standard 1).log2
  let τ (i : Task q c) := 2*i.n
  have hh : Room (start q c) := room
  have ht : Know (start q c) τ := hh.two.mul length twice
  have hb (i : Task q c) : L i≤τ i := by
    have := Nat.log2_le_self i.n
    have := i.pos
    unfold L τ; omega
  have hl : Eval (start q c) L τ :=
    ((length.logSteps hh ht twice (fun i => Nat.le_trans (Nat.le_succ _) (hb i))).add
      (hh.one.eval _) (twice.le hb))
  have hf : Know (start q c) (fun _ => factorW Bulk.standard 1) :=
    Know.lit _ (fun i => Nat.lt_trans (by have := i.order; omega) i.fits)
  have hr (i : Task q c) : r i<L i := by
    unfold r
    have ha := Nat.div_le_self (L i) (factorW Bulk.standard 1)
    by_cases h : L i/factorW Bulk.standard 1=0
    · rw [h]; unfold L; simp
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.log2_self_le h)) ha
  have hx : Eval (start q c) r τ :=
    (hl.div (hf.eval _)).logSteps hh ht twice
      (fun i => Nat.le_trans (Nat.le_of_lt (hr i)) (hb i)) (fun _ => Nat.le_refl _)
  have hν (i : Task q c) : (r i).log2+1≤τ i :=
    Nat.le_trans (Nat.succ_le_succ (Nat.log2_le_self _)) (Nat.le_trans (hr i) (hb i))
  have hv := hx.sub ((hx.logSteps hh ht twice
    (fun i => Nat.le_trans (Nat.le_succ _) (hν i)) (fun _ => Nat.le_refl _)).add
    (hh.one.eval _) (twice.le hν))
  have he := (((((hl.sub hx).sub hv).sub hx).sub hx).div (hh.two.eval _))
  have hp : Eval (start q c) (fun i => parameter i.n) τ := by
    apply he.letVal
    intro g hg hy
    have h (i : Task q c) : 2^((L i-r i-(r i-((r i).log2+1))-r i-r i)/2)=parameter i.n := by
      unfold parameter
      change _=2^((L i-r i-((r i-((r i).log2+1))+2*r i))/2)
      congr 2; omega
    exact ((hy.pow ((twice.pull hg).le (fun i => Nat.le_trans (Nat.le_of_eq (h i))
      (param_le i.pos)))).congr h).eval _
  have hc : Know (start q c) (fun _ => c) :=
    Know.lit _ (fun i => Nat.lt_trans (by have := i.order; omega) i.fits)
  exact (hc.eval _).mul hp cost

end Monitor.Task

end RangeMode.AG
