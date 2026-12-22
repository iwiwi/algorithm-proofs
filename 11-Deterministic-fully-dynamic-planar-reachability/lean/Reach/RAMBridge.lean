module
public import Reach.Online
public import Reach.Cost

@[expose] public section

/-! The deterministic amortized RAM target and an explicit reduction to
implementation obligations. The original worst-case targets are unchanged.
There is no inhabitant of the implementation interface supplied here. -/
namespace Reach.Model

/-- A potential charged in machine instructions starts at zero, is
nonnegative and cannot grow on queries. Both the actual query time
and the per-update amortized time include command and output costs. -/
def OnlineAmortized (a b : Nat) : Prop :=
  0 < b ∧ ∃ (init step : Code) (C d : Nat), 0 < C ∧
  ∀ n : Nat, ∃ (s : Nat) (Inv : Graph n → Mem → Nat → Prop) (time : Nat),
    let w := C * logScale n
    5 + n ≤ s ∧ s ≤ 2^w ∧ bound n 1 1 C d s ∧ bound n a b C d time ∧
    (∀ L : List (Fin n × Fin n), L.Nodup → planar (inputGraph L) →
      5 + 2*L.length ≤ s ∧
      ∃ t M, Run init w s 0 (input L) t M ∧
        bound n 1 1 C d (t + 5 + 2*L.length) ∧ Inv (inputGraph L) M 0) ∧
    (∀ (G : Graph n) M credit (o : Op n), planar G → Inv G M credit → planar (after G o) →
      ∃ t M' next, Run step w s 0 (command M o) t M' ∧
        t+4+next ≤ credit+time ∧ (o.kind = .ask → t+4 ≤ time ∧ next ≤ credit) ∧
        answer G o (M' 0) ∧ Inv (after G o) M' next)

def AmortizedRoot := OnlineAmortized 1 2
def TenSeventeenths := OnlineRAM 10 17

end Reach.Model

namespace Reach.Bridge
open Model Cost

/-- Missing implementation obligations, including update realizability.
`State` is a semantic description. The implementation must actually run
on the stated machine and must supply the structures used by the query,
including a cost certificate for all four external stages of the proof. -/
def Realization : Prop :=
  ∃ (init patch : Code) (C d : Nat), 0 < C ∧
  ∀ n : Nat, ∃ (s : Nat) (Enc : Mem → Online.State n → Meter → Prop),
    let R := radius n
    let K := factor n C d
    let w := (8*C^2) * logScale n
    5 + n ≤ s ∧ s ≤ 2^w ∧ s ≤ K*R^2 ∧
    (∀ L : List (Fin n × Fin n), L.Nodup → planar (inputGraph L) →
       5 + 2*L.length ≤ s ∧ ∃ t M S,
       Run init w s 0 (input L) t M ∧ t+5+2*L.length ≤ K*R^2 ∧
       Enc M S ⟨0,0⟩ ∧ S.phase = Online.beginPhase (inputGraph L) ∧
       ∀ x y, (S.prepare x y).Valid S.phase.graph x y) ∧
    (∀ M S m (o : Op n), Enc M S m → planar S.phase.graph →
       planar (after S.phase.graph o) →
       ∃ t N U l, Run patch w s 0 (command M o) t N ∧
          Enc N U l ∧ Online.Replace S o U ∧ N 0 = Online.bit S o ∧
          Bill R K m l (t+4) ∧
          (o.kind = .ask → t+4 ≤ K*R ∧ m = l))

theorem conditional_root (proof : Realization) : AmortizedRoot := by
  obtain ⟨init,patch,C,d,c,real⟩ := proof
  refine ⟨by decide,init,patch,8*C^2,d+d,Nat.mul_pos (by decide) (Nat.pow_pos c),?_⟩
  intro n
  obtain ⟨s,enc,fit,width,space,prep,advance⟩ := real n
  let K := factor n C d
  let R := radius n
  have pos : K > 0 := factor_pos n C d c
  let inv : Graph n → Mem → Nat → Prop := fun G M credit =>
    ∃ S m, enc M S m ∧ Online.Inv G S ∧ credit = potential R K m
  refine ⟨s,inv,allowance n C d,fit,width,linear c space,half (Nat.le_refl _),?_,?_⟩
  · intro L distinct legal
    obtain ⟨room,t,M,S,run,cost,stored,eq,valid⟩ := prep _ distinct legal
    refine ⟨room,t,M,run,linear c cost,S,⟨0,0⟩,stored,?_,?_⟩
    · obtain ⟨g,h⟩ := Online.begin_ok (inputGraph L)
      rw [←eq] at g h
      exact ⟨g,h,valid⟩
    · simp [potential]
  · intro G M credit o legal state allowed
    obtain ⟨S,m,stored,v,rfl⟩ := state
    have active := v.1
    rw [←active] at legal allowed
    obtain ⟨t,N,U,l,run,data,replaced,bit,bill,query⟩ := advance M S m o stored legal allowed
    obtain ⟨ans,correct⟩ := Online.step v replaced
    refine ⟨t,N,potential R K l,run,amortize bill pos,?_,?_,U,l,data,correct,rfl⟩
    · intro eq
      obtain ⟨time,rfl⟩ := query eq
      exact ⟨ask time pos,Nat.le_refl _⟩
    · rw [bit]
      exact ans

theorem worst_implies_amortized {a b : Nat} (h : OnlineRAM a b) : OnlineAmortized a b := by
  /- A uniform numerical bound exists since we work with natural costs.
     The needed lemma is proved below without taking a rational root. -/
  obtain ⟨b0,init,step,C,d,c,h⟩ := h
  refine ⟨b0,init,step,C,d,c,?_⟩
  intro n
  obtain ⟨s,I,f,w,space,prep,upd⟩ := h n
  let N := (C * (logScale n)^d)^b * (n+2)^a
  let over (i : Nat) := N < i^b
  have big : over (N+1) := by
    have le := Nat.pow_le_pow_right (n := N+1) (by omega) b0
    rw [Nat.pow_one] at le
    exact le
  have minimal : ∀ k, over k → ∃ i, over i ∧ ∀ j, over j → i ≤ j := by
    classical
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro ok
      by_cases h : ∃ j, j < k ∧ over j
      · obtain ⟨j,l,r⟩ := h
        exact ih j l r
      · exact ⟨k,ok,fun j e => Nat.le_of_not_lt (fun a => h ⟨j,a,e⟩)⟩
  obtain ⟨i,higher,least⟩ := minimal _ big
  have pos : 0 < i := by
    by_cases e : i = 0
    · subst i; simp [over,Nat.zero_pow b0] at higher
    · omega
  have enough : bound n a b C d (i-1) := by
    exact Nat.le_of_not_gt (fun l => by have := least (i-1) l; omega)
  have le (t : Nat) (h : bound n a b C d t) : t ≤ i-1 := by
    by_cases k : i ≤ t
    · exact False.elim (Nat.not_le_of_gt higher (Nat.le_trans (Nat.pow_le_pow_left k b)
        (by exact h)))
    · omega
  refine ⟨s,fun G M q => I G M ∧ q = 0,i-1,f,w,space,enough,?_,?_⟩
  · intro L ok g
    obtain ⟨fit,t,M,run,work,inv⟩ := prep _ ok g
    exact ⟨fit,t,M,run,work,inv,rfl⟩
  · rintro G M q o g ⟨inv,rfl⟩ l
    obtain ⟨t,N,run,bill,ans,valid⟩ := upd G M o g inv l
    have cost := le _ bill
    exact ⟨t,N,0,run,by omega,fun _ => ⟨cost,Nat.le_refl _⟩,ans,valid,rfl⟩

end Reach.Bridge
