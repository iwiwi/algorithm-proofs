module

public import RangeMode.AgSearchCost

@[expose] public section

namespace RangeMode.AG
open RAM Machine

/-- A preparation run with a separate address bound for the input,
retained output and auxiliary storage collectively. Only the prefix
selected by register zero and one length word survive. -/
def ProducesIndex (build ask : Program) (C d : Nat) (time : Nat → Nat) (A : List Nat) : Prop :=
  let w := words 20 A.length
  ∃ j p, Finishes build w (startPre A) j p ∧ Valid w p ∧
    Within (C*A.length) build w (startPre A) j ∧ j≤C*time A.length ∧
    A.length≤p.reg 0 ∧ ReadyIndex ask A (p.reg 0) (retained p (p.reg 0)) (d*parameter A.length)

/-- Uniformity and termination, with an explicit preparation budget. -/
def Uniform (time : Nat → Nat) :=
  ∃ (build ask : Program) (C d : Nat), 0<C ∧ 0<d ∧
    ∀ A, Admissible A → ProducesIndex build ask C d time A

namespace Monitor

variable {q : Program} {b : Block} {c C d D K : Nat} {A : List Nat}

theorem small_case (ha : Admissible A) (hK : A.length<2^K)
    (hd : shortRate K A.length≤d) (hc : K+7+shortBuild A.length≤C) (hs : 128≤C)
    (q : Program) (b : Block) :
    ProducesIndex (bySize K b initBuild).program (guardedQuery q K) C d bruteTime A := by
  obtain ⟨u,v,hg,hi⟩ := init_run ha.1 ha.2
  have hv := valid_pre ha.1 ha.2
  have hw := hg.below hv.1 (width_one _) rfl rfl hK b
  obtain ⟨j,hj,hf,hm,_⟩ := hw.finish hv
  have ht := (hi (bySize K b initBuild).len).service ha.1 hK hd (Block.embed q)
  exact ⟨j,_,hf,hw.valid hv,within_mono hm (Nat.mul_le_mul_right _ hs),
    Nat.le_trans (by omega : j≤C) (Nat.le_mul_of_pos_right _ (positive _ ha.1)),by
      rw [(hi (bySize K b initBuild).len).length]; omega,ht⟩

theorem big_case (i : Task q c)
    {u : Tape} (hg : Goes ((Task.start q c).a i) b (input [i.n]) (Positions.key i.A) u
      i.delivered (D*(Task.bill q c i.n+1))) (hu : u 0=kept i.n)
    (hK : 2^K≤i.n) (hd : K+7+c≤d) (hs : factor q c≤C)
    (hc : K+7+D*(Task.bill q c i.n+1)≤C*bruteTime i.n) :
    ProducesIndex (bySize K b initBuild).program (guardedQuery q K) C d bruteTime i.A := by
  have hv := valid_pre i.legal.1 i.legal.2
  have hw := hg.above hv.1 (width_one _) rfl rfl hK initBuild
  obtain ⟨j,hj,hf,hm,_⟩ := hw.finish hv
  have hp := i.installed ⟨(bySize K b initBuild).len,u,i.delivered⟩ hu rfl
  exact ⟨j,_,hf,hw.valid hv,within_mono hm (Nat.mul_le_mul_right _ hs),by
    change j≤C*bruteTime i.n; omega,
    by change i.n≤u 0; rw [hu,kept]; omega,
    (hp.guarded hK).mono (Nat.mul_le_mul_right _ hd)⟩

theorem construct (q : Program) (c : Nat) (hc : 0<c) (K : Nat)
    (hw : ∀ A : List Nat, Admissible A → 2^K≤A.length →
      ∃ m, ReadyIndex q A (kept A.length) m (c*parameter A.length)) :
    Uniform bruteTime := by
  obtain ⟨b,D,hb⟩ := Task.compile q hc
  let k := K+factor q c
  obtain ⟨V,hV⟩ := finite_bound (shortRate k) (2^k)
  obtain ⟨U,hU⟩ := finite_bound (fun n => k+7+shortBuild n) (2^k)
  obtain ⟨T,hT⟩ := charge q c D k
  let C := 128+U+T+factor q c
  let d := k+7+c+V
  refine ⟨(bySize k b initBuild).program,guardedQuery q k,C,d,by unfold C; omega,
    by unfold d; omega,?_⟩
  intro A ha
  rcases Nat.lt_or_ge A.length (2^k) with hs|hs
  · exact small_case ha hs (Nat.le_trans (hV _ hs) (Nat.le_add_left ..))
      (Nat.le_trans (hU _ hs) (by unfold C; omega)) (by unfold C; omega) _ _
  have h : factor q c ≤ A.length :=
    Nat.le_trans (Nat.le_add_left ..) (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) hs)
  obtain ⟨i,rfl⟩ := Task.exists_input ha h
    (hw A ha (Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)) hs))
  obtain ⟨u,hg,hu⟩ := hb i
  exact big_case i hg hu hs (Nat.le_add_right ..) (Nat.le_add_left ..)
    (Nat.le_trans (hT _ i.pos) (Nat.mul_le_mul_right _ (by unfold C; omega)))

end Monitor

/-- A deliberately slow constructor with a linear peak memory bound,
using a verified search over the finite index space. -/
theorem uniform_search : Uniform Monitor.bruteTime := by
  obtain ⟨K,hK⟩ := above_cutoff
  obtain ⟨b,c,h⟩ := ask Bulk.standard
  refine Monitor.construct (bySize K b initAsk).program (K+extra c)
    (by unfold extra; omega) K ?_
  exact fun A ha hs => h.witness ha ((hK _ ha.1).mpr hs) hs

end RangeMode.AG
