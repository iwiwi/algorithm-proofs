module

public import RangeMode.AgBuildCost

@[expose] public section

namespace RangeMode.AG
open RAM Machine

structure Subject where
  A : List Nat
  pos : 0<A.length
  high : Above A.length
  keys : ∀ x∈A, x<2^Concrete.width A.length

namespace Subject

def n (i : Subject) := i.A.length
def a (i : Subject) := (Fine.plan Bulk.standard (i.n.log2+1) i.high).val
def arena (i : Subject) (H : Nat) : Arena := ⟨Concrete.width i.n,0,H*i.n⟩

theorem link (i : Subject) : Fine.Linked Bulk.standard i.n i.a := Fine.link i.pos i.high

theorem valid (i : Subject) : Valid (Concrete.width i.n) (startPre i.A) :=
  valid_pre i.pos i.keys

end Subject

/-- A single large-input preparation program, including actual code for
both the fine and saturated branches' retained data. -/
def Assembler (e : Nat) :=
  ∃ (b : Block) (H C : Nat), ∀ i : Subject, ∃ u v t,
    Goes (i.arena H) b (input [i.n]) (Positions.key i.A) u v t ∧
    StoredIndex i.A i.a v ∧ u 0=kept i.n ∧ Charge e C i.n t

variable {e C D K H : Nat} {b : Block} {q : Program} {A : List Nat}

theorem build_small (b : Block) (hq : QueryPair K q D)
    (hn : 0<A.length) (hx : ∀ x∈A, x<2^Concrete.width A.length)
    (hs : A.length<2^K) (hd : shortWork e K A.length ≤ D) (hr : 128 ≤ D) :
    Builds (bySize K b initBuild).program q D (FastPreparation D e) A := by
  obtain ⟨u,v,hg,hp⟩ := init_run hn hx
  have hv := valid_pre hn hx
  have hw := hg.below hv.1 (width_one _) rfl rfl hs b
  obtain ⟨j,hj,hf,hm,_⟩ := hw.finish hv
  have hi := hp (bySize K b initBuild).len
  have hc := (charge_short hn hd).mono (Nat.le_refl _) (show j≤K+7+shortBuild A.length by omega)
  have ht := Nat.mul_le_mul_right A.length hr
  refine ⟨j,_,hf,within_mono hm ht,?_,hc.simple,hc.fast,hq.small hi hs⟩
  rw [hi.length]; omega

theorem build_big (i : Subject) (hq : QueryPair K q D)
    {u v t} (hg : Goes (i.arena H) b (input [i.n]) (Positions.key i.A) u v t)
    (hs : StoredIndex i.A i.a v) (hu : u 0=kept i.n) (hc : Charge e C i.n t)
    (hK : 2^K≤i.n) (hd : overhead e (K+7) C≤D) (hr : 16385+H≤D) :
    Builds (bySize K b initBuild).program q D (FastPreparation D e) i.A := by
  have hw := hg.above i.valid.1 (width_one _) rfl rfl hK initBuild
  obtain ⟨j,hj,hf,hm,_⟩ := hw.finish i.valid
  have hp : Installed i.A i.a ⟨(bySize K b initBuild).len,u,v⟩ :=
    ⟨hw.valid i.valid,hu,hs⟩
  have he := (hc.overhead i.pos (K+7)).mono hd (show j≤K+7+t by omega)
  have ht := Nat.mul_le_mul_right i.n (by omega : H≤D)
  refine ⟨j,_,hf,within_mono hm ht,?_,he.simple,he.fast,hq.big i.link hp hK⟩
  rw [hp.length]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (show 16385≤D by omega))
  have := i.pos
  unfold kept; omega

theorem Assembler.contract (h : Assembler e) :
    ∃ build ask C, 0<C ∧ Contract (fun _ => True) build ask C (FastPreparation C e) := by
  obtain ⟨b,H,C,hb⟩ := h
  obtain ⟨K,hK⟩ := above_cutoff
  obtain ⟨q,R,hq⟩ := query_pair K
  obtain ⟨E,hE⟩ := finite_bound (shortWork e K) (2^K)
  let D := 16385+H+overhead e (K+7) C+R+E
  have hr : 16385+H≤D := by unfold D; omega
  have ha := hq D (by unfold D; omega)
  refine ⟨(bySize K b initBuild).program,q,D,by omega,?_⟩
  intro A hn _ hx
  rcases Nat.lt_or_ge A.length (2^K) with hs|hs
  · exact build_small b ha hn hx hs (Nat.le_trans (hE _ hs) (by unfold D; omega)) (by omega)
  let i : Subject := ⟨A,hn,(hK _ hn).mpr hs,hx⟩
  obtain ⟨u,v,t,hg,hi,hu,hc⟩ := hb i
  exact build_big i ha hg hi hu hc hs (by unfold D; omega) hr

theorem Assembler.simple (h : Assembler 0) : Simple (fun _ => True) := by
  obtain ⟨b,q,C,hC,hb⟩ := h.contract
  refine ⟨b,q,C,hC,?_⟩
  intro A hn hp hx
  obtain ⟨t,p,hf,hw,hs,hb',_,ha⟩ := hb A hn hp hx
  exact ⟨t,p,hf,hw,hs,hb',trivial,ha⟩

theorem Assembler.target (he : 0<e) (h : Assembler e) : Target := by
  obtain ⟨b,q,C,hC,hb⟩ := h.contract
  exact ⟨b,q,C,e,hC,he,hb⟩

end RangeMode.AG
