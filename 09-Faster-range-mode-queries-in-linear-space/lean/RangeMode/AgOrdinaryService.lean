module

public import RangeMode.AgAssembler
public import RangeMode.AgEndToEnd

@[expose] public section

namespace RangeMode.AG
open RAM Machine

/-- Floor of the ordinary preparation budget. -/
def ordinaryTime (n : Nat) := n^2/parameter n

theorem parameter_le_n {n : Nat} (hn : 0<n) : parameter n≤n := by
  apply Nat.le_trans _ (Nat.log2_self_le (Nat.ne_of_gt hn))
  apply Nat.pow_le_pow_right (by decide : 0<2)
  omega

theorem ordinary_floor (n : Nat) (hn : 0<n) : n≤ordinaryTime n := by
  rw [ordinaryTime, Nat.le_div_iff_mul_le (parameter_pos _),Nat.pow_two]
  exact Nat.mul_le_mul_left _ (parameter_le_n hn)

theorem ordinary_price {n C j : Nat} (hn : 0<n) (h : j*parameter n≤C*n^2) :
    j≤C*2*ordinaryTime n := by
  have hs := Nat.le_trans hn (ordinary_floor n hn)
  have ht := Nat.div_add_mod (n^2) (parameter n)
  have hu := Nat.mod_lt (n^2) (parameter_pos n)
  have hv : parameter n ≤ parameter n*(n^2/parameter n) := Nat.le_mul_of_pos_right _ hs
  have hw : n^2 ≤ 2*(ordinaryTime n*parameter n) := by
    rw [ordinaryTime,Nat.mul_comm (n^2/parameter n)]; omega
  apply Nat.le_of_mul_le_mul_right _ (parameter_pos n)
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.le_trans h (Nat.mul_le_mul_left _ hw)

variable {b q : Block} {K C D R d c H : Nat} {A : List Nat}

theorem direct_below (ha : Admissible A) (hK : A.length<2^K)
    (hd : shortRate K A.length≤d) (hc : shortWork 0 K A.length≤C)
    (ht : C*2≤D) (hs : 128≤D) (b q : Block) :
    ProducesIndex (bySize K b initBuild).program (bySize K q initAsk).program
      D d ordinaryTime A := by
  obtain ⟨u,v,hg,hi⟩ := init_run ha.1 ha.2
  have hv := valid_pre ha.1 ha.2
  have hw := hg.below hv.1 (width_one _) rfl rfl hK b
  obtain ⟨j,hj,hf,hm,_⟩ := hw.finish hv
  have hp := hi (bySize K b initBuild).len
  have hh := (charge_short ha.1 hc).mono (Nat.le_refl _)
    (show j≤K+7+shortBuild A.length by omega)
  exact ⟨j,_,hf,hw.valid hv,within_mono hm (Nat.mul_le_mul_right _ hs),
    Nat.le_trans (ordinary_price ha.1 hh.simple) (Nat.mul_le_mul_right _ ht),
    by rw [hp.length]; omega, hp.service ha.1 hK hd q⟩

theorem direct_above (i : Subject) (hq : Asks Bulk.standard q c) {u v t}
    (hg : Goes (i.arena H) b (input [i.n]) (Positions.key i.A) u v t)
    (hs : StoredIndex i.A i.a v) (hu : u 0=kept i.n) (hc : Charge 0 C i.n t)
    (hK : 2^K≤i.n) (hd : K+extra c≤d) (ht : overhead 0 (K+7) C*2≤D) (hr : H≤D) :
    ProducesIndex (bySize K b initBuild).program (bySize K q initAsk).program
      D d ordinaryTime i.A := by
  have hw := hg.above i.valid.1 (width_one _) rfl rfl hK initBuild
  obtain ⟨j,hj,hf,hm,_⟩ := hw.finish i.valid
  have hp : Installed i.A i.a ⟨(bySize K b initBuild).len,u,v⟩ :=
    ⟨hw.valid i.valid,hu,hs⟩
  have he := (hc.overhead i.pos (K+7)).mono (Nat.le_refl _) (show j≤K+7+t by omega)
  exact ⟨j,_,hf,hw.valid i.valid,within_mono hm (Nat.mul_le_mul_right _ hr),
    Nat.le_trans (ordinary_price i.pos he.simple) (Nat.mul_le_mul_right _ ht),
    by change i.n≤u 0; rw [hu,kept]; omega,
    (hq.large i.link hp hK).mono (Nat.mul_le_mul_right _ hd)⟩

/-- A direct large-input constructor supplies the same reusable query
interface on its actual retained data as the separate index proof. -/
theorem Assembler.direct (h : Assembler 0) : Uniform ordinaryTime := by
  obtain ⟨b,H,C,hb⟩ := h
  obtain ⟨K,hK⟩ := above_cutoff
  obtain ⟨q,c,hq⟩ := ask Bulk.standard
  obtain ⟨V,hV⟩ := finite_bound (shortRate K) (2^K)
  obtain ⟨U,hU⟩ := finite_bound (shortWork 0 K) (2^K)
  let D := 128+H+U*2+overhead 0 (K+7) C*2
  let d := K+extra c+V+1
  refine ⟨(bySize K b initBuild).program,(bySize K q initAsk).program,D,d,
    by unfold D; omega,Nat.succ_pos _,?_⟩
  intro A ha
  rcases Nat.lt_or_ge A.length (2^K) with hs|hs
  · exact direct_below ha hs (Nat.le_trans (hV _ hs) (by unfold d; omega)) (hU _ hs)
      (by unfold D; omega) (by unfold D; omega) _ _
  let i : Subject := ⟨A,ha.1,(hK _ ha.1).mpr hs,ha.2⟩
  obtain ⟨u,v,t,hg,hi,hu,hc⟩ := hb i
  exact direct_above i hq hg hi hu hc hs (by unfold d; omega)
    (by unfold D; omega) (by unfold D; omega)

end RangeMode.AG
