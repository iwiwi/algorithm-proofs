module

public import RangeMode.AgBuildCost

@[expose] public section

namespace RangeMode.AG
open RAM Machine

/-- One invocation starts with the four argument registers and a memory
tape. It preserves every retained cell throughout, and returns the whole
tape unchanged, including temporary storage. -/
def Serves (q : Program) (A : List Nat) (h : Nat) (m : Tape) (budget l z : Nat) : Prop :=
  let w := words 20 A.length
  let start := init [A.length,l,z,h] m
  ∃ t out, Finishes q w start t out ∧ t≤budget ∧
    Within (h+budget) q w start t ∧
    (∀ j≤t, EqTo h (run q w start j).mem m) ∧
    out.mem=m ∧ Exact A l z (out.reg 0)

def Admissible (A : List Nat) : Prop :=
  0<A.length ∧ ∀ x∈A, x<2^words 20 A.length

/-- The tape is uniquely determined by its first h words. -/
structure Frozen (A : List Nat) (h : Nat) (m : Tape) : Prop where
  limit : h+1≤16385*A.length
  header : h<2^words 20 A.length
  data : Small (words 20 A.length) m
  pad : ∀ j, h≤j → m j=0

def ReadyIndex (q : Program) (A : List Nat) (h : Nat) (m : Tape) (budget : Nat) : Prop :=
  Frozen A h m ∧ ∀ l z, l<z → z≤A.length → Serves q A h m budget l z

variable {q : Program} {A : List Nat} {h t u c d l z : Nat} {m : Tape} {p : State}

theorem Serves.mono (hq : Serves q A h m t l z) (ht : t≤u) :
    Serves q A h m u l z := by
  obtain ⟨j,b,hf,hj,hw,hm,hb,he⟩ := hq
  exact ⟨j,b,hf,Nat.le_trans hj ht,within_mono hw (Nat.add_le_add_left ht _),hm,hb,he⟩

theorem ReadyIndex.mono (hq : ReadyIndex q A h m t) (ht : t≤u) :
    ReadyIndex q A h m u := ⟨hq.1,fun _ _ hl hz => (hq.2 _ _ hl hz).mono ht⟩

theorem frozen_pre (hv : Valid (words 20 A.length) p) (hs : p.reg 0+1≤16385*A.length) :
    Frozen A (p.reg 0) (retained p (p.reg 0)) := by
  refine ⟨hs,hv.1 _,?_,?_⟩
  · intro j; unfold retained; split
    · exact hv.2 _
    exact Nat.pow_pos (by decide)
  intro j hj; rw [retained,ite_eq_right (Nat.not_lt.mpr hj)]

theorem Frozen.start (hp : Frozen A h m) (hl : l<z) (hz : z≤A.length) :
    Valid (words 20 A.length) (init [A.length,l,z,h] m) := by
  apply init_valid _ hp.data
  intro x hx
  have := Concrete.cap_fits (show 0<A.length by omega)
  have hh : h<2^Concrete.width A.length := hp.header
  unfold Concrete.cap Concrete.width at *
  simp at hx; omega

theorem rate_sub (ht : t≤u) (hc : c≤d) {n : Nat} (hu : Rate c n u) : Rate d n t :=
  Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht 2))
    (Nat.le_trans hu (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)))

theorem ReadyIndex.answers (hp : ReadyIndex q A (p.reg 0) (retained p (p.reg 0)) t)
    (ht : t≤c*parameter A.length) (hr : Rate c A.length t)
    (hl : l<z) (hz : z≤A.length) : Answers q c A p l z := by
  obtain ⟨j,b,hf,hj,hw,hm,_,he⟩ := hp.2 l z hl hz
  refine ⟨j,b,hf,within_mono hw (Nat.add_le_add_left ht _),?_,he,
    Nat.le_trans hj ht,rate_sub hj (Nat.le_refl _) hr⟩
  intro k hk i hi
  exact (hm k hk i hi).trans (ite_eq_left hi)

theorem rate_scale (c : Nat) {n : Nat} (ht : Rate d n t) :
    Rate (c^2*d) n (c*t) := by
  unfold Rate at *; dsimp only at *
  rw [Nat.mul_pow,Nat.mul_assoc (c^2),Nat.mul_assoc (c^2) d,Nat.mul_assoc (c^2)]
  exact Nat.mul_le_mul_left _ ht

theorem param_rate : ∃ C, ∀ n, 0<n → Rate C n (parameter n) := by
  obtain ⟨K,hK⟩ := above_cutoff
  obtain ⟨D,hD⟩ := finite_bound (fun n => (parameter n)^2*(n.log2+1)^4) (2^K)
  refine ⟨D+Band.coeff Bulk.standard 1,fun n hn => ?_⟩
  rcases Nat.lt_or_ge n (2^K) with hs|hs
  · exact Nat.le_trans (hD _ hs) (Nat.le_trans (Nat.le_add_right ..)
      (Nat.le_trans (Nat.le_mul_of_pos_right _ hn) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))))
  have h := Fine.link (c:=Bulk.standard) hn ((hK _ hn).mpr hs)
  have he := h.pace
  rw [h.clock.formula] at he
  exact rate_sub (Nat.le_refl _) (Nat.le_add_left ..) he

end RangeMode.AG
