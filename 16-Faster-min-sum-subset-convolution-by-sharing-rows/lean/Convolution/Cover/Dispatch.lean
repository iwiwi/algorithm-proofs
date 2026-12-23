module

public import Convolution.Cover.Combine

@[expose] public section
set_option autoImplicit false

/-! Every cut of an ordered profile has a mask that sends the prescribed
number of positions of each color to the suffix. -/

namespace MSSC

theorem portion_exists {a k i N : Nat} (ha : a ≤ N) (hk : k ≤ a) (hi : i ≤ a) :
    ∃ j, j ≤ k ∧ binom a k ≤ (N+1)*(binom i j * binom (a-i) (k-j)) := by
  have e := Nat.add_sub_of_le hi
  obtain ⟨j,hj,_,_,h⟩ := binom_allocate (show k ≤ i+(a-i) by omega)
    (show i+(a-i) ≤ N by omega)
  rw [e] at h
  exact ⟨j,hj,h⟩

theorem Block.feasible (t : Block) (ht : 0 < t.freq) :
    t.x ≤ t.a ∧ t.y ≤ t.b ∧ t.z ≤ t.c := by
  by_cases ha : t.x ≤ t.a
  · by_cases hb : t.y ≤ t.b
    · refine ⟨ha,hb,Nat.le_of_not_lt fun hc => ?_⟩
      simp [freq,binom_empty hc] at ht
    · simp [freq,binom_empty (Nat.lt_of_not_ge hb)] at ht
  · simp [freq,binom_empty (Nat.lt_of_not_ge ha)] at ht

theorem Block.allocate (t : Block) (ht : 0 < t.freq) {a b c : Nat}
    (ha : a ≤ t.a) (hb : b ≤ t.b) (hc : c ≤ t.c) (hs : a+b+c=t.n/2) :
    ∃ u ∈ t.allocations, (firstBlock u).a=a ∧ (firstBlock u).b=b ∧
      (firstBlock u).x ≤ t.x ∧ (firstBlock u).y ≤ t.y := by
  obtain ⟨tx,ty,tz⟩ := t.feasible ht
  have ta : t.a ≤ t.n := by unfold n; omega
  have tb : t.b ≤ t.n := by unfold n; omega
  have tc : t.c ≤ t.n := by unfold n; omega
  obtain ⟨x,hx,ex⟩ := portion_exists ta tx ha
  obtain ⟨y,hy,ey⟩ := portion_exists tb ty hb
  obtain ⟨z,hz,ez⟩ := portion_exists tc tz hc
  let u : Allocation := ((a,b,c),(x,y,z))
  refine ⟨u,?_,rfl,rfl,hx,hy⟩
  apply List.mem_filter.mpr
  constructor
  · have := ta
    simp only [box,u,mem_cross,triples_mem]
    omega
  · have hn : (firstBlock u).n+(t.lastBlock u).n=t.n := by
      simp only [u,firstBlock,lastBlock,n]; omega
    have hd : (firstBlock u).d+(t.lastBlock u).d=t.d := by
      simp only [u,firstBlock,lastBlock,d]; omega
    have ht : t.freq ≤ t.cushion*((firstBlock u).freq*(t.lastBlock u).freq) := by
      apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul ex ey) ez)
      apply Nat.le_of_eq
      simp only [u,firstBlock,lastBlock,Block.freq,cushion]
      ac_rfl
    have he : (firstBlock u).n = t.n/2 := hs
    simp only [good,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨he,hn⟩,hd⟩,ht⟩

theorem Block.receives (f : Block) (hf : 0 < f.freq) {a b s : Mask} (h : Cut a b s)
    (hs : s.length = f.n) (ha : pop a=f.a) (hb : pop b=f.b) :
    ∃ D ∈ f.family, D.length = s.length ∧ pop (meet D a) = f.x ∧ pop (meet D b) = f.y := by
  have ht : (a,b) ∈ f.targets := f.mem_targets.mpr
    ⟨mem_rows.mpr (by simp only [h.union_eq,hs,h,and_self]),ha,hb⟩
  obtain ⟨D,hD,e⟩ := f.dispatch hf ht
  refine ⟨D,hD,(mem_layer.mp (f.valid_mask hf hD)).1.trans hs.symm,?_⟩
  simpa [accepts] using e

theorem pop_halves (s : Mask) (i : Nat) : pop (s.take i)+pop (s.drop i)=pop s := by
  rw [← pop_append,List.take_append_drop]

theorem Block.covered (d : Nat) (t : Block) (ht : 0 < t.freq) {a b s : Mask} (hs : s.length=t.n)
    (h : Cut a b s) (ha : pop a=t.a) (hb : pop b=t.b) :
    ∃ D ∈ t.cover d, D.length = s.length ∧ pop (meet D a) = t.x ∧ pop (meet D b) = t.y := by
  induction d generalizing t a b s with
  | zero => exact t.receives ht h hs ha hb
  | succ d ih =>
    let i := t.n/2
    have hn : i ≤ s.length := by unfold i; omega
    have hl : (s.take i).length = i := by rw [List.length_take,Nat.min_eq_left hn]
    have hu := h.take i
    have hv := h.drop i
    have ha' := pop_halves a i
    have hb' := pop_halves b i
    have hc := pop_le (s.take i)
    have hc' := pop_le (s.drop i)
    rw [List.length_drop] at hc'
    have := hu.ranks
    have := hv.ranks
    have htotal : t.n=t.a+t.b+t.c := rfl
    obtain ⟨u,hU,eu,ev,hx,hy⟩ := t.allocate ht
      (show pop (a.take i) ≤ t.a by omega) (show pop (b.take i) ≤ t.b by omega)
      (show i-pop (s.take i) ≤ t.c by omega) (by change _ = i; omega)
    obtain ⟨hf,hn',_,_⟩ := properties hU
    obtain ⟨P,hP,hp,ep,gp⟩ := ih (firstBlock u) (positive ht hU).1
      (hl.trans hf.symm) hu eu.symm ev.symm
    obtain ⟨Q,hQ,hq,eq,gq⟩ := ih (t.lastBlock u) (positive ht hU).2
      (by rw [List.length_drop,hs]; unfold i; omega) hv
      (by change _=t.a-(firstBlock u).a; omega)
      (by change _=t.b-(firstBlock u).b; omega)
    rw [cover]
    refine ⟨P++Q,List.mem_flatMap.mpr ⟨u,hU,List.mem_map.mpr
      ⟨(P,Q),mem_cross.mpr ⟨hP,hQ⟩,rfl⟩⟩,?_,?_,?_⟩
    · rw [List.length_append,hp,hq,← List.length_append,List.take_append_drop]
    · rw [← List.take_append_drop i a,meet_join (hp.trans hu.len.1.symm),pop_append,ep,eq]
      exact Nat.add_sub_of_le hx
    · rw [← List.take_append_drop i b,meet_join (hp.trans hu.len.2.symm),pop_append,gp,gq]
      exact Nat.add_sub_of_le hy

theorem Profile.dispatch (t : Profile) {a b s : Mask} (hs : s.length=t.n)
    (h : Cut a b s) (ha : pop a=t.a) (hb : pop b=t.b) :
    ∃ D ∈ t.masks, pop (meet D a) = t.x ∧ pop (meet D b) = t.y := by
  obtain ⟨D,hD,_,hx,hy⟩ := Block.covered 2 t.frame t.freq_pos hs h ha hb
  exact ⟨D,hD,hx,hy⟩

end MSSC
