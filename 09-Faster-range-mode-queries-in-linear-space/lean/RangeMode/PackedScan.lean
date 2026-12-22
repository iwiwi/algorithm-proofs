module

public import RangeMode.PackedContest

@[expose] public section

namespace RangeMode.Packed.Plan
open Thin Digits Probe

/-- The same pivot and both grid indices are carried through the loop. -/
def groups (z : Plan) (c m tab : Mem) (u p i j : Nat) : Nat → Work Nat
  | 0 => ⟨p,16⟩
  | b+1 => z.group c m tab u p i j b (groups z c m tab u p i j b)

theorem groups_spec {z : Plan} {P : Prefixes} {c m tab : Mem} (h : z.Counts P)
    (hc : Agrees z.prefixSpace c (z.prefixMem P)) (hm : Agrees z.tagsSpace m (z.tags P))
    (ht : Agrees z.tabSpace tab z.table) {u i j r : Nat} (hu : u < z.s)
    (hi : i < z.Q) (hj : j < z.Q) (hr : r ≤ z.B) :
    let a := z.groups c m tab u (z.sample P u) i j r
    a.val < z.D ∧ score P i j (z.sample P u) ≤ score P i j a.val ∧
      (∀ b < r, ∀ l < z.t, z.keep P (z.sample P u) (pair z.t b l) i j = true →
        score P i j (pair z.t b l) ≤ score P i j a.val) ∧
      a.time = 16+1024*r+512*total r (fun b => (z.picks (z.address P u i j b)).length) := by
  induction r with
  | zero => simp [groups,z.sample_lt,total]
  | succ r ih =>
    obtain ⟨hp,hv,hw,hs⟩ := ih (by omega)
    obtain ⟨ha,hb,hd,he⟩ := group_spec h hc hm ht hu hi hj (b := r) (by omega) hp
    rw [groups]
    refine ⟨ha,Nat.le_trans hv hb,?_,?_⟩
    · intro b hbr l hl hh
      by_cases be : b = r
      · subst b; exact hd _ hl hh
      · exact Nat.le_trans (hw b (by omega) l hl hh) hb
    · simp only [he,hs,total]; omega

def samples (z : Plan) (P : Prefixes) : Mem := fun u => z.sample P u

def pickPivot (z : Plan) (c v : Mem) (i j : Nat) :=
  Directory.champion (fun u =>
    let k := (v u).toNat
    if z.diffRead c i k ≤ z.W ∧ z.diffRead c j k ≤ z.W then
      z.N+1+z.preRead c k j-z.preRead c k i else 0) z.s

theorem pickPivot_eq {z : Plan} {P : Prefixes} {c v : Mem} (h : z.Counts P)
    (hc : Agrees z.prefixSpace c (z.prefixMem P)) (hv : Agrees z.s v (z.samples P))
    {i j : Nat} (hi : i < z.Q) (hj : j < z.Q) : z.pickPivot c v i j = z.best P i j := by
  apply champion_ext
  intro u hu
  simp only [hv u hu,samples,Int.toNat_natCast,diffRead_ok hc hi (z.sample_lt P u),
    diffRead_ok hc hj (z.sample_lt P u),preRead_ok h hc hi (z.sample_lt P u),
    preRead_ok h hc hj (z.sample_lt P u),rating,good,decide_eq_true_eq]

def scan (z : Plan) (c m tab v : Mem) (i j : Nat) : Work Nat :=
  let u := z.pickPivot c v i j
  let a := z.groups c m tab u (v u).toNat i j z.B
  ⟨a.val,1024*z.s+64+a.time⟩

def Wins (z : Plan) (P : Prefixes) (i j k : Nat) :=
  k < z.D ∧ ∀ x < z.D, score P i j x ≤ score P i j k

theorem scan_spec {z : Plan} {P : Prefixes} {c m tab v : Mem} (h : z.Counts P)
    (hc : Agrees z.prefixSpace c (z.prefixMem P)) (hm : Agrees z.tagsSpace m (z.tags P))
    (ht : Agrees z.tabSpace tab z.table) (hv : Agrees z.s v (z.samples P))
    {i j : Nat} (hi : i < z.Q) (hj : j < z.Q) (hij : i ≤ j) (hf : z.flagged P i j = false) :
    let a := z.scan c m tab v i j
    z.Wins P i j a.val ∧ a.time ≤ 5120*z.B+80 := by
  have hu := z.best_lt P i j
  obtain ⟨hk,hp,hm',he⟩ := groups_spec h hc hm ht hu hi hj (Nat.le_refl _)
  rw [picks_sum] at he
  obtain ⟨hc',hl⟩ := candidates h hf
  simp only [scan,pickPivot_eq h hc hv hi hj,hv _ hu,samples,Int.toNat_natCast,Wins]
  refine ⟨⟨hk,?_⟩,?_⟩
  · intro x hx
    by_cases hw : score P i j (z.chosen P i j) < score P i j x
    · have hb : x/z.t < z.B := (Nat.div_lt_iff_lt_mul z.tpos).mpr (by rwa [← z.d_eq])
      have ha := hm' _ hb _ (Nat.mod_lt x z.tpos)
      rw [Rule.pair_eta] at ha
      exact ha (hl hij x hx hw)
    · exact Nat.le_trans (Nat.le_of_not_gt hw) hp
  · unfold output chosen at hc'
    have := z.heavy_cost
    omega

end RangeMode.Packed.Plan
