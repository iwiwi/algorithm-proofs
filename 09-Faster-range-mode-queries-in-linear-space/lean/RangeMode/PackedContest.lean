module

public import RangeMode.PackedTable

@[expose] public section

/-! Streaming maximum. The recursive equations model a loop with a
single running index. Each update pays for two complete score reads,
the candidate read, comparisons, and the loop overhead. -/
namespace RangeMode.Packed
open Thin Digits

def contest (f r : Nat → Nat) (seed : Work Nat) : Nat → Work Nat
  | 0 => seed
  | n+1 =>
    let prev := contest f r seed n
    let x := r n
    ⟨if f prev.val < f x then x else prev.val,prev.time+512⟩

theorem contest_spec {f g r : Nat → Nat} {seed : Work Nat} {d n : Nat}
    (hf : ∀ k < d, f k = g k) (hs : seed.val < d) (hr : ∀ i < n, r i < d) :
    let a := contest f r seed n
    a.val < d ∧ g seed.val ≤ g a.val ∧ (∀ i < n, g (r i) ≤ g a.val) ∧
      a.time = seed.time+512*n := by
  induction n with
  | zero => simp [contest,hs]
  | succ n ih =>
    obtain ⟨hp,hu,hw,ht⟩ := ih (fun i hi => hr i (by omega))
    have hx := hr n (by omega)
    simp only [contest,hf _ hp,hf _ hx]
    split
    · refine ⟨hx,by omega,?_,by omega⟩
      intro i hi
      by_cases he : i = n
      · exact Nat.le_of_eq (congrArg (fun j => g (r j)) he)
      · have := hw i (by omega); omega
    · refine ⟨hp,hu,?_,by omega⟩
      intro i hi
      by_cases he : i = n
      · subst i; omega
      · exact hw i (by omega)

theorem champion_ext {f g : Nat → Nat} {d : Nat} (h : ∀ i < d, f i = g i) :
    Directory.champion f d = Directory.champion g d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hd : Directory.champion g d < d+1 := by
      by_cases h0 : d = 0
      · subst d; simp [Directory.champion]
      · have := (Directory.champion_spec (d := d) (by omega) g).1; omega
    simp only [Directory.champion,ih (fun i hi => h i (by omega)),
      h d (by omega),h _ hd]

namespace Plan

def group (z : Plan) (c m tab : Mem) (u p i j b : Nat) (seed : Work Nat) :=
  let addr := z.tablePos c m u p i j b
  let block := view tab (addr*(z.t+1))
  contest (score (z.preRead c) i j)
    (fun l => pair z.t b (block (1+l)).toNat)
    ⟨seed.val,seed.time+1024⟩ (block 0).toNat

theorem score_read {z : Plan} {P : Prefixes} {c : Mem} (h : z.Counts P)
    (hc : Agrees z.prefixSpace c (z.prefixMem P)) {i j k : Nat}
    (hi : i < z.Q) (hj : j < z.Q) (hk : k < z.D) :
    score (z.preRead c) i j k = score P i j k := by
  rw [score,preRead_ok h hc hi hk,preRead_ok h hc hj hk]; rfl

theorem rec_len {xs : List Nat} {block : Mem} {w : Nat}
    (hb : Agrees (1+w) block (record xs)) : (block 0).toNat = xs.length := by
  rw [hb 0 (by omega)]
  simp [record,append]

theorem rec_elem {xs : List Nat} {block : Mem} {w i : Nat}
    (hb : Agrees (1+w) block (record xs)) (hw : xs.length ≤ w) (hi : i < xs.length) :
    (block (1+i)).toNat = xs[i] := by
  rw [hb (1+i) (by omega)]
  simp [record,append,List.getElem?_eq_getElem hi]

theorem group_spec {z : Plan} {P : Prefixes} {c m tab : Mem} (h : z.Counts P)
    (hc : Agrees z.prefixSpace c (z.prefixMem P)) (hm : Agrees z.tagsSpace m (z.tags P))
    (ht : Agrees z.tabSpace tab z.table) {u i j b : Nat} (hu : u < z.s)
    (hi : i < z.Q) (hj : j < z.Q) (hb : b < z.B) {seed : Work Nat} (hs : seed.val < z.D) :
    let a := z.group c m tab u (z.sample P u) i j b seed
    a.val < z.D ∧ score P i j seed.val ≤ score P i j a.val ∧
      (∀ l < z.t, z.keep P (z.sample P u) (pair z.t b l) i j = true →
        score P i j (pair z.t b l) ≤ score P i j a.val) ∧
      a.time = seed.time + 1024 + 512*(z.picks (z.address P u i j b)).length := by
  have ht' := table_at ht (z.address_bound P u i j b)
  let xs := z.picks (z.address P u i j b)
  let block := view tab (z.address P u i j b*(z.t+1))
  let r := fun x => pair z.t b (block (1+x)).toNat
  have hr : ∀ x < xs.length, r x < z.D := by
    intro x hx
    have hm' := (picks_spec P u i j b _).mp (List.getElem_mem (l := xs) hx)
    unfold r block
    rw [rec_elem ht' (z.picks_le _) hx,z.d_eq]
    exact pair_lt hb hm'.1
  have ha := contest_spec (n := xs.length) (seed := ⟨seed.val,seed.time+1024⟩)
    (f := score (z.preRead c) i j) (g := score P i j)
    (fun _ hk => score_read h hc hi hj hk) hs hr
  rw [group,tablePos_eq hc hm hu hi hj hb]
  simp only [rec_len ht']
  refine ⟨ha.1,ha.2.1,?_,ha.2.2.2⟩
  intro l hl hh
  obtain ⟨x,hx,he⟩ := List.mem_iff_getElem.mp ((picks_spec P u i j b l).mpr ⟨hl,hh⟩)
  have he' : r x = pair z.t b l := by
    unfold r block
    rw [rec_elem ht' (z.picks_le _) hx,he]
  rw [← he']
  exact ha.2.2.1 x hx

end Plan
end RangeMode.Packed
