module

public import Fast.Descriptor

@[expose] public section
namespace Fast.Tab.Modulus

variable {q : Modulus} {g : ℕ}
abbrev Plan (q : Modulus) (g : ℕ) := Network (raw (ZMod q.p) q.h) g

def pad {k : ℕ} (v : Fin k → ℕ) (i : ℕ) := if hi : i < k then v ⟨i,hi⟩ else 0

def columns (d : Plan q g) (a : Fin 5) : ℕ → ℕ :=
  if a=0 then pad d.l
  else if a=1 then pad d.r
  else if a=2 then pad (fun i => (d.a i).val)
  else if a=3 then pad (fun i => (d.b i).val)
  else pad d.out

def desc (d : Plan q g) := q.describe (columns d)

theorem pad_lt {k b : ℕ} {f : Fin k → ℕ} (hb : 0 < b) (h : ∀ i, f i < b) (i : ℕ) :
    pad f i < b := by
  unfold pad; split
  · exact h _
  exact hb

theorem columns_lt (d : Plan q g) (hg : g ≤ q.maxG) (a : Fin 5) (i : ℕ) :
    columns d a i < q.base := by
  have e : 0 < q.base := q.pp.trans q.pbase
  have h : 2^q.h+1+g < q.base := q.gate_space hg
  unfold columns
  split
  · exact pad_lt e (fun j => (d.hl j).trans (by omega)) i
  split
  · exact pad_lt e (fun j => (d.hr j).trans (by omega)) i
  split
  · exact pad_lt e (fun j => (d.a j).val_lt.trans q.pbase) i
  split
  · exact pad_lt e (fun j => (d.b j).val_lt.trans q.pbase) i
  exact pad_lt e (fun j => (d.bound j).trans h) i

theorem source_fields (d : Plan q g) (hg : g ≤ q.maxG) (i : Fin g) :
    q.atSlot (desc d) 0 i.val = d.l i ∧ q.atSlot (desc d) 1 i.val = d.r i ∧
    q.atSlot (desc d) 2 i.val = (d.a i).val ∧ q.atSlot (desc d) 3 i.val = (d.b i).val := by
  have hi := (i.isLt.trans_le hg).trans q.g_size
  have e := fun a => q.at_describe (columns d) (columns_lt d hg) a hi
  exact ⟨(e 0).trans (by simp +decide [columns,pad]),
    (e 1).trans (by simp +decide [columns,pad]),
    (e 2).trans (by simp +decide [columns,pad]),
    (e 3).trans (by simp +decide [columns,pad])⟩

theorem out_field (d : Plan q g) (hg : g ≤ q.maxG) (j : Fin q.s) :
    q.atSlot (desc d) 4 j.val = d.out j :=
  (q.at_describe (columns d) (columns_lt d hg) 4 (j.isLt.trans q.s_size)).trans
    (by simp +decide [columns,pad,show j.val < 2^q.h from j.isLt])

theorem witness (d : Plan q g) (hg : g ≤ q.maxG) : q.accepts g (desc d) := by
  have e : q.slots g ≤ q.size := Nat.add_le_add_left hg _
  constructor
  · constructor
    · intro i
      obtain ⟨h1,h2,_⟩ := source_fields d hg i
      rw [h1,h2]; exact ⟨d.hl i,d.hr i⟩
    intro j
    rw [out_field d hg j]
    exact d.bound j
  intro x
  let f (i : Fin q.size) := (d.v i.val (q.input x.val)).val
  have h (i : Fin q.size) : f i < 2^q.d := (ZMod.val_lt _).trans q.pbase
  let y : Fin q.tapes := ⟨join q.d f,join_lt h⟩
  have hw (i : ℕ) (hi : i < q.slots g) :
      q.wire y.val i = (d.v i (q.input x.val)).val := get_join h ⟨i,hi.trans_le e⟩
  refine ⟨y,?_,?_,?_,?_⟩
  · rw [hw 0 (by unfold Slice.slots; omega),d.zero]
    exact ZMod.val_zero
  · intro i
    rw [hw _ (by unfold Slice.slots; omega),d.input i]
    unfold input
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (show q.inputAt x.val i.val < q.p from Nat.mod_lt _ q.pp)]
  · intro i
    obtain ⟨hl,hr,ha,hb⟩ := source_fields d hg i
    have hi : q.s+1+i.val < q.slots g := Nat.add_lt_add_left i.isLt _
    rw [hl,hr,ha,hb,hw _ hi,hw _ ((d.hl i).trans hi),hw _ ((d.hr i).trans hi),
      gate_eq,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,d.eq i]
  · intro i; rw [out_field d hg i,hw _ (d.bound i),d.output i,q.resultAt_eq]

theorem exists_valid (q : Modulus) {z : ℕ} (hz : q.h ≤ 2^(2*z)) :
    ∃ g ≤ q.maxG, g ≤ q.s*Cascade.best z ∧ ∃ c : Fin q.descriptions, q.accepts g c.val := by
  have h : Mat.Costs (raw (ZMod q.p) q.h) (q.s * min (3*q.h) (Cascade.best z)) := by
    have u := raw_rate q.large hz
    rw [Rate,Fintype.card_fin] at u
    exact u
  obtain ⟨g,hg,⟨d⟩⟩ := network h
  have h1 : g ≤ q.maxG := hg.trans (Nat.mul_le_mul_left _ (min_le_left _ _))
  exact ⟨g,h1,hg.trans (Nat.mul_le_mul_left _ (min_le_right _ _)),
    ⟨desc d,q.describe_lt (columns d) (columns_lt d h1)⟩,witness d h1⟩

end Fast.Tab.Modulus
