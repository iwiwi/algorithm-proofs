module

public import Sorting.Transfer

@[expose] public section

/-!
# The continuous one-round problem

This is the interface to the analytic construction. The interface contains no
sorting statement, comparison on a reference chain, or call to a subsequent
round. Theorems in this file transport its solution to a discrete batch.
-/

namespace Sorting
open Filter Topology
noncomputable section

structure Ticket where
  lo : ℝ
  len : ℝ
  mark : Option ℕ

def Ticket.Valid (z : Ticket) (L b : ℝ) (p : ℕ) : Prop :=
  0 ≤ z.lo ∧ z.lo + z.len ≤ L ∧ L * b^p ≤ z.len ∧
  ∀ k, z.mark = some k → z.len = (1-b) * (2:ℝ)^k

def Ticket.charge (z : Ticket) (L B θ : ℝ) : ℝ :=
  match z.mark with
  | none => lg z.len + B * (L / z.len) ^ θ
  | some k => (k : ℝ)

/-- Dimensionless constants shared by all calls to the one-round construction. -/
structure Params where
  rate : ℝ
  gain : ℝ
  p : ℕ
  minLength : ℝ
  rate_pos : 0 < rate
  rate_lt : rate < 1
  gain_pos : 0 < gain
  length_pos : 0 < minLength

variable {I : Type} {c : Params} {θ B L : ℝ}

def ValidRound [Fintype I] (c : Params) (θ L B : ℝ) (o : I → Ticket) (d : ℕ) : Prop :=
  (∀ i, (o i).Valid L (c.rate * B) c.p) ∧
  (d:ℝ) + ∑ i, (o i).charge L B θ ≤
    (Fintype.card I:ℝ) * (lg L + B - c.gain * (c.rate * B))

/-- The continuous assertion to prove. The decisions must work on *every*
strict path, with a single finite tree fixed before seeing the input. -/
def ContinuousRound (c : Params) (θ : ℝ) (cap : ℝ := 1) : Prop :=
  ∀ (I : Type) [Fintype I] (L B : ℝ),
    c.minLength ≤ L → 0 < B → B ≤ 1 → B ≤ cap → 1 / (c.rate * B)^c.p ≤ (Fintype.card I : ℝ) →
    ∃ t : Tree (Test I) (I → Ticket),
    ∀ f : I → ℝ, Function.Injective f → (∀ i, 0 < f i ∧ f i < L) → Generic f t →
      ValidRound c θ L B (t.run (realAnswer f)) (t.depth (realAnswer f)) ∧
      ∀ i, let z := t.run (realAnswer f) i
           z.lo ≤ f i ∧ f i ≤ z.lo + z.len

/-- Extend a guarantee on strict interior points to integer positions with
ties. The upper endpoint becomes strict because the perturbation is positive. -/
theorem strict_to_ranked {t : Tree (Test I) (I → Ticket)} [Fintype I]
    {ok : (I → Ticket) → ℕ → Prop}
    (h : ∀ f : I → ℝ, Function.Injective f → (∀ i, 0 < f i ∧ f i < L) → Generic f t →
      ok (t.run (realAnswer f)) (t.depth (realAnswer f)) ∧
      ∀ i, let z := t.run (realAnswer f) i
           z.lo ≤ f i ∧ f i ≤ z.lo + z.len)
    {w : I → ℝ} {v : I → ℕ} (hv : Function.Injective v)
    (hm : ∀ i j, v i < v j → w i ≤ w j) (hw : ∀ i, 0 ≤ w i ∧ w i < L) :
    ok (t.run (rankedAnswer w v)) (t.depth (rankedAnswer w v)) ∧
    ∀ i, let z := t.run (rankedAnswer w v) i
         z.lo ≤ w i ∧ w i < z.lo + z.len := by
  let z := t.run (rankedAnswer w v)
  have hd : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := eventually_mem_nhdsWithin
  have hb : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ i, perturb w v d i < L :=
    eventually_all.mpr fun i => (perturb_lim w v i).eventually_lt_const (hw i).2
  have he : ∀ᶠ d in 𝓝[>] (0:ℝ), ok z (t.depth (rankedAnswer w v)) ∧
      ∀ i, (z i).lo ≤ perturb w v d i ∧ perturb w v d i ≤ (z i).lo + (z i).len := by
    filter_upwards [hd,hb,stable hv hm t] with d hd hb hs
    have hi : Function.Injective (perturb w v d) := by
      intro i j h'
      rcases lt_trichotomy (v i) (v j) with hlt|heq|hlt
      · exact False.elim ((perturb_lt hm hd hlt).ne h')
      · exact hv heq
      · exact False.elim ((perturb_lt hm hd hlt).ne h'.symm)
    have hr := h _ hi (fun i => ⟨(hw i).1.trans_lt (perturb_gt w v hd i),hb i⟩) hs.1
    rw [hs.2.1,hs.2.2] at hr
    exact hr
  obtain ⟨d,hd',hok,hu⟩ := (hd.and he).exists
  exact ⟨hok,fun i => ⟨ge_of_tendsto (perturb_lim w v i) (he.mono fun _ h => (h.2 i).1),
    (perturb_gt w v hd' i).trans_le (hu i).2⟩⟩

variable {n : ℕ} {s g : Finset (Fin n)} {P : Promise n} {a : ℝ}

def coord (s g : Finset (Fin n)) (a : ℝ) (r : Rank n) (i : ↥g) : ℝ :=
  (gap s i r : ℝ) - a

def index (g : Finset (Fin n)) (r : Rank n) (i : ↥g) : ℕ := (r i).val

theorem compile_test (hs : Known P s) (hg : Disjoint s g) (a : ℝ) (u : Test ↥g) :
    ∃ q : Bool ⊕ Pair n, ∀ r, P r → Sum.elim id (answer r) q =
      rankedAnswer (coord s g a r) (index g r) u := by
  cases u with
  | cmp i j hij =>
    exact ⟨.inr ⟨i,j,fun e => hij (Subtype.ext e)⟩,fun _ _ => rfl⟩
  | cut i t =>
    have hi : i.val ∉ s := fun hi => Finset.disjoint_left.mp hg hi i.property
    obtain ⟨q,hq⟩ := compile_cut hs hi (t+a)
    refine ⟨q,fun r hr => ?_⟩
    rw [hq r hr,rankedAnswer,coord,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,
      sub_lt_iff_lt_add]

/-- One discrete call is a tree on pairs of distinct original labels. -/
theorem ContinuousRound.simulate {cap : ℝ} (hc : ContinuousRound c θ cap) (hs : Known P s)
    (hg : Disjoint s g) (hL : c.minLength ≤ L) (hB : 0 < B) (hB' : B ≤ 1) (hh : B ≤ cap)
    (hsize : 1 / (c.rate * B)^c.p ≤ (g.card : ℝ))
    (win : ∀ r, P r → ∀ i ∈ g, a ≤ (gap s i r : ℝ) ∧ (gap s i r : ℝ) < a + L) :
    ∃ t : Tree (Pair n) (↥g → Ticket),
      ∀ r, P r → ValidRound c θ L B (t.run (answer r)) (t.depth (answer r)) ∧
        ∀ i : ↥g, let z := t.run (answer r) i; 
                   a + z.lo ≤ (gap s i r : ℝ) ∧ (gap s i r : ℝ) < a + z.lo + z.len := by
  obtain ⟨t,ht⟩ := hc ↥g L B hL hB hB' hh (by simpa only [Fintype.card_coe] using hsize)
  choose q hq using compile_test hs hg a
  refine ⟨t.compile q,fun r hr => ?_⟩
  have hv : Function.Injective (index g r) := fun _ _ e =>
    Subtype.ext (r.injective (Fin.ext e))
  have hm : ∀ i j, index g r i < index g r j → coord s g a r i ≤ coord s g a r j := by
    intro i j h
    have h' : r (i : Fin n) < r (j : Fin n) := h
    exact sub_le_sub (Nat.cast_le.mpr (gap_mono s h'.le)) (le_refl a)
  have hw : ∀ i, 0 ≤ coord s g a r i ∧ coord s g a r i < L := by
    intro i
    obtain ⟨h₁,h₂⟩ := win r hr i i.property
    unfold coord
    constructor <;> linarith
  obtain ⟨⟨hvalid,hcost⟩,hcoord⟩ := strict_to_ranked ht hv hm hw
  obtain ⟨he,hd⟩ := Tree.compile_spec q (answer r) _ (fun u => hq u r hr) t
  rw [he]
  refine ⟨⟨hvalid, (add_le_add_left (Nat.cast_le.mpr hd) _).trans hcost⟩, fun i => ?_⟩
  obtain ⟨hl,hu⟩ := hcoord i
  unfold coord at hl hu ⊢
  dsimp only
  constructor <;> linarith

end
end Sorting
