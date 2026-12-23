module
public import Two.Listing.RopeData

@[expose] public section

variable {δ : Nat}
namespace Two.Label.Rope

open Machine Cell

variable {I : Type} {D : Context I} {a b : I → Rope}

theorem small_side (d : Bool) (h : Poly D (fun i => (a i).rank))
    (v : ∀ i, (a i).Level) (p : ∀ i, 0 < (a i).rank) :
    Poly D (fun i => (other d (a i)).rank) ∧ Poly D (fun i => (edge d (a i)).rank) := by
  constructor
  · apply h.mono
    intro i
    have e := Good.children (v i) (p i)
    cases d <;> simp only [other,Bool.false_eq_true,ite_false,ite_true] <;> omega
  · apply h.mono
    intro i
    have := (Good.edge_part (v i) (p i) d).2
    omega

/-- Rebuild a parent on returning from the spine. Only a bounded
number of new records is made at any level. -/
def repair (d : Bool) (x : Fast δ D (fun i => (a i).bytes)) (y : Fast δ D (fun i => (b i).bytes))
    (p : Poly D (fun i => (a i).rank)) (q : Poly D (fun i => (b i).rank))
    (lv : ∀ i, (a i).Level) (bv : ∀ i, (b i).Level)
    (pos : ∀ i, 0 < (a i).rank) : Fast δ D (fun i => (restore d (a i) (b i)).bytes) := by
  have t := outer d x pos
  have s := (small_side d p lv pos).1
  have j := wideTest x pos
  apply ((level y q).eqNat (level x p)).choose
  · intro J E f r e
    have u : ∀ i, 0 < (b (f i)).rank := fun i => by rw [e]; exact pos _
    have v := fun i => pos (f i)
    apply (j.atCtx r).choose
    · intro K F g h w
      have k := r.comp h
      have m := middle (x.atCtx k) (fun i => v (g i)) w
      have ms : Poly F (fun i => (a (f (g i))).mid.rank) := by
        apply (p.atCtx k).mono
        intro i
        have := (Good.children (lv (f (g i))) (v (g i))).2.2 (w i)
        omega
      have z := twoD d (t.atCtx k) m (s.atCtx k) ms
      have zs : Poly F (fun i => (pairD d (other d (a (f (g i)))) (a (f (g i))).mid).rank) := by
        apply (((s.atCtx k).add ms).add (.const F 1)).mono
        intro i
        cases d <;> simp only [pairD,Bool.false_eq_true,ite_false,ite_true,rank] <;> omega
      exact (twoD d z (y.atCtx k) zs (q.atCtx k)).eq fun i => by
        rw [restore,ite_eq_left (e _),ite_eq_left (w i)]
    intro K F g h w
    have k := r.comp h
    have l := outer d (y.atCtx k) (fun i => u (g i))
    have b := spine d (y.atCtx k) (fun i => u (g i))
    have z := (small_side d (q.atCtx k) (fun _ => bv _) (fun i => u (g i))).2
    exact (threeD d (t.atCtx k) l b (s.atCtx k) z).eq fun i => by
      rw [restore,ite_eq_left (e _),ite_eq_right (w i)]
  intro J E f r e
  apply (j.atCtx r).choose
  · intro K F g h w
    have k := r.comp h
    have m := middle (x.atCtx k) (fun _ => pos _) w
    exact (threeD d (t.atCtx k) m (y.atCtx k) (s.atCtx k) (q.atCtx k)).eq fun i => by
      rw [restore,ite_eq_right (e _),ite_eq_left (w i)]
  intro K F g h w
  have k := r.comp h
  exact (twoD d (t.atCtx k) (y.atCtx k) (s.atCtx k) (q.atCtx k)).eq fun i => by
    rw [restore,ite_eq_right (e _),ite_eq_right (w i)]

end Two.Label.Rope
