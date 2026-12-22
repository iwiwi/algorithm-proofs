module
public import Reach.DepthDirection

@[expose] public section

/-! For a planar graph the input to the sparse parity routine is always satisfiable. Different components may use unrelated starting corners. -/
namespace Reach.DF
open Wagner Flux Tape Alg
variable {A : State} {E L : Wave.Arcs} {r s x y z u v w n : Nat}
  {X V : Type} {a b c : Branch A E} {e f : Back A E}

def reads (A : State) (E : Wave.Arcs) (r : Nat) (k : Rank) (s : Back A E → Bool) :=
  ∀ e, inRoot r e → s e = direction k e

namespace Tour
variable {k : Rank} {s : Back A E → Bool}
variable (t : Tour A E r k)
include t

theorem forced_sign (p : Clears A E r k) (w : reads A E r k s)
    (q : armIn r a) (m : t.g.family.rivals a b)
    (j : LR.Dominates height (t.g.family.ret a) (t.g.family.ret b) e) :
    s e = true ↔ position k a < position k b := by
  obtain ⟨⟨l,u⟩,f,⟨y,_⟩,v⟩ := j
  have d : src a = src b := m.1
  have x := t.under q l
  have z := t.under (a:=b) (by change anc A r (src b); rw [←d]; exact q) y
  have c := t.g.ancestor y
  change anc A (src b) (tail f) at c
  rw [←d] at c
  rw [w _ x,t.compare_signs p x z (t.g.ancestor l) c u v]
  exact ⟨t.sibling_order x z l y d m.2,t.earlier x z l y d⟩

theorem local_rule (p : Clears A E r k) (w : reads A E r k s)
    (q : armIn r a) (m : t.g.family.rivals a b) :
    LR.PairRule height s (t.g.family.ret a) (t.g.family.ret b) := by
  have d : src a = src b := m.1
  have u : armIn r b := by unfold armIn; rw [←d]; exact q
  apply LR.Request.rule (l:=decide (position k a < position k b))
  have h := mt (t.arm_inj q u) m.2
  constructor
  · intro e y
    apply Bool.eq_iff_iff.mpr
    rw [t.forced_sign p w q m y,decide_eq_true_eq]
  intro e y
  apply Bool.eq_iff_iff.mpr
  rw [t.forced_sign p w u m.symm y]
  simp; omega

end Tour

namespace View
variable (g : View A E)
include g

theorem realized (p : allowed (plain E)) :
    ∃ K : Nat → Rank, ∀ r, Root A r → (∃ x, endAt (localG A E r) x) →
      Tour A E r (K r) ∧ Clears A E r (K r) := by
  apply Classical.axiomOfChoice (β:=fun _ : Nat => Rank) (r:=fun r k => Root A r → (∃ x, endAt (localG A E r) x) → Tour A E r k ∧ Clears A E r k)
  intro r
  by_cases t : Root A r ∧ ∃ x, endAt (localG A E r) x
  · obtain ⟨k,w,l⟩ := g.open_feasible p t.1 t.2
    exact ⟨k,fun h _ => ⟨⟨w,g,h⟩,l⟩⟩
  exact ⟨fun _ _ => 0,fun h m => False.elim (t ⟨h,m⟩)⟩

theorem admits (p : allowed (plain E)) : ∃ s, g.family.Admits s := by
  classical
  obtain ⟨K,h⟩ := g.realized p
  let s := fun e : Back A E => decide (∃ r, Root A r ∧ inRoot r e ∧ direction (K r) e = true)
  have u (r) (m : Root A r) : reads A E r (K r) s := by
    intro e q
    apply Bool.eq_iff_iff.mpr
    simp only [s,decide_eq_true_eq]
    exact ⟨fun ⟨w,b,d,t⟩ => by rw [g.unique_root m b q d]; exact t,fun t => ⟨r,m,q,t⟩⟩
  refine ⟨s,?_⟩
  intro a b w
  obtain ⟨r,m,d⟩ := g.root_at (g.from_arm a)
  have k := g.arm_local m (a:=a) d
  obtain ⟨t,y⟩ := h r m ⟨_,_,k⟩
  exact t.local_rule y (u r m) d w

theorem solved (p : allowed (plain E)) : g.family.Good g.layout.signs :=
  g.layout.good (g.admits p)

theorem sorted (p : allowed (plain E)) (j : g.family.rivals a b)
    (h : LR.Le (g.layout.weight a) (g.layout.weight b))
    (u : g.family.ret a e) (v : g.family.ret b f) :
    LR.Comes height g.layout.signs e f :=
  g.layout.ordered (g.admits p) j h u v

end View

end Reach.DF
