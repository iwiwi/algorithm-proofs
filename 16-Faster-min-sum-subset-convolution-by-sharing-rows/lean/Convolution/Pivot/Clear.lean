module

public import Convolution.Pivot.Rows

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Execute one clearing pass over the echelon rows and one
conditional halving, with the costs of all coefficient scans. -/

namespace MSSC.Pivot

theorem price_drop (b : Basis) (i j : Nat) :
    price (b.drop i) j ≤ price b j := by
  unfold price
  have h := mass_append (b.take i) (b.drop i) (fun a => (a.2 j).natAbs)
  rw [List.take_append_drop] at h
  omega

theorem cap {m : Nat} {b : Basis} {v : Vec}
    (hb : Good m b) (hv : bounded m (limit b.length) v) (j : Nat) :
    bounded m (2*limit m) (clear v (b.drop j)) := by
  intro i hi
  apply Nat.le_trans (clear_bound ..)
  rw [Nat.two_mul]
  exact Nat.add_le_add (Nat.le_trans (hv i hi) (limit_mono hb.length))
    (Nat.le_trans (price_drop ..)
      (Nat.le_trans (Nat.le_add_left ..) (Nat.le_trans (hb.total_size hi) (limit_mono hb.length))))

variable {I A : Type} [Model A] {n m : I → Nat} {x : I → A} {v : I → Vec} {b : I → Basis}

def clearing (hm : Poly n m) (hb : Known n x (fun i => keys (m i) (b i)))
    (ok : ∀ i, Good (m i) (b i)) (hv : Known n x (fun i => row (m i) (v i)))
    (bound : ∀ i, bounded (m i) (limit (b i).length) (v i)) :
    Known n x (fun i => row (m i) (clear (v i) (b i))) := by
  let s i y := row (m i) (clear (v i) y)
  have p : Poly (fun q : visits b => n q.1) (fun q => m q.1) := hm.reindex Sigma.fst
  let high := (Small.const (2:Nat)).mul (small_limit hm)
  have r : ∀ i, bounded (m i) (2*limit (m i)) (clear (v i) (b i)) := by
    intro i
    simpa using cap (ok i) (bound i) 0
  apply Fast.see _ (small_row hm high r)
  apply walk b (fun i => keyRow (m i)) s hb
    ((Known.nat x 0).pair (.nil _)) hv.fast
  let X (q : visits b) := (x q.1,keyRow (m q.1) (here q),s q.1 (later q))
  let N (q : visits b) := n q.1
  have a := Fast.id (n:=N) X
  have g := a.snd.fst
  have hk : ∀ q : visits b, (here q).1 < m q.1 :=
    fun q => (ok q.1).positions _ (at_item q)
  have hp := g.fst.nat (p.mono fun q => Nat.le_of_lt (hk q))
  have ht := g.snd.see (small_row p (small_limit p)
    (v:=fun q : visits b => (here q).2) fun q => (ok q.1).entries _ (at_item q))
  have hu := a.snd.snd.see (small_row p (high.reindex Sigma.fst)
    (v:=fun q : visits b => clear (v q.1) (later q)) fun q => cap (ok q.1) (bound q.1) ((b q.1).length-q.2.val))
  exact (reduced p hu hp hk ht).fast

def advances (hm : Param n x m) (hb : Known n x (fun i => keys (m i) (b i)))
    (ok : ∀ i, Good (m i) (b i)) (hv : Known n x (fun i => row (m i) (v i)))
    (bound : ∀ i, bounded (m i) (limit (b i).length) (v i)) :
    Fast n x (fun i => row (m i) (next (m i) (b i) (v i))) := by
  have hu := clearing hm.poly hb ok hv bound
  have hc := slots hm hu
  apply (hc.fast.empty.choose (halved hu).fast hv.fast).change
  intro i
  simp only [next]
  split <;> rfl

end MSSC.Pivot
