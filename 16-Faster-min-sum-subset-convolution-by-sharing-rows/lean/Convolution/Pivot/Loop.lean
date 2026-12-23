module

public import Convolution.Pivot.Stable

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Realize the iteration and insertion on ordinary lists. -/

namespace MSSC.Pivot

variable {I A U : Type} [Model A] [Model U] {n m : I → Nat} {x : I → A}
    {v : I → Vec} {b : I → Basis}

def passes (h : Param n x m) : Param n x (fun i => rounds (m i)) :=
  ⟨((((Known.nat _ 2).mul h.known).add (.nat _ 5)).mul (h.known.add (.nat _ 1))).fast,
    (((Poly.const 2).mul h.poly).add (.const 5)).mul (h.poly.add (.const 1))⟩

def outcome (hm : Param n x m) (hb : Known n x (fun i => keys (m i) (b i)))
    (ok : ∀ i, Good (m i) (b i)) (hv : Known n x (fun i => row (m i) (v i)))
    (bound : ∀ i, bounded (m i) 8 (v i)) :
    Known n x (fun i => row (m i) (last (m i) (b i) (v i))) := by
  let t i := rounds (m i)
  let s i j := snapshot (m i) (b i) (v i) j
  have r := passes hm
  have a : Small n (fun i => limit (b i).length) :=
    (small_limit hm.poly).le (fun i => limit_mono (ok i).length)
  have w (i : I) (j : Nat) := point_bound (ok i) (bound i) j
  have hs : Fast n x (fun i => s i (t i)) := by
    apply Fast.iterate s r.fast r.poly ((Known.bool _ false).pair hv.fast)
    let y (p : Tick t) := (x p.1,p.2.val,s p.1 p.2.val)
    let N (p : Tick t) := n p.1
    have d : Param N y (fun p => m p.1) :=
      ⟨hm.fast.tick t s,hm.poly.reindex Sigma.fst⟩
    have state := (Fast.id (n:=N) y).snd.snd
    have g := state.snd.see
      (small_row d.poly (a.reindex Sigma.fst) (fun p => w p.1 p.2.val))
    have u := advances d (hb.tick t s) (fun p => ok p.1) g (fun p => w p.1 p.2.val)
    let nextRow (p : Tick t) := row (m p.1) (point (m p.1) (b p.1) (v p.1) (p.2.val+1))
    have f := (Fast.id (n:=N) (fun p => (y p,nextRow p))).snd.see
      (small_row d.poly (a.reindex Sigma.fst) (fun p => w p.1 (p.2.val+1)))
    have c := u.withEnv.feed ((f.eq (g.attach nextRow)).pair f.fast)
    exact (state.fst.choose state c).change fun p => snapshot_step (ok p.1) _ _
  apply clearing hm.poly hb ok _ (fun i => w i (t i))
  exact hs.snd.see (small_row hm.poly a (fun i => w i (t i)))

def pack (m : Nat) (s : Choice U) := (keys m s.1, s.2)

def extend {s : I → Choice U} {a : I → U} {f : I → U → Vec}
    (hm : Param n x m) (hs : Fast n x (fun i => pack (m i) (s i)))
    (ok : ∀ i, Good (m i) (s i).1) (ha : Fast n x a)
    (hv : Known n x (fun i => row (m i) (f i (a i))))
    (bound : ∀ i, bounded (m i) 8 (f i (a i))) :
    Fast n x (fun i => pack (m i) (insert (m i) (f i) (a i) (s i))) := by
  have b := hs.fst.see (small_keys hm.poly ok)
  have w := outcome hm b ok hv bound
  let l i := row (m i) (last (m i) (s i).1 (f i (a i)))
  have h := (Fast.id (n:=n) (fun i => (x i,l i))).snd.see w.small
  have g := slots (hm.attach l) h
  have t := ((g.head (.nat _ 0)).fast.pair h.fast).cons (hs.fst.attach l)
  have add := t.pair ((ha.attach l).cons (hs.snd.attach l))
  apply (w.fast.withEnv.feed (g.fast.empty.choose (hs.attach l) add)).change
  intro i
  simp only [insert]
  split <;> rfl

end MSSC.Pivot
