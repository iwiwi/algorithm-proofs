module

public import RangeMode.AgPassRate

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Sift (Pass Circuit Inputs Wires)
open Thin Probe
variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {p : I → Circuit} {m : I → Wires} {w : I → Rows} {x : I → Inputs}
  {t j d : I → Nat}

structure Sifter (e : Env I) (p : I → Circuit) (m : I → Wires) : Prop where
  room : Room e
  depth : Know e (fun i => (p i).depth)
  fit : Word e (fun i => (p i).depth+1)
  last : Reader e (fun i => (m i).last)
  size : Know e (fun i => ((p i).shape (p i).depth).a)
  width : Know e (fun i => ((p i).shape (p i).depth).n)
  dim : Word e (fun i => (p i).U)
  rows : ∀ {J : Type} {g : Env J} {f : J → I} {j : J → Nat},
    Refines e g f → Know g j → (∀ i, j i≤(p (f i)).depth) →
    Know g (fun i => (p (f i)).n (j i)) ∧ Word g (fun i => (p (f i)).n (j i))
  step : ∀ {J : Type} {g : Env J} {f : J → I} {j : J → Nat},
    Refines e g f → Know g j → (∀ i, j i<(p (f i)).depth) →
    Link g (fun i => (p (f i)).z (j i)) (fun i => (m (f i)).tab (j i))
      (fun i => (m (f i)).left (j i)) (fun i => (m (f i)).right (j i))

theorem Sifter.pull (h : Sifter e p m) (hf : Refines e g f) :
    Sifter g (fun i => p (f i)) (fun i => m (f i)) :=
  ⟨h.room.pull hf,h.depth.pull hf,fun i => by rw [hf.same]; exact h.fit _,
    h.last.pull hf,h.size.pull hf,h.width.pull hf,fun i => by rw [hf.same]; exact h.dim _,
    fun hg => h.rows (hf.trans hg),fun hg => h.step (hf.trans hg)⟩

def Supply (p : Circuit) (m : Wires) (w : Rows) : Prop :=
  ∃ x, p.Ready m x ∧ Sift.Fits (p.shape 0) (p.n 0) x.S w

theorem Supply.inRange {p : Circuit} {m : Wires} {w : Rows} {j : Nat}
    (h : Supply p m w) (hj : j<p.depth) :
    ∀ i, i<2*p.n (j+1) → ∀ c ∈ (p.exec m w j).val i, c<(p.z j).p.size := by
  obtain ⟨x,hx,hw⟩ := h
  rw [p.before j hj,←p.step j hj]
  exact fun i hi => (Circuit.exec_ok hx hw (Nat.le_of_lt hj) i hi).1

theorem Sifter.more (h : Sifter e p m)
    (hr : ∀ i, Supply (p i) (m i) (w i)) (hj : Know e j) (hi : ∀ i, j i<(p i).depth)
    (hv : Stored e d (fun i => logRows (p i) (m i) (w i) (j i))) (t : I → Nat) :
    Emit e (fun i => logRows (p i) (m i) (w i) (j i+1))
      (fun i => passRate (p i) (m i) (w i) (t i) (j i+1)) := by
  have k := hj.add h.room.one (h.fit.le (fun i => Nat.le_succ_of_le (hi i)))
  have hh := h.step (Refines.refl _) hj hi
  have hn := (h.rows (Refines.refl _) k hi).1
  have hw := (h.rows (Refines.refl _) hj (fun i => Nat.le_of_lt (hi i))).2
  have hy : (fun i => (p i).n (j i)) = (fun i => 2*(p i).n (j i+1)) :=
    funext (fun i => (p i).step _ (hi i))
  have hs : Shelf e (fun i => (p i).n (j i))
      (fun i => ((p i).exec (m i) (w i) (j i)).val) := Stored.shelf hv
  change Word e (fun i => (p i).n (j i)) at hw
  rw [hy] at hw hs
  exact hh.advance hn hw hs (fun i => (hr i).inRange (hi i))

theorem Emit.same {v v' : I → List Nat} {s : I → Nat} (h : Emit e v t)
    (hv : ∀ i, v i=v' i) (ht : ∀ i, t i=s i) : Emit e v' s :=
  (h.congr hv).mono (fun i => Nat.le_of_eq (ht i))

theorem Emit.recur {n : I → Nat} {v : I → Rows} {s : I → Tape}
    (hr : Room e) (hn : Know e (fun i => n i+1))
    (hz : Emit e (fun i => v i 0) (fun i => s i 0))
    (next : ∀ {J : Type} {g : Env J} {f : J → I} {j d : J → Nat},
      Refines e g f → Know g j → (∀ i, j i<n (f i)) →
      Stored g d (fun i => v (f i) (j i)) →
      Emit g (fun i => v (f i) (j i+1)) (fun i => s (f i) (j i+1))) :
    Emit e (fun i => bundle (n i+1) (v i))
      (fun i => n i+1+total (n i+1) (s i)) := by
  apply Emit.array hn
  intro J g f j b hf hj hi hp
  apply Emit.casesLE hj (Know.zero _)
  · apply (hz.pull (hf.trans (g.on_refines _))).same
    · intro i; rw [show j i.val=0 by have := i.property; omega]
    intro i; rw [show j i.val=0 by have := i.property; omega]
  let G := g.cut (fun i => 0<j i)
  have hg := g.on_refines (Subtype.val : Subtype (fun i => 0<j i) → J)
  have he := hf.trans hg
  have hk : Know G (fun i => j i.val-1) := (hj.sub (hr.pull hf).one).pull hg
  obtain ⟨d,hd⟩ := (hp.pull hg).row (fun i => Nat.le_of_lt (hi i.val)) hk
    (fun i => by have := i.property; omega)
  have hs := next he hk (fun i => by
    change j i.val-1<n (f i.val); have := hi i.val; have := i.property; omega) hd
  apply hs.same
  · intro i; rw [show j i.val-1+1=j i.val by have := i.property; omega]
  intro i; rw [show j i.val-1+1=j i.val by have := i.property; omega]

theorem Sifter.record (h : Sifter e p m)
    (hr : ∀ i, Supply (p i) (m i) (w i))
    (hv : Emit e (fun i => bundle ((p i).n 0) (w i)) t) :
    Emit e (fun i => logData (p i) (m i) (w i))
      (fun i => logRate (p i) (m i) (w i) (t i)) := by
  have hn := h.depth.add h.room.one h.fit
  exact Emit.recur (n:=fun i => (p i).depth) (v:=fun i => logRows (p i) (m i) (w i))
    (s:=fun i => passRate (p i) (m i) (w i) (t i)) h.room hn hv
    (fun {_} {_} {f} {_} {_} hf hj hi hd => (h.pull hf).more (w:=fun i => w (f i))
      (fun _ => hr _) hj hi hd (fun i => t (f i)))

end RangeMode.AG
