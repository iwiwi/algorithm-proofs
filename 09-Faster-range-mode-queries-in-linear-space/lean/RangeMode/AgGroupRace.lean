module

public import RangeMode.AgAtlasStats

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe
variable {I J : Type} {e : Env I} {g : Env J} {f : J → I} {n t l u b : I → Nat}
  {v : I → Tape} {w : I → Nat → Work Nat}

theorem in_total {n i : Nat} (hi : i<n) (v : Tape) : v i≤total n v := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total]
    by_cases h : i=n
    · subst i; omega
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem race_one {n j : Nat} (v : Tape) (w : Nat → Work Nat) (hj : j<n) :
    (w j).time≤(Meet.race v w n).time :=
  Nat.le_trans (in_total hj (fun i => (w i).time)) (Nat.le_add_left _ _)

theorem Scratch.race (h : Scratch e l u) (hn : Know (e.showing l) n)
    (hp : ∀ i, 0<n i) (hv : Instant (e.showing l) v)
    (ht : ∀ i, (Meet.race (v i) (w i) (n i)).time ≤ u i)
    (each : ∀ {J : Type} {g : Env J} {f : J → I} {j : J → Nat},
      Refines e g f → Know (g.showing (fun i => l (f i))) j → (∀ i, j i<n (f i)) →
      (∀ i, (w (f i) (j i)).time ≤ u (f i)) →
      Eval g (fun i => (w (f i) (j i)).val) (fun i => t (f i)+(w (f i) (j i)).time)) :
    Eval e (fun i => (Meet.race (v i) (w i) (n i)).val)
      (fun i => n i*t i+(Meet.race (v i) (w i) (n i)).time) := by
  have hh : Each e n (fun i j => (w i j).val) (fun i j => t i+(w i j).time) := by
    refine ⟨?_⟩
    intro J g f j hf hj hi
    apply (hj.eval _).pin (fun i => l (f i))
    intro k hk hc
    exact each (hf.trans hk) hc hi (fun i =>
      Nat.le_trans (race_one _ _ (hi i)) (ht (f i)))
  apply (hh.select h.room (hn.pull h.freeze) hp (hv.pull h.freeze)).mono
  intro i
  rw [total_add,total_const]
  dsimp [Meet.race]; omega

structure BundleStats (e : Env I) (p : I → Meet.Bundle) : Prop where
  stats : AtlasStats e (fun i => (p i).toAtlas)
  groups : Know e (fun i => (p i).groups)

variable {p : I → Meet.Bundle} {s : I → Nat} {a c : I → Mem}
  {x y : I → Meet.Lists}

theorem BundleStats.pull (h : BundleStats e p) (hf : Refines e g f) :
    BundleStats g (fun i => p (f i)) := ⟨h.stats.pull hf,h.groups.pull hf⟩

theorem BundleStats.size (h : BundleStats e p) :
    Addr e (fun i => (p i).size) := h.groups.addr.mul h.stats.words h.stats.room

theorem BundleStats.run (h : BundleStats (e.showing l) p) (ha : Reader (e.showing l) a)
    (hc : Reader (e.showing l) c) (hv : Instant (e.showing l) v) (hs : Know (e.showing l) s)
    (hd : Scratch e l u) (hl : ∀ i, 0<l i)
    (ht : ∀ i, ((p i).run (a i) (c i) (s i) (v i)).time ≤ u i)
    (hx : ∀ i, Agrees (p i).size (a i) ((p i).record (x i)))
    (hy : ∀ i, Agrees (p i).size (c i) ((p i).record (y i)))
    (sx : ∀ i j, j<(p i).groups → (p i).small (x i j))
    (sy : ∀ i j, j<(p i).groups → (p i).small (y i j))
    (hh : ∀ i, s i<(p i).seeds) :
    Eval e (fun i => ((p i).run (a i) (c i) (s i) (v i)).val)
      (fun i => (p i).B + ((p i).run (a i) (c i) (s i) (v i)).time) := by
  apply Eval.mono (hd.race (w:=fun i => (p i).one (a i) (c i) (s i) (v i))
    (t:=fun i => (p i).t) h.groups (fun i => (p i).gp) hv ht ?_)
  · intro i; rw [(p i).count]; exact Nat.le_refl _
  intro J g f j hf hj hi hw
  have hm := hd.short hf
  have he := h.stats.pull hm
  have hz := hj.addr.mul he.words he.room
  exact he.query ((ha.pull hm).move hz) ((hc.pull hm).move hz) (hv.pull hm)
    (hs.pull hm) (hd.pull hf) (fun _ => hl _) hw (fun i => pack_at (hx _) (hi i))
    (fun i => pack_at (hy _) (hi i)) (fun i => sx _ _ (hi i)) (fun i => sy _ _ (hi i))
    (fun _ => hh _)

end RangeMode.AG
