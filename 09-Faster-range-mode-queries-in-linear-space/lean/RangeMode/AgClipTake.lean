module

public import RangeMode.AgClipGoal

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe Meet Thin

variable {I : Type} {e : Env I} {a : I → Band.Params} {p : I → Clip.Tile}
  {l : I → Items} {j k s x n b c z : I → Nat} {S : I → Deep.Mask} {d : Nat}

theorem Scans.list (h : Scans e a n S d) (hn : Know e n) (z : I → Nat) :
    Produces e (fun i => (List.range (n i)).filter (S i))
      (fun i => steps (n i) ((a i).Z^d)) z := by
  refine (Produces.masked (S:=S) (v:=fun _ => id) hn
    ⟨fun hf hj hi => (h.test hf hj hi).bit⟩ ⟨fun _ hj _ => hj.eval _⟩).congr ?_
  intro i; simp

theorem LocalClip.keep (h : LocalClip e a p s) (v : ItemData e a l)
    (hc : Know e c) (hi : ∀ i, c i<(p i).box.codes) (hx : Know e x) :
    Test e (fun i => ((p i).map (l i) (s i)).live (x i) &&
      decide (((p i).map (l i) (s i)).value (x i) ∈ (p i).box.keys (c i)))
      (fun i => (a i).Z^11) := by
  apply (h.live v hx).and
  apply (h.goal v hx).letVal
  intro g hf hy
  exact ((h.pull hf).member hy (hc.pull hf) (fun _ => hi _)).raiseZ (by decide)

theorem LocalClip.nZ (h : LocalClip e a p s) (i : I) :
    (p i).box.p.n≤(a i).Z := Nat.le_trans (p i).roomN (Nat.le_of_eq (h.zeq i))

theorem LocalClip.point (h : LocalClip e a p s) (hj : Know e j) (hu : ∀ i, j i<(a i).Z^18)
    (hk : Know e k) (hl : ∀ i, k i<(p i).box.p.n) :
    Know e (fun i => j i*(p i).box.p.n+k i) := by
  have hw i := Nat.le_trans (Zpower_le (a i) (Nat.le_of_lt (hu i))
    (Nat.le_trans (h.nZ i) (oneZ _))) (powerN _ (by decide))
  exact (hj.mul h.before.n (h.nat hw)).add hk (h.broad (fun i => by
    have := hw i; have := Nat.lt_of_lt_of_le (hl i) (h.before.small i); omega))

theorem LocalClip.take (h : LocalClip e a p s) (v : ItemData e a l)
    (hj : Know e j) (hu : ∀ i, j i<(a i).Z^18)
    (hc : Know e c) (hi : ∀ i, c i<(p i).box.codes) :
    Produces e (fun i => ((p i).map (l i) (s i)).take (j i) (c i))
      (fun i => (a i).Z^13) z := by
  have hm : Scans e a (fun i => (p i).box.p.n)
      (fun i k =>
        let x := j i*(p i).box.p.n+k
        ((p i).map (l i) (s i)).live x &&
        decide (((p i).map (l i) (s i)).value x ∈ (p i).box.keys (c i))) 11 := by
    constructor
    intro J g f k hf hk hl
    exact (h.pull hf).keep (v.pull hf) (hc.pull hf) (fun _ => hi _)
      ((h.pull hf).point (hj.pull hf) (fun _ => hu _) hk hl)
  exact (hm.list h.before.n _).mono (fun i => LocalStep _ (h.nZ i))

theorem take_bound (p : Clip.Tile) (l : Items) (s j c : Nat) :
    ((p.map l s).take j c).length≤p.box.p.n := row_short ..

def clipMixed (p : Clip.Tile) (l : Items) (s j b c : Nat) :=
  p.box.p.read b ++ (p.map l s).take j c

theorem mixed_bound (p : Clip.Tile) (l : Items) (s j c : Nat) {b : Nat} (hb : b<p.box.p.size) :
    (clipMixed p l s j b c).length≤p.box.p.n+p.box.p.a := by
  rw [clipMixed,List.length_append,Sift.Format.read_len,Nat.add_comm]
  exact Nat.add_le_add (take_bound ..) (Sift.Format.len_le hb)

theorem LocalClip.mix (h : LocalClip e a p s) (v : ItemData e a l)
    (hj : Know e j) (hu : ∀ i, j i<(a i).Z^18)
    (hb : Know e b) (hw : ∀ i, b i<(p i).box.p.size)
    (hc : Know e c) (hi : ∀ i, c i<(p i).box.codes) :
    Produces e (fun i => clipMixed (p i) (l i) (s i) (j i) (b i) (c i))
      (fun i => (a i).Z^13) z :=
  ((h.before.read hb hw z).append (h.take v hj hu hc hi)).atTime 2
    (fun i => by have := (a i).power (by decide : 5≤13); omega)

end RangeMode.AG
