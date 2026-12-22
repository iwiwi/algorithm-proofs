module

public import RangeMode.AgClipQuery

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin
variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {p : I → Clip.Index} {j k s n l : I → Nat}
  {a b v : I → Mem} {y : I → Tape} {L R F : I → Meet.Items}

structure ClipIndex (e : Env I) (p : I → Clip.Index) : Prop where
  stats : AtlasStats e (fun i => (p i).toAtlas)
  d : Know e (fun i => (p i).d)

theorem ClipIndex.pull (h : ClipIndex e p) (hf : Refines e g f) :
    ClipIndex g (fun i => p (f i)) := ⟨h.stats.pull hf,h.d.pull hf⟩

theorem ClipIndex.tile (h : ClipIndex e p) (hj : Know e j) (hk : Know e k) :
    ClipStats e (fun i => (p i).tile (j i) (k i)) := ⟨h.stats.index hj,h.stats.index hk,h.d⟩

theorem ClipIndex.entry (h : ClipIndex e p) : Addr e (fun i => (p i).entry) :=
  h.stats.Z.addr.powNat h.stats.room 18

theorem ClipIndex.family (h : ClipIndex e p) : Addr e (fun i => (p i).family) :=
  h.stats.seeds.mul h.entry h.stats.room

theorem ClipIndex.line (h : ClipIndex e p) : Addr e (fun i => (p i).line) :=
  h.stats.rad.mul h.family h.stats.room

theorem ClipIndex.cells (h : ClipIndex e p) : Addr e (fun i => Jump.cells (p i).t) :=
  h.stats.Z.capProduct h.stats.t h.stats.room

theorem ClipIndex.store (h : ClipIndex e p) : Addr e (fun i => (p i).store) :=
  h.stats.words.add (h.cells.add (h.stats.rad.mul h.line h.stats.room)
    h.stats.room) h.stats.room

theorem ClipIndex.lookup (h : ClipIndex e p) (ha : Reader e a) (hj : Know e j)
    (hk : Know e k) (hs : Know e s) :
    Reader e (fun i => (p i).lookup (a i) (j i) (k i) (s i)) := by
  have he := h.stats.room
  exact ((((ha.move h.stats.words).move h.cells).move (hj.addr.mul h.line he)).move
    (hk.addr.mul h.family he)).move (hs.addr.mul h.entry he)

theorem ClipIndex.run (h : ClipIndex (e.showing l) p)
    (ha : Reader (e.showing l) a) (hb : Reader (e.showing l) b)
    (hv : Reader (e.showing l) v) (hs : Know (e.showing l) s)
    (hy : Instant (e.showing l) y) (hd : Scratch e l n) (hl : ∀ i, 0<l i)
    (ht : ∀ i, ((p i).run (a i) (b i) (v i) (s i) (y i)).time ≤ n i)
    (hx : ∀ i, Agrees (p i).store (a i) ((p i).fill (L i)))
    (hz : ∀ i, Agrees (p i).store (b i) ((p i).fill (R i)))
    (hw : ∀ i, Agrees ((p i).short (F i) (s i)) (v i) ((p i).compact (F i) (s i)))
    (sx : ∀ i, (p i).small (L i)) (sz : ∀ i, (p i).small (R i))
    (sw : ∀ i, (p i).small (F i)) (hh : ∀ i, s i<(p i).seeds) :
    Eval e (fun i => ((p i).run (a i) (b i) (v i) (s i) (y i)).val)
      (fun i => (p i).t + ((p i).run (a i) (b i) (v i) (s i) (y i)).time) := by
  have hj := ha.selectE hb
  have hk := hv.nat (Know.zero _)
  have hm := (h.tile hj hk).query (x:=L) (y:=R) (z:=F) (s:=s)
    (h.stats.atSeed ha hj hs) (h.stats.atSeed hb hj hs) (h.lookup ha hj hk hs)
    (hv.view h.stats.room.one) (ha.move h.stats.words)
    hy hd hl (fun i => Nat.le_trans (Nat.le_add_left _ 256) (ht i))
  apply Eval.mono (hm ?_) (fun i => Nat.add_le_add_left (Nat.le_add_left _ 256) _)
  intro i
  have he : Meet.Atlas.selectE (a i) (b i) =
      max ((p i).e (L i).n) ((p i).e (R i).n) := by
    rw [Meet.Atlas.selectE,left_part (left_part (hx i)) _ (by decide),
      left_part (left_part (hz i)) _ (by decide)]; rfl
  have hu : (v i 0).toNat=(p i).e (F i).n := by rw [left_part (hw i) _ (by decide)]; rfl
  rw [he,hu]
  exact Clip.Index.ready (hx i) (hz i) (hw i) (sx i) (sz i) (sw i) (hh i)

end RangeMode.AG
