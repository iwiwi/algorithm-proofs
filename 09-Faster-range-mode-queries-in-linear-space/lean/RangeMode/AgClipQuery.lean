module

public import RangeMode.AgClipStream

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin
variable {I : Type} {e : Env I} {a b m v u : I → Mem} {p : I → Clip.Tile}
  {f : I → Tape} {l n s : I → Nat} {x y z : I → Meet.Items}

theorem ClipStats.use (h : ClipStats (e.showing l) p)
    (ha : Reader (e.showing l) a) (hb : Reader (e.showing l) b)
    (hm : Reader (e.showing l) m) (hv : Reader (e.showing l) v) (hu : Reader (e.showing l) u)
    (hf : Instant (e.showing l) f) (hd : Scratch e l n) (hl : ∀ i, 0<l i)
    (ht : ∀ i, ((p i).query (a i) (b i) (m i) (v i) (u i) (f i)).time ≤ n i)
    (hr : ∀ i, (p i).Ready (x i) (y i) (z i) (s i) (a i) (b i) (m i) (v i) (u i))
    (hx : Know (e.showing l) (fun i => (p i).layers)) :
    Eval e (fun i => ((p i).query (a i) (b i) (m i) (v i) (u i) (f i)).val)
      (fun i => ((p i).query (a i) (b i) (m i) (v i) (u i) (f i)).time) := by
  have hk := h.shape.keys ha hx
  have hh := h.sifter ha hb hx
  have hs : ∀ i, Supply (p i).late ((p i).cables (a i) (b i))
      ((p i).box.stream (m i) (v i) (u i)).val :=
    fun i => ⟨_,Clip.Tile.wire (hr i).left (hr i).right (z i),(hr i).first.fits⟩
  have he := h.stream hm hv hu (A:=fun i => (p i).map (x i) (s i))
    (S:=fun i => (p i).mask (z i) (s i)) (fun i => (hr i).first)
  have hw := hh.run hs (hf.compose hk) he hd hl (fun i => by
    have := ht i; dsimp only [Clip.Tile.query] at this; omega)
  exact ((hk.pull hd.freeze).access hw).mono (fun i => by
    dsimp only [id_eq,Clip.Tile.query]; omega)

theorem ClipStats.query (h : ClipStats (e.showing l) p)
    (ha : Reader (e.showing l) a) (hb : Reader (e.showing l) b)
    (hm : Reader (e.showing l) m) (hv : Reader (e.showing l) v) (hu : Reader (e.showing l) u)
    (hf : Instant (e.showing l) f) (hd : Scratch e l n) (hl : ∀ i, 0<l i)
    (ht : ∀ i, ((p i).query (a i) (b i) (m i) (v i) (u i) (f i)).time ≤ n i)
    (hr : ∀ i, (p i).Ready (x i) (y i) (z i) (s i) (a i) (b i) (m i) (v i) (u i)) :
    Eval e (fun i => ((p i).query (a i) (b i) (m i) (v i) (u i) (f i)).val)
      (fun i => (p i).t + ((p i).query (a i) (b i) (m i) (v i) (u i) (f i)).time) := by
  apply ((h.shape.layers.pull hd.freeze).mono (s:=fun i =>
    (p i).t+((p i).query (a i) (b i) (m i) (v i) (u i) (f i)).time)
    (fun _ => Nat.le_add_right _ _)).pin l
  intro g hg hk
  have hh := hd.short hg
  exact ((h.pull hh).use (ha.pull hh) (hb.pull hh) (hm.pull hh) (hv.pull hh) (hu.pull hh)
    (hf.pull hh) (hd.pull hg) hl ht hr hk).mono (fun _ => Nat.le_add_left _ _)

end RangeMode.AG
