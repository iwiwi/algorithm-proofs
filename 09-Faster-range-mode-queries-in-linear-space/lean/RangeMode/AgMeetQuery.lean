module

public import RangeMode.AgCopy

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin
variable {I : Type} {e : Env I} {a b : I → Mem} {p : I → Meet.Shape}
  {v : I → Tape} {l n s : I → Nat} {x y : I → Meet.Items}

theorem MeetStats.start (h : MeetStats e p) (ha : Reader e a)
    (hl : Know e (fun i => (p i).layers)) :
    Emit e (fun i => bundle ((p i).n 0) ((p i).start (a i)).val)
      (fun i => ((p i).start (a i)).time) :=
  (((ha.view hl).move h.last).view h.P).emit h.room (h.n (Know.zero e))

theorem MeetStats.use (h : MeetStats (e.showing l) p) (ha : Reader (e.showing l) a)
    (hb : Reader (e.showing l) b) (hv : Instant (e.showing l) v)
    (hd : Scratch e l n) (hl : ∀ i, 0<l i)
    (ht : ∀ i, ((p i).query (a i) (b i) (v i)).time ≤ n i)
    (hf : ∀ i, Supply (p i).circuit ((p i).wires (a i) (b i)) ((p i).start (a i)).val)
    (hx : Know (e.showing l) (fun i => (p i).layers)) :
    Eval e (fun i => ((p i).query (a i) (b i) (v i)).val)
      (fun i => ((p i).query (a i) (b i) (v i)).time) := by
  have hk := h.keys ha hx
  have hr := h.sifter ha hb hx
  have hw := hr.run hf (hv.compose hk) (h.start ha hx) hd hl (fun i => by
    have := ht i; dsimp only [Meet.Shape.query] at this; omega)
  exact ((hk.pull hd.freeze).access hw).mono (fun i => by
    dsimp only [id_eq,Meet.Shape.query]; omega)

theorem MeetStats.query (h : MeetStats (e.showing l) p) (ha : Reader (e.showing l) a)
    (hb : Reader (e.showing l) b) (hv : Instant (e.showing l) v)
    (hd : Scratch e l n) (hl : ∀ i, 0<l i)
    (ht : ∀ i, ((p i).query (a i) (b i) (v i)).time ≤ n i)
    (hx : ∀ i, Agrees (p i).words (a i) ((p i).write (x i) (s i)))
    (hy : ∀ i, Agrees (p i).words (b i) ((p i).write (y i) (s i))) :
    Eval e (fun i => ((p i).query (a i) (b i) (v i)).val)
      (fun i => (p i).t + ((p i).query (a i) (b i) (v i)).time) := by
  apply ((h.layers.pull hd.freeze).mono (s:=fun i =>
    (p i).t+((p i).query (a i) (b i) (v i)).time) (fun _ => Nat.le_add_right _ _)).pin l
  intro g hg hk
  have hh := hd.short hg
  have hs : ∀ i, Supply (p i).circuit ((p i).wires (a i) (b i)) ((p i).start (a i)).val :=
    fun i => ⟨_,Meet.Shape.link (hx i) (hy i),(Meet.Shape.start_ok (hx i)).1⟩
  exact ((h.pull hh).use (ha.pull hh) (hb.pull hh) (hv.pull hh) (hd.pull hg) hl ht hs hk).mono
    (fun _ => Nat.le_add_left _ _)

end RangeMode.AG
