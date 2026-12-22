module

public import RangeMode.AgFilterLayout

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe Packed Deep Fringe Ladder Sweep
variable {I : Type} {e : Env I} {a : I → Band.Params} {A : I → List Nat}
  {l n x y z : I → Nat} {m v : I → Mem} {S : I → Deep.Mask}

theorem Scalars.screenFinal (h : Scalars e a) :
    Know e (fun i => ((a i).screen.shape 1).n) := by
  apply (h.w.addr.mul (((h.screenBase h.room.one).exp h.room).congr
    (fun i => (filter_base (a i) 1).symm)) h.room).know
  apply h.nat; intro i
  have hl : 0<(a i).screen.n 1 := (a i).bp
  have he := Nat.le_mul_of_pos_left ((a i).screen.shape 1).n hl
  rw [(a i).screen.span_size (Nat.le_refl 1)] at he
  exact Nat.le_trans he (screen_d _)

theorem Scalars.screenWires (h : Scalars e a) (hm : Reader e m)
    (hx : Know e x) (hy : Know e y) (hz : Know e z) :
    Sifter e (fun i => (a i).screen.circuit)
      (fun i => (a i).screen.wires (m i) (x i) (y i) (z i)) := by
  refine ⟨h.room,h.room.one,h.room.width,(hm.move h.screenDir).move h.screenPart,h.w,
    h.screenFinal,h.nat (fun _ => screen_d _),fun hf hj _ => (h.pull hf).screenN hj,?_⟩
  intro J g f j hf _ hi
  have he : j=fun _ => 0 := by
    funext i; exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hi i))
  subst j
  exact (h.pull hf).screenLink (hm.pull hf) (hx.pull hf) (hy.pull hf) (hz.pull hf)

def flow (s : Screen) (P : Prefixes) (m v : Mem) (i j z : Nat) :=
  s.compute P m (Sift.read (s.n 0) v).val i j z

theorem Scalars.filterPass (h : Scalars (e.showing l) a)
    (k : Indexing (e.showing l) a A) (hm : Reader (e.showing l) m)
    (hv : Reader (e.showing l) v) (hx : Know (e.showing l) x) (hy : Know (e.showing l) y)
    (hz : Know (e.showing l) z) (hd : Scratch e l n) (hl : ∀ i, 0<l i)
    (hi : ∀ i, x i<(a i).common.Q) (hj : ∀ i, y i<(a i).common.Q)
    (hu : ∀ i, z i<4)
    (ha : ∀ i, Agrees (a i).screen.words (m i)
      ((a i).screen.write ((a i).common.P (A i))))
    (hs : ∀ i, (a i).screen.Small (S i))
    (hb : ∀ i, Agrees (a i).screen.listSize (v i) ((a i).screen.codes (S i)))
    (ht : ∀ i, (flow (a i).screen ((a i).common.P (A i))
      (m i) (v i) (x i) (y i) (z i)).time ≤ n i) :
    let b := fun i => flow (a i).screen ((a i).common.P (A i))
      (m i) (v i) (x i) (y i) (z i)
    Eval e (fun i => (b i).val)
      (fun i => (Sift.read ((a i).screen.n 0) (v i)).time+(b i).time) := by
  have hw := h.screenWires hm (h.anchor hx) (h.anchor hy) hz
  have hg := hv.emit h.room (h.screenN (Know.zero _)).1
  apply hw.run _ (k.scoring hx hy) hg hd hl ht
  intro i
  exact ⟨_,Screen.wires_ok (Frame.anchor_lt (hi i)) (Frame.anchor_lt (hj i))
    (hu i) (ha i) (S i),(Screen.read_ok (hs i) (hb i)).2⟩

theorem flow_time (p : Screen) (P : Prefixes) (m v : Mem) (i j : Nat)
    {z : Nat} (hz : z<4) :
    (Sift.read (p.n 0) v).time + (flow p P m v i j z).time ≤ (p.query P m v i j).time := by
  have ht := in_total hz (fun s => 1024+(flow p P m v i j s).time)
  change _ ≤ 128+_+total 4 (fun s => 1024+(flow p P m v i j s).time)
  omega

theorem Scalars.filter (h : Scalars (e.showing l) a)
    (k : Indexing (e.showing l) a A) (hm : Reader (e.showing l) m)
    (hv : Reader (e.showing l) v) (hx : Know (e.showing l) x) (hy : Know (e.showing l) y)
    (hd : Scratch e l n) (hl : ∀ i, 0<l i)
    (hi : ∀ i, x i<(a i).common.Q) (hj : ∀ i, y i<(a i).common.Q)
    (ha : ∀ i, Agrees (a i).screen.words (m i)
      ((a i).screen.write ((a i).common.P (A i))))
    (hs : ∀ i, (a i).screen.Small (S i))
    (hb : ∀ i, Agrees (a i).screen.listSize (v i) ((a i).screen.codes (S i)))
    (ht : ∀ i, ((a i).screen.query ((a i).common.P (A i))
      (m i) (v i) (x i) (y i)).time ≤ n i) :
    let b := fun i => (a i).screen.query ((a i).common.P (A i))
      (m i) (v i) (x i) (y i)
    Eval e (fun i => (b i).val) (fun i => (b i).time) := by
  let w := fun i => flow (a i).screen ((a i).common.P (A i)) (m i) (v i) (x i) (y i)
  let t := fun i => ((a i).screen.query ((a i).common.P (A i))
    (m i) (v i) (x i) (y i)).time
  have hh : Access e (fun _ => 4) (fun i j => (w i j).val) t := by
    refine ⟨?_⟩
    intro J g f j hf hj' h4
    apply (hj'.eval _).pin (fun i => l (f i))
    intro G hG hJ
    have hg := hf.trans hG
    have he := hd.short hg
    have hw (i : J) := flow_time (a (f i)).screen ((a (f i)).common.P (A (f i)))
      (m (f i)) (v (f i)) (x (f i)) (y (f i)) (h4 i)
    exact ((h.pull he).filterPass (k.pull he) (hm.pull he) (hv.pull he) (hx.pull he)
      (hy.pull he) hJ (hd.pull hg) (fun _ => hl _) (fun _ => hi _) (fun _ => hj _) h4
      (fun _ => ha _) (fun _ => hs _) (fun _ => hb _)
      (fun i => Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (hw i))
        (ht (f i)))).mono hw
  have hc := hh.uniform hd.room ((h.lit 4 (by decide)).pull hd.freeze) (by intro; decide)
    ((k.scoring hx hy).pull hd.freeze)
  exact hc.atTime (s:=t) 5 (fun i => by omega)

end RangeMode.AG
