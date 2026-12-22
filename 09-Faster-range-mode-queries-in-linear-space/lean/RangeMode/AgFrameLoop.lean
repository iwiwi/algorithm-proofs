module

public import RangeMode.AgFrameStep

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Probe
variable {I : Type} {e : Env I} {d n j t : I → Nat} {v : I → Rows} {s : I → Tape}

theorem Pad.start (h : Pad e d (fun i => (bundle (n i) (v i)).length+1))
    (hn : Know (e.showing d) n) :
    Act e (fun i => frameMem e.m d n v i 0) (fun i => n i+1) := by
  let u := fun i => List.replicate (n i) 0
  have hr : RandomList (e.showing d) u := by
    refine ⟨hn.congr (by simp [u]),⟨?_⟩⟩
    intro J g f k _ _ _
    exact (Know.zero g).congr (fun i => (zero_list _ _).symm)
  have hy : ∀ i, (u i).length+1≤(bundle (n i) (v i)).length+1 := by
    simp only [u,List.length_replicate,bundle_length]
    intro i; omega
  have hw : Word (e.showing d) (fun i => (u i).length+1) := by
    intro i
    have hx := h.fit i; rw [bundle_length] at hx
    have := h.room.sees i; have := h.room.width i
    change (List.replicate (n i) 0).length+1 < 2^(e.a i).w
    rw [List.length_replicate]; omega
  have ha := (hr.emit h.prefix hw) (Refines.refl _) (h.shrink hy)
  apply (ha.mono (s:=fun i => n i+1) (by simp [u])).congr
  intro i
  simp only [poured,u,id_eq,frameMem,frame_zero]
  exact EqTo.refl _ _

theorem Pad.loopRows (h : Pad e d (fun i => (bundle (n i) (v i)).length+1))
    (hn : Know (e.showing d) n)
    (step : ∀ {J : Type} {g : Env J} {f : J → I} {j b : J → Nat},
      Refines (e.showing d) g f → Know g j → (∀ i, j i<n (f i)) →
      Placed g b (fun i => n (f i)) (fun i => v (f i)) j →
      Emit g (fun i => v (f i) (j i)) (fun i => s (f i) (j i))) :
    Act e (poured e d (fun i => bundle (n i) (v i))) (fun i => n i+total (n i) (s i)) := by
  let m := frameMem e.m d n v
  let g := e.replace (fun i => m i 0)
  have hz : ∀ i, EqTo (d i) (m i 0) (e.m i) := fun _ => spill_prefix (Nat.le_refl _)
  have hf := e.hold hz
  have hg := h.safe hz
  have hl := (hn.pull hf).pull hg.fixed
  have hb : Act g (fun i => m i (n i)) (fun i => n i+total (n i) (s i)) := by
    apply Act.times (v:=m) (τ:=s) hg.room hl (fun i => EqTo.refl _ _)
    let r := g.stage n m
    let a := fun p : Iter n => d p.i
    let k := fun p : Iter n => n p.i
    let w := fun p : Iter n => v p.i
    have hh := (hf.trans (g.stage_refines n m hg.visible hg.room.mem (fun i j _ =>
      fun b hb => (spill_prefix (Nat.le_refl _) b hb).trans (hz i b hb).symm))).visible (n:=d) (fun _ => Nat.le_refl _)
    have hp : Pad r a (fun p => (bundle (k p) (w p)).length+1) :=
      ⟨hg.room.stage _ _,h.base.pull hh,fun p => h.low p.i,fun p => h.fit p.i⟩
    have hj : Know (r.showing a) Iter.j :=
      Know.bound (((g.on (Iter.i : Iter n → I)).replace (fun p => m p.i p.j)).showing a) _
    have hm : ∀ p, r.m p=frameMem (fun p => e.m p.i) a k w p p.j := fun _ => rfl
    have hy := hp.placed (j:=Iter.j) (fun p => Nat.le_of_lt p.lt) hm
    have hu := hp.more Iter.lt hy
    have hc := hp.room.widen (l:=a) (fun p => by unfold frameEnd; omega) hu.visible
    exact hp.insert Iter.lt hj hm (step (hh.trans hc) (hj.pull hc) Iter.lt hy)
  apply (h.start hn).seq hb |>.atTime 2
  intro i; omega

end RangeMode.AG
