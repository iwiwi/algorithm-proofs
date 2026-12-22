module

public import RangeMode.AgChampion

@[expose] public section

namespace RangeMode.AG
open Thin Digits Probe Packed Deep Fringe Ladder

variable {I : Type} {e : Env I} {x y n t : I → Nat}
  {f r : I → Vec} {u v : I → Work Nat}

theorem scanRate (s : Instant e f) (a : Instant e r) (he : Room e)
    (hn : Know e n) (h₀ : Eval e (fun i => (u i).val) t) :
    Eval e (fun i => (Packed.contest (f i) (r i) (u i) (n i)).val)
      (fun i => t i+n i) := by
  let v := fun (i : I) (j : Nat) (_ : Nat) => (Packed.contest (f i) (r i) (u i) j).val
  have hi : Tuple e 1 (fun i => v i 0) t := fun _ _ => h₀
  have hs : Tuple (e.iter n 1 v) 1 (fun p => v p.i (p.j+1)) (fun _ => 0) := by
    intro j _
    let ext := e.iter_refines n 1 v
    have hc := a.get ext (Know.index e n 1 v)
    have hp := Know.acc e n 1 v (Nat.zero_lt_one)
    exact (s.get ext hp).ltIf (s.get ext hc) hc hp
  apply (iterate (τ:=fun _ _ => 0) he hn hi hs 0 Nat.zero_lt_one).mono
  intro i; simp [Probe.total_const]

theorem scan (s : Instant e f) (a : Instant e r) (he : Room e)
    (hn : Know e n) (h₀ : Eval e (fun i => (u i).val) n) :
    Eval e (fun i => (Packed.contest (f i) (r i) (u i) (n i)).val) n :=
  (scanRate s a he hn h₀).atTime 2 (fun _ => by omega)

theorem better (h : Instant e f) (hx : Eval e (fun i => (u i).val) t)
    (hy : Eval e (fun i => (v i).val) t) :
    Eval e (fun i => (Thinner.better (f i) (u i) (v i)).val) t :=
  (Instant.access h hx).choose (Instant.access h hy) hy hx

theorem Reader.atIndex {m : I → Mem} (hm : Reader e m)
    (hn : Know e n) (hx : Know e x) :
    Reader e (fun i => Ladder.atIndex (n i) (m i) (x i)) :=
  (hm.view hn).view (hm.nat hx)

variable {a : I → Band.Params} {A : I → List Nat} {m : I → Mem}

theorem Reader.rapid (hm : Reader e m) (he : Room e)
    (hb : Know e (fun i => (a i).B)) (hM : Know e (fun i => (a i).M))
    (hx : Know e x) :
    Instant e (fun i => (a i).frame.menuGet (a i).B (m i) (x i)) := by
  have hu := hm.move ((hx.div hM).addr.mul hb.addr he)
  constructor
  intro J g f j hf hj
  exact (hu.pull hf).nat hj

theorem Indexing.rapid (h : Indexing e a A)
    (hb : Know e (fun i => (a i).B)) (hM : Know e (fun i => (a i).M))
    (hx : Know e x) (hy : Know e y) (hm : Reader e m)
    (h₀ : Eval e (fun i => (u i).val) (fun i => (a i).B)) :
    Eval e (fun i => ((a i).common.p.run ((a i).common.P (A i)) (m i) (x i) (y i)
      (u i)).val) (fun i => (a i).B) :=
  scan (h.scorer hx hy) (hm.rapid h.room hb hM hy) h.room hb
    (scan (h.scorer hx hy) (hm.rapid h.room hb hM hx) h.room hb h₀)

end RangeMode.AG
