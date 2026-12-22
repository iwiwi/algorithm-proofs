module

public import RangeMode.AgContest

@[expose] public section

namespace RangeMode.AG
open RAM Machine

open Thin Probe
open Sift (Format)

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {w : I → List Nat} {v : I → Rows} {p : I → Format} {m : I → Mem} {d j n : I → Nat}

theorem nth_map {w : List Nat} {i : Nat} (hi : i<w.length) (u : Nat → Nat) :
    nth (w.map u) i=u (nth w i) := by
  rw [nth_in (by simpa using hi),List.getElem_map,nth_in hi]

theorem RandomList.offset (h : RandomList e w) (hd : Know e d)
    (hw : ∀ i, ∀ k ∈ w i, d i+k<2^(e.a i).w) :
    RandomList e (fun i => Sift.lift (d i) (w i)) := by
  refine ⟨h.1.congr (by simp [Sift.lift]),⟨?_⟩⟩
  intro J g f j hf hj hi
  simp only [Sift.lift,List.length_map] at hi
  have hx := (h.pull hf).cell hj hi
  have hv := (hd.pull hf).add hx (fun i => by
    rw [hf.same]
    exact hw _ _ (by rw [nth_in (hi i)]; exact List.getElem_mem _))
  exact hv.congr (fun i => (nth_map (hi i) (fun k => d (f i)+k)).symm)

def unpack (p : Format) (m : Mem) (d : Nat) :=
  fun c => Sift.lift d (p.consult m c)

theorem visit_flat (p : Format) (m : Mem) (v : Rows) (j : Nat) :
    p.visit m v j=(v j).flatMap (unpack p m (j*p.n)) := by
  rw [Format.visit,Sift.lift,List.map_flatMap]; rfl

theorem RandomList.visit (h : RandomList e w) (he : Room e)
    (hs : Know e (fun i => (p i).a)) (hm : Reader e m) (hd : Know e d)
    (hw : ∀ i, ∀ k ∈ (w i).flatMap (unpack (p i) (m i) (d i)), k<2^(e.a i).w) :
    let a := fun i => (w i).flatMap (unpack (p i) (m i) (d i))
    Contest e a (fun i => (w i).length + (a i).length) := by
  let r := fun i => unpack (p i) (m i) (d i)
  let b := fun i j => r i (nth (w i) j)
  have hv : Contest e (fun i => flat (w i).length (b i))
      (fun i => (w i).length+total (w i).length (fun j => (b i j).length)) := by
    apply Contest.flat he h.1
    intro J g f j hf hj hi
    have hy := (h.pull hf).cell hj hi
    have hg := he.pull hf
    have hl := ((hm.pull hf).move
      (hy.addr.mul (hg.one.capSum (hs.pull hf) hg) hg)).row hg
    apply RandomList.contest _ hg
    apply hl.offset (hd.pull hf)
    intro i k hk
    rw [hf.same]
    exact hw _ _ (List.mem_flatMap.mpr ⟨_,by rw [nth_in (hi i)]; exact List.getElem_mem _,
      List.mem_map.mpr ⟨k,hk,rfl⟩⟩)
  simp only [b,flat_list,flat_total] at hv
  exact hv

theorem Shelf.gather (h : Shelf e n v) (he : Room e) (hn : Know e n)
    (hs : Know e (fun i => (p i).a)) (hm : Reader e m)
    (hp : Know e (fun i => (p i).n)) (hu : Word e (fun i => n i*(p i).n))
    (hw : ∀ i, ∀ k ∈ ((p i).gather (m i) (v i) (n i)).val, k<2^(e.a i).w) :
    let a := fun i => (p i).gather (m i) (v i) (n i)
    Contest e (fun i => (a i).val) (fun i => (a i).time) := by
  have ha : Contest e (fun i => flat (n i) ((p i).visit (m i) (v i)))
      (fun i => n i+total (n i) (fun j =>
        (v i j).length+((p i).visit (m i) (v i) j).length)) := by
    apply Contest.flat he hn
    intro J g f j hf hj hi
    have hx := hj.mul (hp.pull hf) (fun i => by
      rw [hf.same]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt (hi i))) (hu _))
    simp only [visit_flat]
    apply (h.row hf hj hi).visit (he.pull hf) (hs.pull hf) (hm.pull hf) hx
    intro i k hk
    rw [hf.same]
    exact hw _ _ (List.mem_flatMap.mpr
      ⟨j i,List.mem_range.mpr (hi i),by rw [visit_flat]; exact hk⟩)
  apply ha.mono
  intro i
  rw [total_add,←flat_length (n i) ((p i).visit (m i) (v i))]
  change n i+(_+_)≤128*(2*n i+total (n i) (fun j => (v i j).length)+
    (flat (n i) ((p i).visit (m i) (v i))).length)
  omega

theorem Shelf.winner {y : I → Tape} (h : Shelf e n v) (he : Room e) (hn : Know e n)
    (hs : Know e (fun i => (p i).a)) (hm : Reader e m)
    (hp : Know e (fun i => (p i).n)) (hu : Word e (fun i => n i*(p i).n))
    (hw : ∀ i, ∀ k ∈ ((p i).gather (m i) (v i) (n i)).val, k<2^(e.a i).w)
    (hy : Instant e y) :
    let a := fun i => Sift.winner (p i) (m i) (v i) (n i) (y i)
    Eval e (fun i => (a i).val) (fun i => (a i).time) := by
  have hf := h.gather he hn hs hm hp hu hw
  have hh := hf.use (Refines.refl _) hy (Know.zero e)
  apply Eval.mono (hh.congr (fun i => best_compete (y i) _))
  exact fun _ => Nat.le_add_right _ _

end RangeMode.AG
