module

public import Convolution.Flow.Right

@[expose] public section
set_option autoImplicit false

/-! Reduce each cyclic table before moving to the next leader.
A record retains a receiver, a suffix and just one coefficient. -/

namespace MSSC
namespace Probe

def sample (j : Probe) (c : Code) (r u : Pair) : Cell × Int :=
  let p := move c u.2 r
  ((p,u.1), j.product c [] r (u.1,j.target [] p u.1))

def accepted (a b : Nat) (c : Code) (r : Pair) (v : Mask) :=
  eligible a b (move c v r,[])

def reads (j : Probe) (c : Code) (r : Pair) :=
  j.leftKeys.filter fun u => decide (pop u.1 = j.k) && accepted j.i j.j c r u.2

def samples (j : Probe) (c : Code) (r : Pair) := (j.reads c r).map (j.sample c r)

def stream (j : Probe) (c : Code) :=
  (selected j.m j.j j.t c).flatMap (j.samples c)

theorem from_sample {j : Probe} {c : Code} {z : Cell} {w : Int}
    (hz : z ∈ j.domain) (h : (z,w) ∈ j.stream c) : w = j.mixture c [] z := by
  obtain ⟨r,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨u,hu,he⟩ := List.mem_map.mp h
  have hv := (mem_cross.mp (List.mem_filter.mp hu).1).2
  have eq : (move c u.2 r,u.1) = z := congrArg Prod.fst he
  have ew : j.product c [] r (u.1,j.target [] (move c u.2 r) u.1) = w := congrArg Prod.snd he
  rw [← product_eq _ _ _ hz, ← eq,← ew, product_same _ _ _ _ hv]

theorem received {j : Probe} {c : Code} {z : Cell}
    (hc : c.length = j.m) (hz : z ∈ j.required) :
    (group (j.stream c) z).headD 0 = j.mixture c [] z := by
  obtain ⟨he,hu⟩ := List.mem_filter.mp hz
  obtain ⟨hr,hs,hk⟩ := mem_cells.mp he
  apply group_head
  · obtain ⟨v,hv,h⟩ := leader_exists c j.t z.1
    apply List.mem_flatMap.mpr
    refine ⟨move c v z.1, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨move_mem hc hr v,h⟩,
      eligible_broad hu⟩, List.mem_map.mpr ⟨(z.2,v),
        List.mem_filter.mpr ⟨mem_cross.mpr ⟨mem_cube.mpr hs,hv⟩,?_⟩,?_⟩⟩
    · simp only [hk,decide_true,Bool.true_and,accepted,move_twice hc hr]
      exact hu
    simp only [sample,move_twice hc hr,product_same _ _ _ _ hv,product_eq _ _ _ he]
  · exact fun _ hw => from_sample he hw

theorem reads_eq (j : Probe) (c : Code) (r : Pair) :
    j.reads c r = cross (layer j.d j.k) ((cube j.t).filter (accepted j.i j.j c r)) := by
  rw [reads,leftKeys,layer,cross_filter_right,cross_filter,List.filter_filter]
  congr 1
  funext u
  exact Bool.and_comm ..

theorem stream_length (j : Probe) (c : Code) :
    (j.stream c).length = binom j.d j.k *
      mass (selected j.m j.j j.t c) (fun r => ((cube j.t).filter (accepted j.i j.j c r)).length) := by
  simp only [stream,length_bind,samples,List.length_map,reads_eq,length_cross,binom,mass_mul_left]

end Probe

variable {A I : Type} [Model A] {n : I → Nat} {x : I → A} {p : I → Probe}
  {c : I → Code} {r : I → Pair}

def Ready.reads (h : Ready n x p) (hc : Known n x c) (hr : Known n x r) :
    Batch n x (fun i => (p i).reads (c i) (r i)) (fun i => (p i).cost) := by
  let l i := (p i).leftKeys
  have hs : ShortRows n l := (ShortRows.cube h.d.poly).cross (ShortRows.cube h.t.poly)
  have ha := hs.arg x
  have hu := (hc.member l).move ha.snd (hr.member l)
  have he := (hu.pair (Known.nil (B := Bool) _)).eligible (h.i.known.member l)
    (h.j.known.member l)
  exact h.leftKeys.filter ((ha.fst.pop.eq (h.k.known.member l)).and he)

def Ready.samples (h : Ready n x p) (hc : Known n x c) (hr : Known n x r) :
    Certified (Batch n x (fun i => (p i).samples (c i) (r i)) (fun i => (p i).cost))
      (ShortRows n (fun i => (p i).samples (c i) (r i))) := by
  obtain ⟨hp,sp⟩ := h.product hc (.nil _) hr
  let l i := (p i).reads (c i) (r i)
  let v i := (p i).product (c i) [] (r i)
  let X i := (x i,v i)
  have hs : ShortRows n l := ((ShortRows.cube h.d.poly).cross (ShortRows.cube h.t.poly)).filter _
  have ha := hs.arg X
  have hu := ((hc.attach v).member l).move ha.snd ((hr.attach v).member l)
  have ht := ((h.attach v).member l).target (.nil _) hu ha.fst
  have hw := (((Fast.id (n := n) X).snd.member l).read (sp.pull Sigma.fst) (ha.fst.pair ht))
  have he := (hu.pair ha.fst).pair hw
  refine ⟨.bind hp.keep ?_,.image he.small⟩
  exact ((h.reads hc hr).attach v).map (f := fun i => (p i).sample (c i) (r i)) he.fast

end MSSC
