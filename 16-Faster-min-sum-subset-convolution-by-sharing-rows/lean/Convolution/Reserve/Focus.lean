module

public import Convolution.Reserve.Generator
public import Convolution.Equality.Pack

@[expose] public section
set_option autoImplicit false

/-! Remove the frozen coordinates. A scatter permutes the remaining
coordinates and reads only keys with the specified frozen part. -/

namespace MSSC.Reserve

def base (w : Job) (s : Mask) := extractBits false w.1 s
def free (w : Job) (s : Mask) := extractBits true w.1 s
def key (w : Job) (s : Mask) := pack w.2.1 (free w s)
def fixed (w : Job) := cup w.2.2.1 w.2.2.2

def keys (n : Nat) (w : Job) (v : Mask) :=
  (cube n).filter fun s => decide (base w s = v)

def lift (n : Nat) (w : Job) (v : Mask) (f : Table) :=
  scatter ((keys n w v).map fun s => (key w s,f s))

def focus (q : Query) (t : SplitPlan) (w : Job) : Chart :=
  ⟨t,q.b,lift q.n w w.2.2.1 q.X,lift q.n w w.2.2.2 q.Y,lift q.n w (fixed w) q.Z⟩

def emit (q : Query) (t : SplitPlan) (w : Job) :=
  (keys q.n w (fixed w)).filter fun s => !(decide ((focus q t w).halfTable (key w s) = 0))

structure Legal (n : Nat) (t : SplitPlan) (w : Job) : Prop where
  outerLen : w.1.length=n
  outerRank : pop w.1=t.n
  innerLen : w.2.1.length=t.n
  innerRank : pop w.2.1=t.d
  split : Cut w.2.2.1 w.2.2.2 (fixed w)

variable {q : Query} {n : Nat} {t : SplitPlan} {r : Profile} {w : Job} {u s a b v : Mask}

theorem legal (he : 0 < (outer r t).freq) (h : w ∈ jobs r t) : Legal r.n t w := by
  obtain ⟨hD,h⟩ := mem_cross.mp h
  obtain ⟨hE,hF⟩ := mem_cross.mp h
  obtain ⟨hl,hr⟩ := mem_layer.mp (Block.valid he hD)
  obtain ⟨hm,hs⟩ := mem_layer.mp (Block.valid (inner_pos t) hE)
  exact ⟨hl,hr.trans (active ..),hm.trans (inner_n t),hs.trans (inner_d t),
    (mem_rows.mp (member.mp hF).1).2⟩

theorem mem_keys : s ∈ keys n w v ↔ s.length=n ∧ base w s = v := by
  simp only [keys,List.mem_filter,mem_cube,decide_eq_true_eq]

theorem mem_emit : s ∈ emit q t w ↔
    s.length=q.n ∧ base w s = fixed w ∧ (focus q t w).halfTable (key w s) ≠ 0 := by
  simp [emit,mem_keys,and_assoc]

namespace Legal

theorem length (h : Legal n t w) (hs : s.length=n) : (free w s).length = w.2.1.length :=
  (extract_size (hs.trans h.outerLen.symm)).2.trans (h.outerRank.trans h.innerLen.symm)

theorem inject (h : Legal n t w) (hs : s.length=n) (hu : u.length=n)
    (he : base w s = base w u) (he' : key w s = key w u) : s=u :=
  separate_inj (hs.trans h.outerLen.symm) (hu.trans h.outerLen.symm)
    (Prod.ext he (pack_inj (h.length hs) (h.length hu) he'))

theorem read (h : Legal n t w) (f : Table) (hs : s.length=n) (he : base w s=v) :
    lift n w v f (key w s) = f s := by
  rw [lift,scatter_apply,total_map,total_single (show (keys n w v).Nodup from (nodup_cube _).filter _)
    (mem_keys.mpr ⟨hs,he⟩)]
  · simp
  · intro a ha ne
    obtain ⟨hl,hb⟩ := mem_keys.mp ha
    exact ite_eq_right (fun e => ne (h.inject hl hs (hb.trans he.symm) e))

theorem bound (h : Legal n t w) {f : Table} {b : Nat}
    (hf : ∀ s, (f s).natAbs ≤ b) (z : Mask) : (lift n w v f z).natAbs ≤ b := by
  by_cases he : ∃ s ∈ keys n w v, key w s = z
  · obtain ⟨s,hs,rfl⟩ := he
    rw [h.read f (mem_keys.mp hs).1 (mem_keys.mp hs).2]
    exact hf s
  · rw [lift,scatter_apply,total_map,total_vanish]
    · exact Nat.zero_le _
    · intro s hs
      exact ite_eq_right (fun e => he ⟨s,hs,e⟩)

theorem fits (h : Legal q.n t w) (hq : q.bounded) : (focus q t w).bounded :=
  fun z => ⟨h.bound (fun v => (hq v).1) z,h.bound (fun v => (hq v).2.1) z,
    h.bound (fun v => (hq v).2.2) z⟩

theorem rebuild (h : Legal n t w) (hs : s.length=n) (hb : base w s = fixed w)
    (hc : Cut u v (key w s)) :
    ∃ a b, Cut a b s ∧ base w a = w.2.2.1 ∧ base w b = w.2.2.2 ∧ key w a = u ∧ key w b = v := by
  obtain ⟨p,hp,e⟩ := List.mem_map.mp ((Query.pack_splits (h.length hs)).symm.subset hc.mem)
  have hu := cut_of_mem hp
  have hg : Cut w.2.2.1 w.2.2.2 (base w s) := hb.symm ▸ h.split
  have hd : Cut (w.2.2.1++p.1) (w.2.2.2++p.2) (pack w.1 s) := hg.append hu
  have hlen := hs.trans h.outerLen.symm
  obtain ⟨z,hz,e'⟩ := List.mem_map.mp ((Query.pack_splits hlen).symm.subset hd.mem)
  have h' := cut_of_mem hz
  have decomp {z a b : Mask} (hl : z.length = s.length) (ha : a.length=(base w s).length)
      (he : pack w.1 z = a++b) : base w z = a ∧ free w z = b := by
    have g : (base w z).length = a.length :=
      (extract_size (hl.trans hlen)).1.trans ((extract_size hlen).1.symm.trans ha.symm)
    change base w z++free w z = _ at he
    have f := congrArg (List.take a.length) he
    have u := congrArg (List.drop a.length) he
    rw [List.take_left,← g,List.take_left] at f
    rw [List.drop_left,← g,List.drop_left] at u
    exact ⟨f,u⟩
  obtain ⟨a₀,a₁⟩ := decomp h'.len.1 hg.len.1 (Prod.mk.inj e').1
  obtain ⟨b₀,b₁⟩ := decomp h'.len.2 hg.len.2 (Prod.mk.inj e').2
  exact ⟨_,_,h',a₀,b₀,(congrArg (pack w.2.1) a₁).trans (Prod.mk.inj e).1,
    (congrArg (pack w.2.1) b₁).trans (Prod.mk.inj e).2⟩

theorem sound (h : Legal q.n t w) (hc : s ∈ emit q t w) :
    ∃ a b, Cut a b s ∧ q.X a + q.Y b = q.Z s := by
  obtain ⟨hs,hb,he⟩ := mem_emit.mp hc
  obtain ⟨u,v,hc',e⟩ := Chart.sound he
  obtain ⟨a,b,h',ha,hb',rfl,rfl⟩ := h.rebuild hs hb hc'
  refine ⟨_,_,h',?_⟩
  simpa only [focus,h.read q.X (h'.len.1.trans hs) ha,h.read q.Y (h'.len.2.trans hs) hb',
    h.read q.Z hs hb] using e

end Legal
end MSSC.Reserve
