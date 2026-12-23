module

public import Convolution.Flow.Layers
public import Convolution.Peak.Batch
public import Convolution.Peak.Copies
public import Convolution.Equality.All

@[expose] public section
set_option autoImplicit false
-- Keep dependent lets unchanged during elaborator cleanup.
set_option cleanup.letToHave false

/-! Compute packed coordinates, scatter all three tables, evaluate the
two orientations, and read all outputs. -/

namespace MSSC
variable {A I : Type} [Model A] {n : I → Nat} {x : I → A} {q : I → Query}
    {t : I → Profile} {D : I → Mask} {f : I → Table}

def Param.peakCube {m : I → Nat} (h : Param n x m) :
    Batch n x (fun i => MSSC.cube (m i)) (fun i => peakRate (m i)) :=
  (h.fast.cube h.poly).grow (.by_le fun _ => cube_peak _)

def Loaded.repack (h : Loaded n x f) (ht : Planned n x t) (hd : Known n x D) :
    let y i := Query.rearrange (t i).n (D i) (f i)
    Certified (Work n x y (fun i => peakRate (t i).n)) (ShortTable n y) := by
  let v i := cube (t i).n
  have hs := (ShortRows.cube ht.N.poly).arg x
  have hv := ((hd.member v).pack hs).pair ((h.member v).read hs)
  exact (ht.N.peakCube.map (f := fun i s => (pack (D i) s,f i s)) hv.fast).scatterPair
    (.image hv.small) (peak_small ht.N.poly)

namespace TablesIn

def peakEvaluate (h : TablesIn n x q) (hq : ∀ i, (q i).bounded)
    (ht : Planned n x t) (hd : Known n x D) (hlen : ∀ i, (D i).length = (t i).n) :
    let y i := pairOfTables ((q i).chart (t i) (D i))
    Certified (Act n (fun i => (t i).spec.boost) x y (fun i => peakRate (t i).n))
      (ShortTable n (fun i => (y i).1) ∧ ShortTable n (fun i => (y i).2)) := by
  let r i := (q i).chart (t i) (D i)
  let v i := ((r i).X,(r i).Y,(r i).Z)
  have packh₁ := h.X.repack ht hd
  have h₁ := packh₁.1
  have s₁ := packh₁.2
  have packh₂ := h.Y.repack ht hd
  have h₂ := packh₂.1
  have s₂ := packh₂.2
  have packh₃ := h.Z.repack ht hd
  have h₃ := packh₃.1
  have s₃ := packh₃.2
  have he := (Fast.id (n := n) (fun i => (x i,v i))).snd
  have hp : Provided n (fun i => (x i,v i)) r :=
    ⟨ht.configure.attach _,h.b.attach _,⟨he.fst,s₁⟩,⟨he.snd.fst,s₂⟩,⟨he.snd.snd,s₃⟩⟩
  have hp' : Provided n (fun i => (x i,v i)) (fun i => (r i).exchange) :=
    ⟨hp.plan,hp.b,hp.Y,hp.X,hp.Z⟩
  have packhw := hp.flowReadout (fun i => (hq i).chart (hlen i))
  have hw := packhw.1
  have hs := packhw.2
  obtain ⟨hw',hs'⟩ := hp'.flowReadout (fun i => ((hq i).chart (hlen i)).exchange)
  exact ⟨(h₁.both (h₂.both h₃)).saveAct ((hw.both hw').budget ht.peakBound),hs,hs'⟩

def peakPerMask (h : TablesIn n x q) (hq : ∀ i, (q i).bounded)
    (ht : Planned n x t) (hd : Known n x D) (hv : ∀ i, D i ∈ (t i).masks) :
    let y i := (q i).perMask (t i) (D i)
    Certified (ScheduledList n (fun i => (t i).spec.boost) x y (fun i => peakRate (t i).n)) (ShortRows n y) := by
  let l i := cube (t i).n
  let v i := pairOfTables ((q i).chart (t i) (D i))
  let X i := (x i,v i)
  have hl : ∀ i, (D i).length = (t i).n := fun i =>
    (mem_layer.mp (Profile.valid_mask (hv i))).1
  obtain ⟨hw,hs,hs'⟩ := h.peakEvaluate hq ht hd hl
  have hb := ht.N.peakCube
  have hz := (ShortRows.cube ht.N.poly).arg X
  have hp := ((hd.attach v).member l).pack hz
  have hf := (Fast.id (n := n) X).snd.member l
  have ha := hz.pair ((hf.fst.read (hs.pull Sigma.fst) hp).iadd (hf.snd.read (hs'.pull Sigma.fst) hp))
  exact ⟨ScheduledList.bind hw.keep ((hb.attach v).map
    (f := fun i s => (s,((q i).chart (t i) (D i)).values (pack (D i) s))) ha.fast),
    .image ha.small⟩

end TablesIn
end MSSC
