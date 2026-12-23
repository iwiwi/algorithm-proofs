module

public import Convolution.Equality.Assemble

@[expose] public section
set_option autoImplicit false
-- Keep dependent lets unchanged during elaborator cleanup.
set_option cleanup.letToHave false

/-! Compute packed coordinates, scatter all three tables, evaluate the
two orientations, and read all outputs. -/

namespace MSSC
variable {A B I : Type} [Model A] [Model B] {n : I → Nat} {x : I → A} {q : I → Query}
    {t : I → Profile} {D s : I → Mask} {f : I → Table}

def Known.extractBits (hd : Known n x D) (hs : Known n x s) (c : Bool) :
    Known n x (fun i => MSSC.extractBits c (D i) (s i)) := by
  let v i := (D i).zip (s i)
  have h := hd.zip hs (.bit _ false) (.bit _ false)
  have he : Fast (fun z : AtList v => n z.1) (fun z => (x z.1,z.2.val))
      (fun z => z.2.val.1 == c) := by
    have ha := (Fast.id (n := fun z : AtList v => n z.1) (fun z => (x z.1,z.2.val))).snd.fst
    cases c
    · exact ha.not.change (fun z => by cases z.2.val.1 <;> rfl)
    · exact ha.change (fun z => by cases z.2.val.1 <;> rfl)
  have hv := h.filter (f := fun _ r => r.1 == c) he
  exact hv.map (f := fun _ => Prod.snd) (Fast.id _).snd.snd.bool

def Known.pack (hd : Known n x D) (hs : Known n x s) :
    Known n x (fun i => MSSC.pack (D i) (s i)) :=
  (hd.extractBits hs false).append (hd.extractBits hs true)

def Loaded.rearrange (h : Loaded n x f) (ht : Planned n x t) (hd : Known n x D) :
    let y i := Query.rearrange (t i).n (D i) (f i)
    Certified (Work n x y (fun i => chartRate (t i))) (ShortTable n y) := by
  let v i := cube (t i).n
  have hs := (ShortRows.cube ht.N.poly).arg x
  have hv := ((hd.member v).pack hs).pair ((h.member v).read hs)
  exact (ht.chartCube.map (f := fun i s => (pack (D i) s,f i s)) hv.fast).scatterPair
    (.image hv.small) ht.rateSize

structure TablesIn (n : I → Nat) (x : I → A) (q : I → Query) where
  N : Param n x (fun i => (q i).n)
  b : Param n x (fun i => (q i).b)
  X : Loaded n x (fun i => (q i).X)
  Y : Loaded n x (fun i => (q i).Y)
  Z : Loaded n x (fun i => (q i).Z)

namespace TablesIn

def member (h : TablesIn n x q) (v : I → List B) :
    TablesIn (fun z : AtList v => n z.1) (fun z => (x z.1,z.2.val)) (fun z => q z.1) :=
  ⟨h.N.member v,h.b.member v,h.X.member v,h.Y.member v,h.Z.member v⟩

def pairOfTables (r : Chart) := (r.halfTable, r.exchange.halfTable)

def evaluate (h : TablesIn n x q) (hq : ∀ i, (q i).bounded)
    (ht : Planned n x t) (hd : Known n x D) (hlen : ∀ i, (D i).length = (t i).n) :
    let y i := pairOfTables ((q i).chart (t i) (D i))
    Certified (Work n x y (fun i => chartRate (t i))) (ShortTable n (fun i => (y i).1) ∧ ShortTable n (fun i => (y i).2)) := by
  let r i := (q i).chart (t i) (D i)
  let v i := ((r i).X,(r i).Y,(r i).Z)
  have packh₁ := h.X.rearrange ht hd
  have h₁ := packh₁.1
  have s₁ := packh₁.2
  have packh₂ := h.Y.rearrange ht hd
  have h₂ := packh₂.1
  have s₂ := packh₂.2
  have packh₃ := h.Z.rearrange ht hd
  have h₃ := packh₃.1
  have s₃ := packh₃.2
  have he := (Fast.id (n := n) (fun i => (x i,v i))).snd
  have hp : Provided n (fun i => (x i,v i)) r :=
    ⟨ht.configure.attach _,h.b.attach _,⟨he.fst,s₁⟩,⟨he.snd.fst,s₂⟩,⟨he.snd.snd,s₃⟩⟩
  have hp' : Provided n (fun i => (x i,v i)) (fun i => (r i).exchange) :=
    ⟨hp.plan,hp.b,hp.Y,hp.X,hp.Z⟩
  have packhw := hp.readout (fun i => (hq i).chart (hlen i))
  have hw := packhw.1
  have hs := packhw.2
  obtain ⟨hw',hs'⟩ := hp'.readout (fun i => ((hq i).chart (hlen i)).exchange)
  exact ⟨(h₁.both (h₂.both h₃)).save (hw.both hw'),hs,hs'⟩

def perMask (h : TablesIn n x q) (hq : ∀ i, (q i).bounded)
    (ht : Planned n x t) (hd : Known n x D) (hv : ∀ i, D i ∈ (t i).masks) :
    let y i := (q i).perMask (t i) (D i)
    Certified (Batch n x y (fun i => chartRate (t i))) (ShortRows n y) := by
  let l i := cube (t i).n
  let v i := pairOfTables ((q i).chart (t i) (D i))
  let X i := (x i,v i)
  have hl : ∀ i, (D i).length = (t i).n := fun i =>
    (mem_layer.mp (Profile.valid_mask (hv i))).1
  obtain ⟨hw,hs,hs'⟩ := h.evaluate hq ht hd hl
  have hb := ht.chartCube
  have hz := (ShortRows.cube ht.N.poly).arg X
  have hp := ((hd.attach v).member l).pack hz
  have hf := (Fast.id (n := n) X).snd.member l
  have ha := hz.pair ((hf.fst.read (hs.pull Sigma.fst) hp).iadd (hf.snd.read (hs'.pull Sigma.fst) hp))
  exact ⟨Batch.bind hw.keep ((hb.attach v).map
    (f := fun i s => (s,((q i).chart (t i) (D i)).values (pack (D i) s))) ha.fast),
    .image ha.small⟩

end TablesIn
end MSSC
