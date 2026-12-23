module

public import Convolution.Peak.Queries
public import Convolution.Main
public import Convolution.Reserve.Compile

@[expose] public section
set_option autoImplicit false
-- Keep dependent lets unchanged during elaborator cleanup.
set_option cleanup.letToHave false

/-!
Construction of the leading-bit tables and their thresholds. The only
initial data are the two signed input arrays and the two size parameters.
-/

namespace MSSC
variable {A I : Type} [Model A] {n i : I → Nat} {x : I → A}
    {p : I → Input} {q : I → Query}

def peakQueryFromData (hn : Poly n (fun j => (q j).n)) (hb : Poly n (fun j => (q j).b))
    (hq : ∀ j, (q j).bounded)
    (hd : Work n x (fun j => (q j).data) (fun j => peakRate (q j).n)) :
    Certified (Act n (fun j => pace (q j).n) x (fun j => (q j).result) (fun j => peakRate (q j).n))
      (ShortTable n (fun j => (q j).result)) := by
  have h := Fast.id (n := n) (fun j => (q j).data)
  have hs := Small.pow2 hb
  have hp : TablesIn n (fun j => (q j).data) q :=
    ⟨⟨h.fst,hn⟩,⟨h.snd.fst,hb⟩,
      ⟨h.snd.snd.fst,.ofBound hs (fun j a => (hq j a).1)⟩,
      ⟨h.snd.snd.snd.fst,.ofBound hs (fun j a => (hq j a).2.1)⟩,
      ⟨h.snd.snd.snd.snd,.ofBound hs (fun j a => (hq j a).2.2)⟩⟩
  obtain ⟨hw,sw⟩ := hp.peakResult hq
  exact ⟨(hd.act _).thenDo hw,sw⟩

def Given.peakQuery (h : Given n x p) (hi : Param n x i) (lt : ∀ j, i j < (p j).b+1)
    (hh : Loaded n x (fun j => (p j).state (i j))) (c : Int) (hc : c = 0 ∨ c = 1) :
    Certified (Act n (fun j => pace (p j).n) x (fun j => ((p j).query (i j) ((p j).state (i j)) c).result)
      (fun j => peakRate (p j).n))
      (ShortTable n (fun j => ((p j).query (i j) ((p j).state (i j)) c).result)) := by
  have ht := hi.add (.const _ 1)
  have hb := h.B.add (.const _ 4)
  have hf := h.F.prefixTable h.N h.B ht
  have hg := h.G.prefixTable h.N h.B ht
  have hz := hh.threshold h.N c
  apply peakQueryFromData (q := fun j => (p j).query (i j) ((p j).state (i j)) c)
    h.N.poly hb.poly (fun j => Input.query_bound _ _ (lt j) c hc)
  exact ((h.N.fast.work _).both ((hb.fast.work _).both (hf.both (hg.both hz)))).weaken
    (fun _ => cube_peak _)

def Given.peakStep (h : Given n x p) (hi : Param n x i) (lt : ∀ j, i j < (p j).b+1)
    (hh : Fast n x (fun j => (p j).state (i j))) :
    Act n (fun j => pace (p j).n) x (fun j => (p j).state (i j+1)) (fun j => peakRate (p j).n) := by
  have hs : ShortTable n (fun j => (p j).state (i j)) :=
    ShortTable.ofBound (Small.pow2 (h.B.poly.add (.const 2)))
      (fun j => Input.state_bound _ _ (Nat.le_of_lt (lt j)))
  obtain ⟨h₀,s₀⟩ := h.peakQuery hi lt ⟨hh,hs⟩ 0 (Or.inl rfl)
  obtain ⟨h₁,s₁⟩ := h.peakQuery hi lt ⟨hh,hs⟩ 1 (Or.inr rfl)
  let v j := (((p j).query (i j) ((p j).state (i j)) 0).result,
    ((p j).query (i j) ((p j).state (i j)) 1).result)
  let l j := cube (p j).n
  have sk := ShortRows.cube h.N.poly
  have hz := sk.arg (fun j => (x j,v j))
  have hv := (Fast.id (n := n) (fun j => (x j,v j))).snd.member l
  have ht := ((hh.attach v).member l).read (hs.pull Sigma.fst) hz
  have hu := ht.selectValue (hv.fst.read (s₀.pull Sigma.fst) hz) (hv.snd.read (s₁.pull Sigma.fst) hz)
  apply (h₀.both h₁).saveLocal
  simp only [Input.state,Input.step]
  exact (h.N.peakCube.attach v).support sk (peak_small h.N.poly) (fun _ => nodup_cube _) hu

namespace Input

def peakStates :
    Act Input.size (fun x => pace x.n) Input.data (fun x => x.state (x.b+1)) (fun x => peakRate x.n) := by
  let r := fun x : Input => x.b+1
  let s := Input.state
  have g := given
  have h := g.B.add (.const _ 1)
  apply Act.iterate s h.fast h.poly ((Fast.zeroTable _).act _ _)
  let X := fun z : Tick r => (z.1.data,z.2.val,s z.1 z.2.val)
  let N := fun z : Tick r => z.1.size
  have gt : Given N X Sigma.fst :=
    ⟨⟨g.N.fast.tick r s,g.N.poly.reindex Sigma.fst⟩,
      ⟨g.B.fast.tick r s,g.B.poly.reindex Sigma.fst⟩,
      ⟨g.F.fast.tick r s,g.F.short.pull Sigma.fst⟩,
      ⟨g.G.fast.tick r s,g.G.short.pull Sigma.fst⟩⟩
  have hi : Param N X (fun z => z.2.val) := ⟨(Fast.id _).snd.fst,h.poly.tick⟩
  exact gt.peakStep hi (fun z => z.2.isLt) (Fast.id _).snd.snd

def peakSolve : Act Input.size (fun x => pace x.n) Input.data Input.solve (fun x => peakRate x.n) := by
  let v := fun x : Input => x.state (x.b+1)
  let X := fun x : Input => (x.data,v x)
  let l := fun x : Input => cube x.n
  have g := given
  have hs : ShortTable Input.size v := ShortTable.ofBound
    (Small.pow2 (g.B.poly.add (.const 2))) (fun _ => state_bound _ _ (Nat.le_refl _))
  have sk := ShortRows.cube g.N.poly
  have hv := ((Fast.id (n := Input.size) X).snd.member l).read (hs.pull Sigma.fst) (sk.arg X)
  have he := hv.isub ((Known.int _ 2).imul ((g.B.pow2.cast.attach v).member l))
  apply peakStates.saveLocal
  apply (g.N.peakCube.attach v).support sk (peak_small g.N.poly) (fun _ => nodup_cube _)
  exact he.change fun _ => by simp only [Int.natCast_pow]; rfl

def peakWrite : Act Input.size (fun x => pace x.n) Input.data
    (fun x => encode x.n x.solve) (fun x => peakRate x.n) := by
  apply peakSolve.saveLocal
  have hn : Param Input.size (fun x => (x.data,x.solve)) Input.n :=
    ⟨given.N.fast.attach _,given.N.poly⟩
  exact (hn.write (Fast.id _).snd).weaken fun _ => cube_peak _

def peakArrays : Act Input.size (fun x => pace x.n) Input.raw
    (fun x => encode x.n x.solve) (fun x => peakRate x.n) := by
  apply ((read.weaken (b := fun x => peakRate x.n) (fun _ => cube_peak _)).act _).thenDo
  apply (given.N.known.le (.nat _ 16)).branchAct
  · apply ((direct.pull Subtype.val).act _).budget
    apply Poly.within
    apply (Poly.const (3^16)).mono
    exact fun x => Nat.pow_le_pow_right (by decide) (of_decide_eq_true x.property)
  · exact peakWrite.pull Subtype.val

end Input
end MSSC
