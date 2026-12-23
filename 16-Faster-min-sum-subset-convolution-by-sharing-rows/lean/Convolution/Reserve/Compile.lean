module

public import Convolution.Reserve.Rates

@[expose] public section
set_option autoImplicit false
-- Keep dependent lets unchanged during elaborator cleanup.
set_option cleanup.letToHave false

/-! The prefix schedule for one pass. The pass number is part of the
machine input. Its width is bounded using the number of passes. -/

namespace MSSC.Reserve

variable {A I : Type} [Model A] {n i j : I → Nat} {x : I → A}
  {p : I → Input} {q : I → Query}

def fromData (hn : Poly n (fun z => (q z).n)) (hb : Poly n (fun z => (q z).b))
    (hq : ∀ z, (q z).bounded) (hj : Known n x j)
    (hd : Work n x (fun z => (q z).data) (fun z => 2^(q z).n)) :
    let v z := flags (q z) (j z)
    Certified (Act n (fun z => gear (q z).n) x v (fun z => 2^(q z).n)) (ShortTable n v) := by
  let l z := (q z).data
  have h := (Fast.id (n := n) (fun z => (x z,l z))).snd
  have hs := Small.pow2 hb
  have hp : TablesIn n (fun z => (x z,l z)) q :=
    ⟨⟨h.fst,hn⟩,⟨h.snd.fst,hb⟩,
      ⟨h.snd.snd.fst,.ofBound hs (fun z a => (hq z a).1)⟩,
      ⟨h.snd.snd.snd.fst,.ofBound hs (fun z a => (hq z a).2.1)⟩,
      ⟨h.snd.snd.snd.snd,.ofBound hs (fun z a => (hq z a).2.2)⟩⟩
  obtain ⟨g,s⟩ := flagsWork hp hq (hj.attach l)
  exact ⟨hd.saveAct g,s⟩

def queryWork (h : Given n x p) (hj : Known n x j) (hi : Param n x i)
    (lt : ∀ z, i z < (p z).b+1)
    (hh : Loaded n x (fun z => state (p z) (j z) (i z))) (c : Int) (hc : c = 0 ∨ c = 1) :
    let v z := flags ((p z).query (i z) (state (p z) (j z) (i z)) c) (j z)
    Certified (Act n (fun z => gear (p z).n) x v (fun z => 2^(p z).n)) (ShortTable n v) := by
  have ht := hi.add (.const _ 1)
  have hb := h.B.add (.const _ 4)
  have hf := h.F.prefixTable h.N h.B ht
  have hg := h.G.prefixTable h.N h.B ht
  have hz := hh.threshold h.N c
  apply fromData (q := fun z => (p z).query (i z) (state (p z) (j z) (i z)) c)
    h.N.poly hb.poly (fun z => query_bound _ _ _ (lt z) c hc) hj
  exact (h.N.fast.work _).both ((hb.fast.work _).both (hf.both (hg.both hz)))

def stepWork (h : Given n x p) (hj : Known n x j) (hi : Param n x i)
    (lt : ∀ z, i z < (p z).b+1) (hh : Fast n x (fun z => state (p z) (j z) (i z))) :
    Act n (fun z => gear (p z).n) x (fun z => state (p z) (j z) (i z+1)) (fun z => 2^(p z).n) := by
  have hs : ShortTable n (fun z => state (p z) (j z) (i z)) :=
    ShortTable.ofBound (Small.pow2 (h.B.poly.add (.const 2)))
      (fun z => state_small _ _ _ (Nat.le_of_lt (lt z)))
  obtain ⟨h₀,s₀⟩ := queryWork h hj hi lt ⟨hh,hs⟩ 0 (.inl rfl)
  obtain ⟨h₁,s₁⟩ := queryWork h hj hi lt ⟨hh,hs⟩ 1 (.inr rfl)
  let v z := (flags ((p z).query (i z) (state (p z) (j z) (i z)) 0) (j z),
    flags ((p z).query (i z) (state (p z) (j z) (i z)) 1) (j z))
  let l z := cube (p z).n
  have sk := ShortRows.cube h.N.poly
  have hz := sk.arg (fun z => (x z,v z))
  have hv := (Fast.id (n := n) (fun z => (x z,v z))).snd.member l
  have ht := ((hh.attach v).member l).read (hs.pull Sigma.fst) hz
  have hu := ht.selectValue (hv.fst.read (s₀.pull Sigma.fst) hz) (hv.snd.read (s₁.pull Sigma.fst) hz)
  apply (h₀.both h₁).saveLocal
  simp only [state,step]
  exact ((h.N.fast.cube h.N.poly).attach v).support sk h.N.pow2.small (fun _ => nodup_cube _) hu

structure Run where
  input : Input
  number : Nat
  valid : number < passes input.n

namespace Run

def size (u : Run) := u.input.size
def raw (u : Run) := (u.number,u.input.raw)
def data (u : Run) := (u.number,u.input.data)
def budget (u : Run) := 2^u.input.n

def read : Work size raw data budget :=
  ((Fast.id _).fst.work _).both ((Fast.id _).snd.before (Input.read.pull input))

def given : Given size data input :=
  let h := Fast.id (n := size) data
  ⟨⟨h.snd.fst,Input.given.N.poly.reindex input⟩,⟨h.snd.snd.fst,Input.given.B.poly.reindex input⟩,
    ⟨h.snd.snd.snd.fst,Input.given.F.short.pull input⟩,⟨h.snd.snd.snd.snd,Input.given.G.short.pull input⟩⟩

def numberKnown : Known size data number :=
  (Fast.id _).fst.see ((passKnown given.N).small.le fun u => Nat.le_of_lt u.valid)

def speed (u : Run) := gear u.input.n

def states : Act size speed data (fun u => state u.input u.number (u.input.b+1)) budget := by
  let r := fun u : Run => u.input.b+1
  let s := fun u : Run => state u.input u.number
  have g := given
  have h := g.B.add (.const _ 1)
  apply Act.iterate s h.fast h.poly ((Fast.zeroTable _).act _ _)
  let X := fun z : Tick r => (z.1.data,z.2.val,s z.1 z.2.val)
  let N := fun z : Tick r => z.1.size
  have gt : Given N X (fun z => z.1.input) :=
    ⟨⟨g.N.fast.tick r s,g.N.poly.reindex Sigma.fst⟩,
      ⟨g.B.fast.tick r s,g.B.poly.reindex Sigma.fst⟩,
      ⟨g.F.fast.tick r s,g.F.short.pull Sigma.fst⟩,
      ⟨g.G.fast.tick r s,g.G.short.pull Sigma.fst⟩⟩
  have hi : Param N X (fun z => z.2.val) := ⟨(Fast.id _).snd.fst,h.poly.tick⟩
  exact stepWork gt (numberKnown.tick r s) hi (fun z => z.2.isLt) (Fast.id _).snd.snd

def answer : Act size speed data (fun u => value u.input u.number) budget := by
  let v := fun u : Run => state u.input u.number (u.input.b+1)
  let X := fun u : Run => (u.data,v u)
  let l := fun u : Run => cube u.input.n
  have g := given
  have hs : ShortTable size v := ShortTable.ofBound
    (Small.pow2 (g.B.poly.add (.const 2))) (fun _ => state_small _ _ _ (Nat.le_refl _))
  have sk := ShortRows.cube g.N.poly
  have hv := ((Fast.id (n := size) X).snd.member l).read (hs.pull Sigma.fst) (sk.arg X)
  have he := hv.isub ((Known.int _ 2).imul ((g.B.pow2.cast.attach v).member l))
  apply states.saveLocal
  apply ((g.N.fast.cube g.N.poly).attach v).support sk g.N.pow2.small (fun _ => nodup_cube _)
  exact he.change fun _ => by simp only [Int.natCast_pow]; rfl

def write : Act size speed data (fun u => encode u.input.n (value u.input u.number)) budget := by
  apply answer.saveLocal
  exact (given.N.attach _).write (Fast.id _).snd

end Run
end MSSC.Reserve
