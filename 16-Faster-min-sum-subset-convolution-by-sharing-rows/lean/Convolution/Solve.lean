module

public import Convolution.Refine

@[expose] public section
set_option autoImplicit false
-- Keep dependent lets unchanged during elaborator cleanup.
set_option cleanup.letToHave false

/-!
Construction of the leading-bit tables and their thresholds. The only
initial data are the two signed input arrays and the two size parameters.
-/

namespace MSSC
variable {A I : Type} [Model A] {n d b i : I → Nat} {x : I → A} {f : I → Table}
    {p : I → Input} {q : I → Query}

def Known.selectValue {a u v : I → Int}
    (ha : Known n x a) (hu : Known n x u) (hv : Known n x v) :
    Known n x (fun j => MSSC.selectValue (a j) (u j) (v j)) := by
  have t := (Known.int _ 2).imul ha
  exact (Known.choose (hu.eq (.int _ 0))
    (Known.choose (hv.eq (.int _ 0)) (t.iadd (.int _ 2)) (t.iadd (.int _ 1))) t).change
      fun _ => by simp [MSSC.selectValue]

def Loaded.prefixTable (hf : Loaded n x f) (hd : Param n x d) (hb : Param n x b)
    (hi : Param n x i) :
    Work n x (fun j => MSSC.prefixTable (d j) (b j) (i j) (f j)) (fun j => 2^d j) := by
  let l j := cube (d j)
  have hs := ShortRows.cube hd.poly
  have hy := (hf.member l).read (hs.arg x)
  have ht := (hb.add (.const _ 1)).sub hi
  have he := (hy.iadd (hb.pow2.cast.member l)).idiv (ht.pow2.cast.member l)
  apply (hd.fast.cube hd.poly).support hs (hd.pow2.small) (fun _ => nodup_cube _)
  exact he.change fun _ => by simp only [highBits,Int.natCast_pow]; rfl

def Loaded.threshold (hf : Loaded n x f) (hd : Param n x d) (c : Int) :
    Work n x (fun j => MSSC.threshold (d j) (f j) c) (fun j => 2^d j) := by
  have hs := ShortRows.cube hd.poly
  have hy := (hf.member _).read (hs.arg x)
  exact (hd.fast.cube hd.poly).support hs (hd.pow2.small) (fun _ => nodup_cube _)
    (((Known.int _ 2).imul hy).iadd (.int _ c))

def query_from_data (hn : Poly n (fun j => (q j).n)) (hb : Poly n (fun j => (q j).b))
    (hq : ∀ j, (q j).bounded)
    (hd : Work n x (fun j => (q j).data) (fun j => rate (q j).n)) :
    Certified (Work n x (fun j => (q j).result) (fun j => rate (q j).n))
      (ShortTable n (fun j => (q j).result)) := by
  have h := Fast.id (n := n) (fun j => (q j).data)
  have hs := Small.pow2 hb
  have hp : TablesIn n (fun j => (q j).data) q :=
    ⟨⟨h.fst,hn⟩,⟨h.snd.fst,hb⟩,
      ⟨h.snd.snd.fst,.ofBound hs (fun j a => (hq j a).1)⟩,
      ⟨h.snd.snd.snd.fst,.ofBound hs (fun j a => (hq j a).2.1)⟩,
      ⟨h.snd.snd.snd.snd,.ofBound hs (fun j a => (hq j a).2.2)⟩⟩
  obtain ⟨hw,sw⟩ := hp.result hq
  exact ⟨hd.thenDo hw,sw⟩

structure Given (n : I → Nat) (x : I → A) (p : I → Input) where
  N : Param n x (fun j => (p j).n)
  B : Param n x (fun j => (p j).b)
  F : Loaded n x (fun j => (p j).f)
  G : Loaded n x (fun j => (p j).g)

def Given.query (h : Given n x p) (hi : Param n x i) (lt : ∀ j, i j < (p j).b+1)
    (hh : Loaded n x (fun j => (p j).state (i j))) (c : Int) (hc : c = 0 ∨ c = 1) :
    Certified (Work n x (fun j => ((p j).query (i j) ((p j).state (i j)) c).result)
      (fun j => rate (p j).n))
      (ShortTable n (fun j => ((p j).query (i j) ((p j).state (i j)) c).result)) := by
  have ht := hi.add (.const _ 1)
  have hb := h.B.add (.const _ 4)
  have hf := h.F.prefixTable h.N h.B ht
  have hg := h.G.prefixTable h.N h.B ht
  have hz := hh.threshold h.N c
  apply query_from_data (q := fun j => (p j).query (i j) ((p j).state (i j)) c)
    h.N.poly hb.poly (fun j => Input.query_bound _ _ (lt j) c hc)
  exact ((h.N.fast.work _).both ((hb.fast.work _).both (hf.both (hg.both hz)))).weaken
    (fun _ => cube_le_rate _)

def Given.step (h : Given n x p) (hi : Param n x i) (lt : ∀ j, i j < (p j).b+1)
    (hh : Fast n x (fun j => (p j).state (i j))) :
    Work n x (fun j => (p j).state (i j+1)) (fun j => rate (p j).n) := by
  have hs : ShortTable n (fun j => (p j).state (i j)) :=
    ShortTable.ofBound (Small.pow2 (h.B.poly.add (.const 2)))
      (fun j => Input.state_bound _ _ (Nat.le_of_lt (lt j)))
  obtain ⟨h₀,s₀⟩ := h.query hi lt ⟨hh,hs⟩ 0 (Or.inl rfl)
  obtain ⟨h₁,s₁⟩ := h.query hi lt ⟨hh,hs⟩ 1 (Or.inr rfl)
  let v j := (((p j).query (i j) ((p j).state (i j)) 0).result,
    ((p j).query (i j) ((p j).state (i j)) 1).result)
  let l j := cube (p j).n
  have sk := ShortRows.cube h.N.poly
  have hz := sk.arg (fun j => (x j,v j))
  have hv := (Fast.id (n := n) (fun j => (x j,v j))).snd.member l
  have ht := ((hh.attach v).member l).read (hs.pull Sigma.fst) hz
  have hu := ht.selectValue (hv.fst.read (s₀.pull Sigma.fst) hz) (hv.snd.read (s₁.pull Sigma.fst) hz)
  apply (h₀.both h₁).save
  simp only [Input.state,Input.step]
  exact (h.N.cube.attach v).support sk (rate_small h.N.poly) (fun _ => nodup_cube _) hu

namespace Input

def given : Given Input.size Input.data id := by
  have h := Fast.id (n := Input.size) Input.data
  have pn : Poly Input.size Input.n := (Poly.base _).mono fun _ => Nat.le_add_right _ _
  have pb : Poly Input.size Input.b := (Poly.base _).mono fun _ => Nat.le_add_left _ _
  have hf : ShortTable Input.size Input.f :=
    .ofBound (Small.pow2 pb) (fun x a => Nat.le_of_lt (x.smallF a))
  have hg : ShortTable Input.size Input.g :=
    .ofBound (Small.pow2 pb) (fun x a => Nat.le_of_lt (x.smallG a))
  exact ⟨⟨h.fst,pn⟩,⟨h.snd.fst,pb⟩,⟨h.snd.snd.fst,hf⟩,⟨h.snd.snd.snd,hg⟩⟩

def states :
    Work Input.size Input.data (fun x => x.state (x.b+1)) (fun x => rate x.n) := by
  let r := fun x : Input => x.b+1
  let s := Input.state
  have g := given
  have h := g.B.add (.const _ 1)
  apply Work.iterate s h.fast h.poly ((Fast.zeroTable _).work _)
  let X := fun z : Tick r => (z.1.data,z.2.val,s z.1 z.2.val)
  let N := fun z : Tick r => z.1.size
  have gt : Given N X Sigma.fst :=
    ⟨⟨g.N.fast.tick r s,g.N.poly.reindex Sigma.fst⟩,
      ⟨g.B.fast.tick r s,g.B.poly.reindex Sigma.fst⟩,
      ⟨g.F.fast.tick r s,g.F.short.pull Sigma.fst⟩,
      ⟨g.G.fast.tick r s,g.G.short.pull Sigma.fst⟩⟩
  have hi : Param N X (fun z => z.2.val) := ⟨(Fast.id _).snd.fst,h.poly.tick⟩
  exact gt.step hi (fun z => z.2.isLt) (Fast.id _).snd.snd

def solve_work : Work Input.size Input.data Input.solve (fun x => rate x.n) := by
  let v := fun x : Input => x.state (x.b+1)
  let X := fun x : Input => (x.data,v x)
  let l := fun x : Input => cube x.n
  have g := given
  have hs : ShortTable Input.size v := ShortTable.ofBound
    (Small.pow2 (g.B.poly.add (.const 2))) (fun _ => state_bound _ _ (Nat.le_refl _))
  have sk := ShortRows.cube g.N.poly
  have hv := ((Fast.id (n := Input.size) X).snd.member l).read (hs.pull Sigma.fst) (sk.arg X)
  have he := hv.isub ((Known.int _ 2).imul ((g.B.pow2.cast.attach v).member l))
  apply states.save
  apply (g.N.cube.attach v).support sk (rate_small g.N.poly) (fun _ => nodup_cube _)
  exact he.change fun _ => by simp only [Int.natCast_pow]; rfl

end Input

end MSSC
