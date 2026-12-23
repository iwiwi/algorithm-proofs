module

public import Convolution.Cover.Dispatch
public import Convolution.Rate.Work

@[expose] public section
set_option autoImplicit false

/-! Scan the polynomial box of allocations. All the tests, including
the six binomial coefficients of the combined frequency, are performed
by short computations. -/

namespace MSSC

variable {A B I J : Type} [Model A] [Model B] {n d r : I → Nat} {x : I → A} {u : I → Allocation}
  {t : I → Profile} {f : I → Block}

structure Specified (n : I → Nat) (x : I → A) (t : I → Block) where
  a : Param n x (fun i => (t i).a)
  b : Param n x (fun i => (t i).b)
  c : Param n x (fun i => (t i).c)
  X : Param n x (fun i => (t i).x)
  Y : Param n x (fun i => (t i).y)
  Z : Param n x (fun i => (t i).z)

namespace Specified

def pull (h : Specified n x f) (p : J → I) :
    Specified (fun j => n (p j)) (fun j => x (p j)) (fun j => f (p j)) :=
  ⟨h.a.pull p,h.b.pull p,h.c.pull p,h.X.pull p,h.Y.pull p,h.Z.pull p⟩

def attach (h : Specified n x f) (v : I → B) : Specified n (fun i => (x i,v i)) f :=
  ⟨h.a.attach v,h.b.attach v,h.c.attach v,h.X.attach v,h.Y.attach v,h.Z.attach v⟩

def member (h : Specified n x f) (l : I → List B) :
    Specified (fun j : AtList l => n j.1) (fun j => (x j.1,j.2.val)) (fun j => f j.1) :=
  (h.pull Sigma.fst).attach _

def N (h : Specified n x f) : Param n x (fun i => (f i).n) := (h.a.add h.b).add h.c
def dSize (h : Specified n x f) : Param n x (fun i => (f i).d) := (h.X.add h.Y).add h.Z
def count (h : Specified n x f) : Known n x (fun i => (f i).count) := h.N.binom h.dSize
def freq (h : Specified n x f) : Known n x (fun i => (f i).freq) :=
  ((h.a.binom h.X).mul (h.b.binom h.Y)).mul (h.c.binom h.Z)
def copies (h : Specified n x f) : Known n x (fun i => (f i).copies) :=
  (((Known.nat _ 2).mul h.N.known).add (.nat _ 1)).mul ((h.count.div h.freq).add (.nat _ 1))

end Specified

def Param.triples (h : Param n x d) (r : I → Nat) :
    Batch n x (fun i => MSSC.triples (d i)) r := by
  have he := h.add (.const _ 1)
  have g := (Batch.range he.known).grow (he.poly.within r)
  apply g.cross (g.cross g ?_) ?_
  · simp only [List.length_range]
    exact (he.poly.mul he.poly).within _
  · simp only [length_cross,List.length_range]
    exact (he.poly.mul (he.poly.mul he.poly)).within _

def Param.box (h : Param n x d) (r : I → Nat) :
    Batch n x (fun i => MSSC.box (d i)) r := by
  have g := h.triples r
  apply g.cross g
  have he := h.poly.add (.const 1)
  have hl := he.mul (he.mul he)
  simp only [MSSC.triples,length_cross,List.length_range]
  exact (hl.mul hl).within _

theorem Poly.slack (h : Poly n d) (l : Nat) : Poly n (fun i => Block.slack (d i) l) := by
  induction l with
  | zero => exact (((Poly.const 2).mul h).add (.const 1)).mul (.const 2)
  | succ l ih =>
    let q := h.add (.const 1)
    exact (q.pow 6).mul (((q.mul q).mul q).mul (ih.mul ih))

namespace Specified

def cushion (h : Specified n x f) : Param n x (fun i => (f i).cushion) :=
  let v := h.N.add (.const _ 1)
  (v.mul v).mul v

def first (h : Specified n x f) (hu : Fast n x u) (hv : ∀ i, u i ∈ box (f i).n) :
    Specified n x (fun i => firstBlock (u i)) :=
  ⟨⟨hu.fst.fst,h.N.poly.mono fun i => (block_shape (hv i)).1⟩,
   ⟨hu.fst.snd.fst,h.N.poly.mono fun i => (block_shape (hv i)).2.1⟩,
   ⟨hu.fst.snd.snd,h.N.poly.mono fun i => (block_shape (hv i)).2.2.1⟩,
   ⟨hu.snd.fst,h.N.poly.mono fun i => (block_shape (hv i)).2.2.2.1⟩,
   ⟨hu.snd.snd.fst,h.N.poly.mono fun i => (block_shape (hv i)).2.2.2.2.1⟩,
   ⟨hu.snd.snd.snd,h.N.poly.mono fun i => (block_shape (hv i)).2.2.2.2.2⟩⟩

def last (h : Specified n x f) (hf : Specified n x (fun i => firstBlock (u i))) :
    Specified n x (fun i => (f i).lastBlock (u i)) :=
  ⟨h.a.sub hf.a,h.b.sub hf.b,h.c.sub hf.c,h.X.sub hf.X,h.Y.sub hf.Y,h.Z.sub hf.Z⟩

def good (h : Specified n x f) (hu : Fast n x u) (hv : ∀ i, u i ∈ box (f i).n) :
    Fast n x (fun i => (f i).good (u i)) := by
  have a := h.first hu hv
  have b := h.last a
  have he := a.N.known.eq (h.N.div 2).known
  have hn := (a.N.add b.N).known.eq h.N.known
  have hd := (a.dSize.add b.dSize).known.eq h.dSize.known
  exact ((he.and hn).and hd).and (h.freq.le (h.cushion.known.mul (a.freq.mul b.freq)))

def allocations (h : Specified n x f) (r : I → Nat) :
    Batch n x (fun i => (f i).allocations) r :=
  (h.N.box r).filter (f := fun i => (f i).good)
    ((h.member _).good (Fast.id _).snd (fun z => z.2.property))

end Specified

namespace Planned

def frame (h : Planned n x t) : Specified n x (fun i => (t i).frame) :=
  ⟨h.a,h.b,h.c,h.xRank,h.y,h.z⟩

theorem tax (h : Planned n x t) : Poly n (fun i => (t i).tax) :=
  (h.N.poly.slack 2).mul ((Poly.const 8192).mul h.cushion.poly)

theorem within (h : Planned n x t) :
    Within n (fun i => (t i).masks.length * chartRate (t i)) (fun i => rate (t i).n) :=
  .ofFactor h.tax fun _ => Profile.masks_bound _

end Planned
end MSSC
