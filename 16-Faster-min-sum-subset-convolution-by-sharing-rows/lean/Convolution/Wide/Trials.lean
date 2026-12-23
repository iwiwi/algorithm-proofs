module

public import Convolution.Wide.Room

@[expose] public section
set_option autoImplicit false
set_option cleanup.letToHave false

/-! Calling the short-input machine with the two possible carries.
Each call includes every input scan, table transformation and score. -/

namespace MSSC.Wide

structure Have {I A : Type} [Model A] (n k : I → Nat) (x : I → A) (q : I → Query) where
  room : Shelf n (fun i => (q i).n) k
  get : Fast n x (fun i => (q i).data)
  bit : Small n (fun i => (q i).b)
  width : Within n (fun i => (q i).b) k
  bound : ∀ i, (q i).bounded

namespace Have

variable {A B I J : Type} [Model A] [Model B] {n k L c : I → Nat}
    {x : I → A} {q : I → Query} {v : I → Table}

def pull (h : Have n k x q) (f : J → I) :
    Have (fun j => n (f j)) (fun j => k (f j)) (fun j => x (f j)) (fun j => q (f j)) :=
  ⟨h.room.pull f,h.get.pull f,h.bit.reindex f,h.width.reindex f,fun _ => h.bound _⟩

def attach (h : Have n k x q) (u : I → B) :
    Have n k (fun i => (x i,u i)) q :=
  ⟨h.room,h.get.attach _,h.bit,h.width,h.bound⟩

def member (h : Have n k x q) (l : I → List B) :
    Have (fun z : AtList l => n z.1) (fun z => k z.1)
      (fun z => (x z.1,z.2.val)) (fun z => q z.1) :=
  (h.pull Sigma.fst).attach _

def dim (h : Have n k x q) : Param n x (fun i => (q i).n) := ⟨h.get.fst,h.room.dim⟩

def table (h : Have n k x q) (hl : Known n x L) (hc : Known n x c)
    (hv : Fast n x v) (w : ∀ i a, (v i a).natAbs ≤ 2^(q i).b) :
    Work n x (fun i => residues (q i).n (L i) (c i) (v i)) (fun i => peakRate (q i).n) := by
  let l i := cube (q i).n
  have m := (hv.member l).get ((ShortRows.cube h.room.dim).arg _)
  have a := Long.read m (fun _ => w ..) (h.width.reindex Sigma.fst)
  apply Long.fill h.dim h.room.pos h.room.pay
  exact (a.mod (hl.cast.member l)).add (.short (hc.cast.member l) _)

def call (h : Have n k x q) (hl : Known n x L) (hc : Known n x c)
    (hp : ∀ i, 0 < L i) (hw : ∀ i, c i ≤ L i) :
    Certified (Act n (fun i => pace (q i).n) x (fun i => (reduced (q i) (L i) (c i)).result) (fun i => peakRate (q i).n))
      (ShortTable n (fun i => (reduced (q i) (L i) (c i)).result)) := by
  let y := h.get.snd.snd
  have b := hl.bitSize.add (.const _ 1)
  have f := h.table hl (.nat _ 0) y.fst (fun i a => (h.bound i a).1)
  have g := h.table hl (.nat _ 0) y.snd.fst (fun i a => (h.bound i a).2.1)
  have z := h.table hl hc y.snd.snd (fun i a => (h.bound i a).2.2)
  exact peakQueryFromData (q := fun i => reduced (q i) (L i) (c i)) h.room.dim b.poly
    (fun i => reduced_bound (hp i) (hw i))
    ((h.dim.fast.work _).both ((b.fast.work _).both (f.both (g.both z))))

def trial (h : Have n k x q) (hl : Known n x L) (hp : ∀ i, 0 < L i) :
    Certified (Act n (fun i => pace (q i).n) x (fun i => counts (q i) (L i)) (fun i => peakRate (q i).n))
      (ShortTable n (fun i => counts (q i) (L i))) := by
  obtain ⟨a,sa⟩ := h.call hl (.nat _ 0) hp (fun _ => Nat.zero_le _)
  obtain ⟨b,sb⟩ := h.call hl hl hp (fun _ => Nat.le_refl _)
  let v i := ((reduced (q i) (L i) 0).result,(reduced (q i) (L i) (L i)).result)
  let l i := cube (q i).n
  let X i := (x i,v i)
  have hd : Param n X (fun i => (q i).n) := ⟨h.dim.fast.attach _,h.room.dim⟩
  have hs := ShortRows.cube h.room.dim
  have hu := (Fast.id (n := n) X).snd.member l
  have hw := hs.arg X
  refine ⟨(a.both b).saveLocal ?_,(sa.add sb).wrap l⟩
  apply Work.weaken _ (fun i => cube_peak (q i).n)
  apply (hd.fast.cube hd.poly).support hs hd.pow2.small (fun _ => nodup_cube _)
  exact (Known.mk (hu.fst.get hw) ((sa.pull Sigma.fst).read _)).iadd
    ⟨hu.snd.get hw,(sb.pull Sigma.fst).read _⟩

def points (h : Have n k x q) (hl : Known n x L) (hp : ∀ i, 0 < L i) :
    Certified (Act n (fun i => pace (q i).n) x (fun i => score (q i) (L i)) (fun i => peakRate (q i).n))
      (Small n (fun i => score (q i) (L i))) := by
  obtain ⟨a,sa⟩ := h.trial hl hp
  let l i := cube (q i).n
  let v i := counts (q i) (L i)
  let X i := (x i,v i)
  have hd : Param n X (fun i => (q i).n) := ⟨h.dim.fast.attach _,h.room.dim⟩
  have hu := (Fast.id (n := n) X).snd.member l
  have k₀ : Known (fun z : AtList l => n z.1) (fun z => (X z.1,z.2.val))
      (fun z => v z.1 z.2.val) :=
    ⟨hu.get ((ShortRows.cube hd.poly).arg _),(sa.pull Sigma.fst).read _⟩
  have s : Small n (fun i => total (l i) (v i)) :=
    Small.sum (xs := l) (by simp only [l,length_cube]; exact hd.pow2.small) k₀.small
  have t := (hd.fast.cube hd.poly).total (f := v) hd.pow2.small k₀
  exact ⟨a.saveLocal ((t.weaken (fun i => cube_peak (q i).n)).finish
    ((Fast.id _).see s).toNat.fast),s.toNat⟩

end Have
end MSSC.Wide
