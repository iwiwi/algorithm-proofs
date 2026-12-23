module

public import Convolution.Witness.Order

@[expose] public section
set_option autoImplicit false

/-! Compiled sequential scans, costed independently of the main program.
The size witness b for unpacking is used only for the bit-length proof. -/

namespace MSSC.Witness

theorem short_rows {I : Type} {n b : I → Nat} {l : I → List Int}
    (hb : Poly n b) (h : ∀ i a, a ∈ l i → a.natAbs < 2^b i) :
    ShortRows n l := by
  unfold ShortRows
  apply Small.int
  exact ((Small.pow2 hb).reindex Sigma.fst).le fun p => Nat.le_of_lt (h _ _ p.2.property)

theorem short_zip {I : Type} {n : I → Nat} {u : I → List Nat} {v : I → List Int}
    (hu : ShortRows n u) (hv : ShortRows n v) : ShortRows n (fun i => (u i).zip (v i)) := by
  let l i := (u i).zip (v i)
  have h₀ := Small.reindex hu (fun p : AtList l => ⟨p.1,p.2.val.1,(List.of_mem_zip p.2.property).1⟩)
  have h₁ := Small.reindex hv (fun p : AtList l => ⟨p.1,p.2.val.2,(List.of_mem_zip p.2.property).2⟩)
  exact Small.pair h₀ h₁

structure Start where
  n : Nat
  b : Nat
  f : List Int
  g : List Int
  hf : BlockFits n b f
  hg : BlockFits n b g

namespace Start

def size (x : Start) := x.n+x.b
def raw (x : Start) := (x.n,x.b,x.f,x.g)
def packed (x : Start) := (x.n,x.n+x.b,left x.n x.f,right x.n x.g)

def dimension : Param size raw n :=
  ⟨(Fast.id _).fst,(Poly.base _).mono (fun _ => Nat.le_add_right ..)⟩
def precision : Param size raw b :=
  ⟨(Fast.id _).snd.fst,(Poly.base _).mono (fun _ => Nat.le_add_left ..)⟩

def paired :
    Batch size raw (fun x => (List.range (2^x.n)).zip x.f) (fun x => 2^x.n) := by
  have h := Batch.range dimension.pow2
  have hu := (Fast.id (n:=size) raw).snd.snd.fst
  refine ⟨(h.code.both (hu.work _)).thenDo ((Work.zip _ _).budget ?_),?_⟩
  · exact h.count.add ((Poly.const _).within _)
  · exact .by_le fun _ => by simp; omega

def prepare : Work size raw packed (fun x => 2^x.n) := by
  have r := dimension.pow2
  have sf : ShortRows size f := short_rows precision.poly (fun x => x.hf.2)
  have sg : ShortRows size g := short_rows precision.poly (fun x => x.hg.2)
  let l x := (List.range (2^n x)).zip x.f
  have hz := (short_zip (ShortRows.range r.small) sf).arg raw
  have ha := ((r.cast.member l).imul hz.snd).iadd hz.fst.cast
  have hx := paired.map (f := fun x p => radix x.n * p.2 + (p.1 : Int)) ha.fast
  have hb := (r.cast.member g).imul (sg.arg raw)
  have hy := ((Fast.id (n:=size) raw).snd.snd.snd.work (fun x => 2^x.n)).eachFast
    (f := fun (x : Start) u => radix x.n * u) (.by_le fun x => Nat.le_of_eq x.hg.1) hb.fast
  exact (dimension.fast.work _).both
    (((dimension.add precision).fast.work _).both (hx.code.both hy))

theorem runs :
    ∃ e, ∀ (n b : Nat) (f g : List Int), BlockFits n b f → BlockFits n b g →
    Time prepare.program (arrays n b f g) (arrays n (n+b) (left n f) (right n g))
      ((n+b+2)^e * (2^n+1)) := by
  obtain ⟨e,he⟩ := prepare.realized
  refine ⟨e,?_⟩
  intro n b f g hf hg
  let x : Start := ⟨n,b,f,g,hf,hg⟩
  have h : fits x.raw (arrays n b f g) := fits_pair (fits_nat.mpr rfl)
    (fits_pair (fits_nat.mpr rfl) (fits_pair ⟨_,rfl,Linked.map_int _⟩ ⟨_,rfl,Linked.map_int _⟩))
  obtain ⟨w,hw,hr⟩ := he x _ h
  obtain ⟨_,_,rfl,hn,_,_,rfl,hb,_,_,rfl,hl,hu⟩ := hw
  rw [fits_nat.mp hn,fits_nat.mp hb,ints_exact hl,ints_exact hu] at hr
  exact hr

end Start

structure Finish where
  n : Nat
  b : Nat
  z : List Int
  hz : BlockFits n (n+b+1) z

namespace Finish

def size (x : Finish) := x.n+x.b
def raw (x : Finish) := (x.n,x.z)
def results (x : Finish) := (high x.n x.z,low x.n x.z)

def recover : Work size raw results (fun x => 2^x.n) := by
  have d : Param size raw n :=
    ⟨(Fast.id _).fst,(Poly.base _).mono (fun _ => Nat.le_add_right ..)⟩
  have hl : Within size (fun x => x.z.length) (fun x => 2^x.n) :=
    .by_le fun x => Nat.le_of_eq x.hz.1
  have hs : ShortRows size z := short_rows ((Poly.base size).add (.const 1)) (fun x => x.hz.2)
  have h := hs.arg raw
  have r := d.pow2.cast.member z
  have l := (Fast.id (n:=size) raw).snd.work (fun x => 2^x.n)
  exact (l.eachFast (f := fun (x : Finish) v => v / radix x.n) hl (h.idiv r).fast).both
    (l.eachFast (f := fun (x : Finish) v => v % radix x.n) hl (h.imod r (fun _ => radix_pos _)).fast)

theorem runs :
    ∃ e, ∀ (n b : Nat) (z : List Int), BlockFits n (n+b+1) z →
    Time recover.program (.pair (.num n) (array z)) (.pair (array (high n z)) (array (low n z)))
      ((n+b+2)^e * (2^n+1)) := by
  obtain ⟨e,he⟩ := recover.realized
  refine ⟨e,?_⟩
  intro n b z hz
  let x : Finish := ⟨n,b,z,hz⟩
  have h : fits x.raw (.pair (.num n) (array z)) :=
    fits_pair (fits_nat.mpr rfl) ⟨_,rfl,Linked.map_int _⟩
  obtain ⟨w,⟨_,_,rfl,ha,hb⟩,hr⟩ := he x _ h
  rw [ints_exact ha,ints_exact hb] at hr
  exact hr

end Finish
end MSSC.Witness
