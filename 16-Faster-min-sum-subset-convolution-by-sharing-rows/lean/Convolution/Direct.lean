module

public import Convolution.Solve

@[expose] public section
set_option autoImplicit false

/-! Small-input branch. The direct algorithm and its full 3^n work bound
hold in every dimension. Only the comparison with the smaller rate uses
the fixed cutoff. -/

namespace MSSC.Input

def score (x : Input) (z : Pair) : Nat :=
  (x.f z.1 + x.g z.2 + (2:Int)^x.b + (2:Int)^x.b).toNat

def best (x : Input) (s : Mask) := select (splits s) (s,s) x.score

theorem best_spec (x : Input) (s : Mask) (hs : s.length = x.n) :
    x.f (x.best s).1 + x.g (x.best s).2 = x.solve s := by
  obtain ⟨hm,hl⟩ := select_spec (splits_pos s) (s,s) x.score
  obtain ⟨⟨a,b,hc,he⟩,h⟩ := x.correct.2 s hs
  have hu := h _ _ (cut_of_mem hm)
  have ht : x.score (x.best s) ≤ x.score (a,b) := hl _ hc.mem
  have := (shifted_range (x.smallF a)).1
  have := (shifted_range (x.smallG b)).1
  simp only [score] at ht
  unfold best at *
  omega

def direct : Work Input.size Input.data (fun x => encode x.n x.solve) (fun x => 3^x.n) := by
  let l := fun x : Input => cube x.n
  let z := fun p : AtList l => splits p.2.val
  let X := fun p : AtList l => (p.1.data,p.2.val)
  let N := fun p : AtList l => p.1.size
  have g := given
  have hs := (ShortRows.cube g.N.poly).arg Input.data
  have hz := ShortRows.splits hs.small
  have hu := hz.arg X
  have hf := g.F.member l
  have hg := g.G.member l
  have ht := (g.B.pow2.cast.member l).member z
  have ho := (((((hf.member z).read hu.fst).iadd ((hg.member z).read hu.snd)).iadd ht).iadd ht).toNat
  have hm : Work N X (fun p => p.1.best p.2.val) (fun p => 2^pop p.2.val) := by
    apply hs.splits.minimize (c := fun _ => 1) (f := fun p => p.1.score) hz
      (.pow2 (hs.small.length.mono (fun _ => pop_le _))) (hs.pair hs) _ _ (.by_le fun _ => by simp)
    · exact ho.fast.change fun _ => by simp only [score, Int.natCast_pow]; rfl
    · simpa only [score, Int.natCast_pow, show ((2:Nat):Int) = (2:Int) by rfl, id] using ho.small
  have hb : Small N (fun p => p.1.best p.2.val) :=
    hz.at_mem fun p => (select_spec (splits_pos _) _ _).1
  let v := fun p : AtList l => p.1.best p.2.val
  have hw := (Fast.id (n := N) (fun p => (X p,v p))).snd.see hb
  have he := ((hf.attach v).read hw.fst).iadd ((hg.attach v).read hw.snd)
  have h := (g.N.fast.cube g.N.poly).code.weaken (b := fun x => 3^x.n)
    (fun _ => Nat.pow_le_pow_left (by decide) _)
  apply h.collect (f := Input.solve) (w := fun _ s => 2^pop s)
  · exact (hm.save (he.fast.work _)).change fun p => best_spec _ _ (mem_cube.mp p.2.property)
  · simp only [mass_add,cube_power,mass_const,length_cube,Nat.mul_one]
    exact (Within.refl _ _).add (.by_le fun _ => Nat.pow_le_pow_left (by decide) _)

end MSSC.Input
