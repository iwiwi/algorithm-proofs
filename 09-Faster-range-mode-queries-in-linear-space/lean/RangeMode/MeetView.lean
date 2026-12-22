module

public import RangeMode.MeetAtlas

@[expose] public section

namespace RangeMode.Meet
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Atlas

def row (a : Atlas) := a.Z^17
def stride (a : Atlas) := a.seeds*a.row
def words (a : Atlas) := 1+(5*a.r+1)*a.stride

def write (a : Atlas) (l : Items) : Mem :=
  append 1 (fun _ => a.e l.n)
    (pack a.stride fun e => pack a.row fun s => (a.index e).write l s)

def selectE (m m' : Mem) := max (m 0).toNat (m' 0).toNat

def atSeed (a : Atlas) (m : Mem) (e s : Nat) :=
  view (view (view m 1) (e*a.stride)) (s*a.row)

def query (a : Atlas) (m m' : Mem) (s : Nat) (f : Vec) :=
  let e := selectE m m'
  Work.charge 128 ((a.index e).query (a.atSeed m e s) (a.atSeed m' e s) f)

theorem atSeed_ok {a : Atlas} {l : Items} {m : Mem} {e s : Nat}
    (hm : Agrees a.words m (a.write l)) (he : e ≤ 5*a.r) (hs : s < a.seeds) :
    Agrees (a.index e).words (a.atSeed m e s) ((a.index e).write l s) :=
  fun _ hi => pack_at (pack_at (right_part hm) (Nat.lt_succ_of_le he)) hs _
    (Nat.lt_of_lt_of_le hi (a.index e).words_le)

def quote (a : Atlas) (l r : Items) (s : Nat) :=
  128*a.t + (a.shape l r).quote l r s

theorem query_ok {a : Atlas} {l r : Items} {m m' : Mem} {s : Nat}
    (hm : Agrees a.words m (a.write l)) (hm' : Agrees a.words m' (a.write r))
    (hl : a.small l) (hr : a.small r) (hs : s < a.seeds) (f : Vec) :
    let out := a.query m m' s f
    a.t*out.time ≤ 16384*a.quote l r s ∧
      ∀ k < l.n, r.has (l.token k) → f (l.key k) ≤ f out.val := by
  have hu : selectE m m' = max (a.e l.n) (a.e r.n) := by
    rw [selectE,left_part hm _ (by decide),left_part hm' _ (by decide)]; rfl
  have he := Nat.max_le.mpr ⟨e_le hl,e_le hr⟩
  have ha := atSeed_ok hm he hs
  have hb := atSeed_ok hm' he hs
  simp only [query,hu,Work.charge]
  refine ⟨?_,fun _ hk h => Shape.exact_item ha hb (left hl hr) f hk h⟩
  rw [Nat.mul_add,quote,Nat.mul_add 16384]
  exact Nat.add_le_add (by rw [Nat.mul_comm]; exact Nat.le_mul_of_pos_left _ (by decide))
    (Shape.query_cost ha hb (left hl hr) f)

theorem words_le (a : Atlas) : a.words ≤ a.Z^25 := by
  have he : 5*a.r+1 ≤ a.Z := by
    have ht : 8*a.r ≤ a.t := (a.index 0).tall
    have hx : a.t < a.Z := Nat.lt_two_pow_self
    omega
  have hh : a.stride = a.Z^23 := by rw [stride,seeds,row,← Nat.pow_add]
  have hl := Nat.mul_le_mul_right (a.Z^23) he
  rw [← Nat.pow_succ',show (23:Nat).succ = 24 by decide] at hl
  have hw : 2 ≤ a.Z := Nat.le_trans (by decide : 2 ≤ 32) (a.index 0).wide
  have := Nat.mul_le_mul_left (a.Z^24) hw
  have : 0 < a.Z^24 := Nat.pow_pos a.zp
  rw [Nat.pow_succ,words,hh]; omega

end Atlas

end RangeMode.Meet
