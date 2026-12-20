module

public import Interval.LiveRotation

@[expose] public section

namespace Interval.Live
open Direct
open Direct.Rope
variable {τ : Domain}

namespace RAM

variable {h : Heap τ} {l r : Rope τ} {t : Table τ}

def cutL {l : Rope τ} {h : Heap τ} (k : Point τ) (p : R h l) : M h (Rope.before k l) := by
  cases l with
  | run => exact .pure p
  | node _ _ _ x l r =>
    let ⟨a,b⟩ := branches p
    rw [Rope.before]
    split
    · exact (cutL k a).budget (by dsimp only; omega)
    · split
      · let ⟨_,i,c⟩ := cutL k b
        exact (joining x (a.up i) c).pre i (by dsimp only; omega)
      · exact .pure a

def cutR {l : Rope τ} {h : Heap τ} (k : Point τ) (p : R h l) : M h (Rope.after k l) := by
  cases l with
  | run => exact .pure p
  | node _ _ _ x l r =>
    let ⟨a,b⟩ := branches p
    rw [Rope.after]
    split
    · exact (cutR k b).budget (by dsimp only; omega)
    · split
      · let ⟨_,i,c⟩ := cutR k a
        exact (joining x c (b.up i)).pre i (by dsimp only; omega)
      · exact .pure b

def merging (k : Point τ) (a : R h l) (b : R h r) : M h (Live.merge k l r) := by
  simp only [Live.merge]
  split
  · split
    · exact .pure a
    · rename_i x _
      let ⟨_,i,c⟩ := cutR x b
      exact (joining x (a.up i) c).pre i (by dsimp only; omega)
  · exact (joining k a b).budget (by dsimp only; omega)

def dyeL (p : T h t) (v : Value τ) : M h (dyeEnd t v) := by
  simp only [dyeEnd]
  split
  · exact .pure (flat _ _)
  · rename_i x _
    let ⟨_,i,c⟩ := cutL x p.mask
    exact (merging x c (flat _ (some v))).pre i (by dsimp only; omega)

def dyeR (p : T h t) (v : Value τ) : M h (dyeStart t v) := by
  simp only [dyeStart]
  split
  · exact .pure (flat _ _)
  · rename_i x _
    let ⟨_,i,c⟩ := cutR x p.mask
    exact (merging x (flat _ (some v)) c).pre i (by dsimp only; omega)

variable {u v : Table τ}

def spreading (k : Point τ) (a : T h u) (b : T h v) (x : Value τ) :
    M h (spread k u v x) := by
  let ⟨_,i,p⟩ := dyeL a x
  let ⟨_,j,q⟩ := dyeR (b.up i) x
  exact (merging k (p.up j) q).pre (i.add j) (by simp only [spread]; omega)

def masking (k : Point τ) (a : T h u) (b : T h v) : M h (joinMask k u v) := by
  simp only [joinMask]
  generalize (if sameTag u.full.edge (front v.full).1 then pick u.mask.edge (front v.mask).1 else none) = value
  cases value with
  | none => exact (merging k a.mask b.mask).budget (by dsimp only; omega)
  | some x => exact (spreading k a b x).budget (by dsimp only; omega)

abbrev MadeT (h : Heap τ) (z : Built τ) := Run h (3*z.steps) (fun g => T g z.out)

def fusing (k : Point τ) (a : T h u) (b : T h v) : MadeT h (fuse k u v) := by
  let ⟨_,i,p⟩ := merging k a.full b.full
  let ⟨_,j,q⟩ := masking k (a.up i) (b.up i)
  exact ⟨_,(i.add j).weaken (by simp only [fuse]; omega),⟨q,p.up j⟩⟩

end RAM
end Interval.Live
