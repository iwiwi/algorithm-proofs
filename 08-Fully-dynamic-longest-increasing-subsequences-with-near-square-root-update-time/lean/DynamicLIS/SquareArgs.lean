module

public import DynamicLIS.SquareRegion

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace DynamicLIS.Square.Dual
open Machine

variable {K : Type} {x y z v p q : Value K} {h g : Heap K} {a c : Code}
  {i j k m n W t u b : Nat} {ed : Edit K} {ws xs ys part : List K} {A : K}
  {f d r w : Ref K} {last : Bool}

variable {R S T U : Region K} {D E : Store K}

theorem bool_fit (hw : 0<W) (last : Bool) : Machine.Fits W (Value.ofBool last : Value K) := by
  cases last <;> simp [Value.ofBool,Machine.Fits] <;> omega

theorem Rep.bool (R : Region K) (hc : Clean W R.heap) (hw : 0<W) (flag : Bool) :
    Rep W ⟨R.heap,.ofBool flag⟩ (.ofBool flag) :=
  ⟨⟨hc,(reg_bool _ _).sized (bool_fit hw flag)⟩,reg_bool _ _⟩

def atom : Option K → Ref K
  | some key => .key key
  | none => .num 0

theorem atom_ok (h : Heap K) (v : Option K) :
    At h (atom v) (opt v) ∧ Machine.Fits W (opt v) := by
  cases v with
  | some => exact ⟨.key _,trivial⟩
  | none => exact ⟨.num _,Value.fits_nat.mpr (Nat.zero_le _)⟩

def Region.withEdit (R : Region K) (ed : Edit K) :=
  let sub : Region K := ⟨R.heap,.ofBool (isSub ed)⟩
  let E := (sub.cons (.num (rankOf ed))).cons (atom (valueOf ed))
  Region.cons ⟨E.heap,R.root⟩ E.root

theorem Rep.withEdit (hr : Rep W R x) (hw : 0<W) (hi : rankOf ed≤W) :
    Rep W (R.withEdit ed) (.pair (editArg ed) x) := by
  have a := (Rep.bool R hr.safe.1 hw (isSub ed)).code hi
  obtain ⟨ha,hf⟩ := atom_ok (W:=W) (R.heap.push (.num (rankOf ed)) (.ofBool (isSub ed)))
    (valueOf ed)
  have z := a.cons ha hf
  have h := (R.heap.keeps (.num (rankOf ed)) (.ofBool (isSub ed))).trans
    (Heap.keeps _ (atom (valueOf ed)) (.ptr R.heap.used))
  exact (hr.keep h z.safe.1).cons z.data z.fits

theorem Rep.withLength (hr : Rep W R x) (hw : 0<W) (hi : rankOf ed≤W)
    (hk : Rep W S (.nat k)) :
    Rep W ((R.cons S.root).withEdit ed) (stepArg ed k x) := by
  rw [hk.nat.1]
  exact (hr.code hk.nat.2).withEdit hw hi

def Region.withPacket (R : Region K) (flag cap words : Ref K) : Region K :=
  ((Region.cons ⟨R.heap,words⟩ cap).cons flag).cons R.root

theorem Rep.withPacket (hr : Rep W R x) (hw : 0<W) (hb : b≤W)
    (ha : Rep W ⟨R.heap,r⟩ (letters ws.reverse)) :
    Rep W (R.withPacket (.ofBool last) (.num b) r) (backupArg x last b ws) := by
  have g := (ha.code hb).cons (reg_bool _ last) (bool_fit hw last)
  have h := (R.heap.keeps (.num b) r).trans
    (Heap.keeps _ (.ofBool last) (.ptr R.heap.used))
  exact g.cons (hr.data.keep h) hr.fits

theorem edit_rank (he : ed.legal n ws) : rankOf ed≤n := by
  cases ed <;> simp only [rankOf,Edit.legal] at * <;> omega

theorem edit_mono (he : ed.legal n ws) (hn : n≤m) : ed.legal m ws := by
  cases ed <;> simp only [Edit.legal] at * <;> omega

end DynamicLIS.Square.Dual
