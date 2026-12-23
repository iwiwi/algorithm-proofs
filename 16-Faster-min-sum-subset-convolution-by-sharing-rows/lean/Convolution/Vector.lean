module

public import Convolution.MaskCode

@[expose] public section
set_option autoImplicit false

/-! Computation on polynomial-length records. -/

namespace MSSC
variable {A B C D I : Type} [Model A] [Model B] [Model C] [Model D] {n : I → Nat} {x : I → A} {xs : I → List B} {ys : I → List C}

def Known.byCons [Sized B] [Sized C] {u : I → B} (f : List B → C)
    (h : Known n x xs) (defaultB : Known n x u) (base : Known n x (fun _ => f []))
    (size : ∀ {J : Type} {m : J → Nat} {l : J → List B},
      Small m l → Small m (fun j => f (l j)))
    (step : ∀ {J E : Type} [Model E] {m : J → Nat} {w : J → E} {a : J → B} {l : J → List B},
      Known m w a → Known m w (fun j => f (l j)) → Known m w (fun j => f (a j :: l j))) :
    Known n x (fun i => f (xs i)) := by
  let r i := (xs i).length
  let y i j := (xs i).drop (r i-j)
  let s i j := f (y i j)
  let X := fun p : Tick r => (x p.1,p.2.val,s p.1 p.2.val)
  let N := fun p : Tick r => n p.1
  have pr := h.small.length
  have hr := h.length
  have h0 : Fast n x (fun i => s i 0) :=
    base.fast.change fun i => by simp [s,y,r]
  have hj : Known N X (fun p => p.2.val) := (Fast.id _).snd.fst.nat pr.tick
  have hv := (hr.tick r s).sub hj
  have hw := hv.sub (.nat _ 1)
  have pl : Poly N (fun p => r p.1 - p.2.val) :=
    (pr.reindex Sigma.fst).mono (fun _ => Nat.sub_le _ _)
  have hl : Known N X (fun p => y p.1 p.2.val) := (h.tick r s).drop hv.fast pl
  have hb := (h.tick r s).nth hw.fast (pl.mono fun _ => Nat.sub_le _ _) (defaultB.tick r s)
  have hh : Known N X (fun p => f (y p.1 p.2.val)) :=
    (Fast.id _).snd.snd.see (size hl.small)
  have he : ∀ p : Tick r, y p.1 (p.2.val+1) =
      (xs p.1).getD (r p.1-p.2.val-1) (u p.1) :: y p.1 p.2.val := by
    intro p
    have lt := p.2.isLt
    have lm : r p.1-p.2.val-1 < (xs p.1).length := by change _ < r p.1; omega
    unfold y
    rw [show r p.1 - (p.2.val+1) = r p.1-p.2.val-1 by omega,List.drop_eq_getElem_cons lm,
      List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lm]
    simp only [Option.getD_some,show r p.1-p.2.val-1+1 = r p.1-p.2.val by omega]
  have hs : Fast N X (fun p => s p.1 (p.2.val+1)) :=
    (step hb hh).fast.change fun p => congrArg f (he p).symm
  exact ((Fast.iterate s hr.fast pr h0 hs).change fun i => by simp [s,y,r]).see (size h.small)

def Known.sum {l : I → List Int} (h : Known n x l) :
    Known n x (fun i => (l i).sum) := by
  apply Known.byCons List.sum h (.int _ 0) (.int _ 0)
  · intro J m l hl
    simpa only [total, List.map_id] using
      Small.sum (xs := l) (g := fun _ => id) hl.length.small hl.items
  · intro J E _ m w u l hu hv
    exact (hu.iadd hv).change fun _ => by simp

def Known.total [Sized B] {f : I → B → Int} (h : Known n x xs)
    (hf : Known (fun p : AtList xs => n p.1) (fun p => (x p.1,p.2.val))
      (fun p => f p.1 p.2.val)) :
    Known n x (fun i => MSSC.total (xs i) (f i)) := (h.map (f := f) hf).sum

def Known.zipWith [Sized B] [Sized C] [Sized D] {b : I → B} {c : I → C}
    (h : Known n x xs) (g : Known n x ys) (hb : Known n x b) (hc : Known n x c)
    (f : B → C → D)
    (step : ∀ {J E : Type} [Model E] {m : J → Nat} {w : J → E} {a : J → B} {b : J → C},
      Known m w a → Known m w b → Known m w (fun j => f (a j) (b j))) :
    Known n x (fun i => (xs i).zipWith f (ys i)) := by
  have hz := h.zip g hb hc
  have a := hz.small.items
  have v := (ShortRows.arg a x)
  apply (hz.map (f := fun _ u => f u.1 u.2) (step v.fst v.snd)).change
  intro i
  apply List.ext_getElem (by simp)
  intro j _ _
  simp

/-- Numeric order on masks of a fixed length. -/
def ordinal : Mask → Nat
  | [] => 0
  | b::s => 2 * ordinal s + if b then 1 else 0

theorem ordinal_lt (s : Mask) : ordinal s < 2^s.length := by
  induction s with
  | nil => decide
  | cons x s ih => cases x <;> simp [ordinal,Nat.pow_succ] <;> omega

theorem ordinal_inj {a b : Mask} (h : a.length = b.length) (e : ordinal a = ordinal b) :
    a = b := by
  induction a generalizing b with
  | nil => simpa using h.symm
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      cases x <;> cases y <;> simp [ordinal] at e <;> try omega
      all_goals simp [ih h (by omega)]

def Known.ordinal {a : I → Mask} (h : Known n x a) :
    Known n x (fun i => MSSC.ordinal (a i)) := by
  apply Known.byCons MSSC.ordinal h (.bit _ false) (.nat _ 0)
  · intro J m l hl
    exact (Small.pow2 hl.length).le fun _ => Nat.le_of_lt (ordinal_lt _)
  · intro J E _ m w u l hu hv
    exact ((Known.nat _ 2).mul hv).add (Known.choose hu.fast (.nat _ 1) (.nat _ 0))

def bxor (a b : Mask) := a.zipWith (· ^^ ·) b
def meet (a b : Mask) := a.zipWith (· && ·) b
def diff (a b : Mask) := a.zipWith (fun u v => u && !v) b
def zeros (d : Nat) := List.replicate d false

@[simp] theorem bxor_cons (x y : Bool) (a b : Mask) :
    bxor (x::a) (y::b) = (x ^^ y) :: bxor a b := rfl
@[simp] theorem meet_cons (x y : Bool) (a b : Mask) :
    meet (x::a) (y::b) = (x && y) :: meet a b := rfl
@[simp] theorem diff_cons (x y : Bool) (a b : Mask) :
    diff (x::a) (y::b) = (x && !y) :: diff a b := rfl
@[simp] theorem bxor_length (a b : Mask) : (bxor a b).length = min a.length b.length :=
  List.length_zipWith
@[simp] theorem meet_length (a b : Mask) : (meet a b).length = min a.length b.length :=
  List.length_zipWith
@[simp] theorem diff_length (a b : Mask) : (diff a b).length = min a.length b.length :=
  List.length_zipWith
@[simp] theorem zeros_succ (d : Nat) : zeros (d+1) = false::zeros d := List.replicate_succ
@[simp] theorem zeros_length (d : Nat) : (zeros d).length = d := List.length_replicate
@[simp] theorem zeros_mem (d : Nat) : zeros d ∈ cube d := mem_cube.mpr (zeros_length _)

variable {a b : I → Mask}
def Known.bxor (ha : Known n x a) (hb : Known n x b) :
    Known n x (fun i => MSSC.bxor (a i) (b i)) :=
  ha.zipWith hb (.bit _ false) (.bit _ false) _ (fun v w => (v.fast.xor w.fast).bool)
def Known.meet (ha : Known n x a) (hb : Known n x b) :
    Known n x (fun i => MSSC.meet (a i) (b i)) :=
  ha.zipWith hb (.bit _ false) (.bit _ false) _ (fun v w => (v.fast.and w.fast).bool)
def Known.diff (ha : Known n x a) (hb : Known n x b) :
    Known n x (fun i => MSSC.diff (a i) (b i)) :=
  ha.zipWith hb (.bit _ false) (.bit _ false) _ (fun v w => (v.fast.and w.fast.not).bool)

def Known.zeros {d : I → Nat} (hd : Fast n x d) (pd : Poly n d) :
    Known n x (fun i => MSSC.zeros (d i)) := by
  exact ((Known.rangeList hd pd).map (f := fun _ _ => false) (.bit _ false)).change
    fun i => by
      apply List.ext_getElem (by simp)
      intro j _ _; simp [MSSC.zeros]

end MSSC
