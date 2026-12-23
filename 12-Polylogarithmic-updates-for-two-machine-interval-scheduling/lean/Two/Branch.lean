module

public import Two.Arithmetic

@[expose] public section

namespace Two.Machine

open Cell

variable {δ : Nat} {I J : Type} {D : Context I} {m : I → Nat} {a b : I → Cell}
  {p q : I → Prop} {x y : I → Int}

/-- A uniformly computable Boolean test on the context. -/
def Test (δ : Nat) (D : Context I) (p : I → Prop) :=
  Σ' f : I → Cell, Fast δ D f ×'
    (∀ i, p i → f i = num 1) ∧ (∀ i, ¬ p i → f i = num 0)

def Word.le (a : Word δ D x) (b : Word δ D y) : Test δ D (fun i => x i ≤ y i) := by
  refine ⟨_,(a.act b .le).read,?_,?_⟩ <;> intro i hi <;> simp [Op.act,hi]

def Fast.isNil (h : Fast δ D a) : Test δ D (fun i => a i = .nil) := by
  let f : I → Cell := fun i => match a i with
    | .nil => num 1
    | _ => num 0
  refine ⟨f,h.unary .null (Poly.size D) ?_,?_,?_⟩
  · intro i
    unfold f
    cases a i
    · exact .nullYes
    all_goals exact .nullNo (by simp)
  · intro i hi
    simp [f,hi]
  · intro i hi
    unfold f
    cases e : a i <;> simp_all

def Test.pull (h : Test δ D p) (g : J → I) : Test δ (D.pull g) (fun j => p (g j)) := by
  obtain ⟨f,hf,t,u⟩ := h
  exact ⟨_,hf.pull g,fun j => t (g j),fun j => u (g j)⟩

def Test.plus (h : Test δ D p) (b : I → Cell) : Test δ (D.plus b) p := by
  obtain ⟨f,hf,t,u⟩ := h
  exact ⟨_,hf.plus b,t,u⟩

def Test.iff (h : Test δ D p) (e : ∀ i, p i ↔ q i) : Test δ D q := by
  rwa [show q = p by funext i; exact propext (e i).symm]

def Test.branch (h : Test δ D p)
    (yes : Work δ (D.pull (@Subtype.val I p)) (fun i => m i.val) (fun i => a i.val))
    (no : Work δ (D.pull (@Subtype.val I (fun i => ¬p i))) (fun i => m i.val)
      (fun i => a i.val)) : Work δ D m a := by
  have yp := yes.pos
  have np := no.pos
  obtain ⟨f,hf,y,n⟩ := h
  refine ⟨.branch hf.code yes.code no.code,?_⟩
  obtain ⟨k,r⟩ := hf.bound
  obtain ⟨l,hl⟩ := yes.bound
  obtain ⟨j,hj⟩ := no.bound
  refine ⟨k+(l+j)+1,fun i => ?_⟩
  obtain ⟨_,tr,tc⟩ := r i
  by_cases e : p i
  · have pos : 1 ≤ m i := yp ⟨i,e⟩
    obtain ⟨_,ur,uc⟩ := hl ⟨i,e⟩
    rw [y i e] at tr
    exact ⟨_,.yes tr ur,glue k (l+j) (m i) (scale_size D i δ) pos
      (Nat.le_trans tc (Nat.mul_le_mul_left _ pos))
      (Nat.le_trans uc (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right l j))))⟩
  · have pos : 1 ≤ m i := np ⟨i,e⟩
    obtain ⟨_,vr,vc⟩ := hj ⟨i,e⟩
    rw [n i e] at tr
    exact ⟨_,.no tr vr,glue k (l+j) (m i) (scale_size D i δ) pos
      (Nat.le_trans tc (Nat.mul_le_mul_left _ pos))
      (Nat.le_trans vc (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_left j l))))⟩

def Test.raiseTo (h : Test δ D p) (j : Nat) (le : δ ≤ j := by decide) : Test j D p :=
  ⟨h.1,h.2.1.raiseTo j le,h.2.2⟩

def Test.ite [DecidablePred p] (h : Test δ D p) (ha : Work δ D m a) (hb : Work δ D m b) :
    Work δ D m (fun i => if p i then a i else b i) := by
  apply h.branch
  · exact (ha.pull _).eq fun i => (ite_eq_left i.property).symm
  · exact (hb.pull _).eq fun i => (ite_eq_right i.property).symm

def Test.word [DecidablePred p] (h : Test δ D p) (a : Word δ D x) (b : Word δ D y) :
    Word δ D (fun i => if p i then x i else y i) := by
  refine ⟨(h.ite a.read b.read).eq (by intro i; split <;> rfl), ?_⟩
  exact Poly.mono (Poly.add a.small b.small) fun i => by dsimp only; split <;> omega

def flag : Cell → Bool
  | .num n => n == 1
  | _ => false

@[instance_reducible] def Test.decisions (h : Test δ D p) : DecidablePred p := by
  obtain ⟨f,_,t,u⟩ := h
  intro i
  if g : flag (f i) then
    exact isTrue (Classical.byContradiction (fun l => by rw [u i l] at g; contradiction))
  else
    exact isFalse (fun l => by rw [t i l] at g; exact g rfl)

def Test.neg (h : Test δ D p) : Test δ D (fun i => ¬ p i) := by
  letI := h.decisions
  exact ⟨_,h.ite (Word.int D 0).read (Word.int D 1).read,
    fun _ e => ite_eq_right e,fun _ e => ite_eq_left (Classical.byContradiction e)⟩

def Test.and (h : Test δ D p) (g : Test δ D q) : Test δ D (fun i => p i ∧ q i) := by
  letI := h.decisions
  obtain ⟨f,hf,t,u⟩ := g
  refine ⟨_,h.ite hf (Word.int D 0).read,fun i e => (ite_eq_left e.1).trans (t i e.2),?_⟩
  intro i e
  split
  next k => exact u i (fun l => e ⟨k,l⟩)
  · rfl

def Test.or (h : Test δ D p) (g : Test δ D q) : Test δ D (fun i => p i ∨ q i) :=
  (h.neg.and g.neg).neg.iff (fun _ => by simp [Classical.or_iff_not_imp_left])

def Word.lt (a : Word δ D x) (b : Word δ D y) : Test δ D (fun i => x i < y i) :=
  (b.le a).neg.iff (fun _ => by omega)

/-- Evaluate two operands once, then compare their stored values. -/
def Word.pairInput (δ : Nat) (D : Context I) (x y : I → Int)
    (hx : Short D x) (hy : Short D y) :
    let E := D.withInput (fun i => pair (num (x i)) (num (y i)))
    Word δ E x × Word δ E y := by
  let E := D.withInput (fun i => pair (num (x i)) (num (y i)))
  have a : Fast δ E (fun i => pair (num (x i)) (num (y i))) := Fast.input _
  exact (⟨a.left,hx⟩,⟨a.right,hy⟩)

def Word.test (a : Word δ D x) (b : Word δ D y) : Test δ D (fun i => x i = y i) := by
  obtain ⟨l,r⟩ := pairInput δ D x y a.small b.small
  obtain ⟨f,w,t⟩ := ((l.le r).and (r.le l)).iff (q:=fun i => x i=y i) (fun _ => by omega)
  exact ⟨f,(a.read.both b.read).thenDo w,t⟩

def Word.min (a : Word δ D x) (b : Word δ D y) : Word δ D (fun i => min (x i) (y i)) := by
  obtain ⟨l,r⟩ := pairInput δ D x y a.small b.small
  have w := ((l.le r).word l r).eq (fun _ => (Int.min_def _ _).symm)
  exact ⟨(a.read.both b.read).thenDo w.read,w.small⟩

def Word.max (a : Word δ D x) (b : Word δ D y) : Word δ D (fun i => max (x i) (y i)) := by
  obtain ⟨l,r⟩ := pairInput δ D x y a.small b.small
  have w := ((l.le r).word r l).eq (y:=fun i => Max.max (x i) (y i)) (fun i => by split <;> omega)
  exact ⟨(a.read.both b.read).thenDo w.read,w.small⟩

end Two.Machine
