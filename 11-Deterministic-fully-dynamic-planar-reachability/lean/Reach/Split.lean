module
public import Reach.Gap

@[expose] public section

/-! Two-pivot balanced recursion for one-gap families. The empty predicate
is an allowed placeholder for an absent pivot. -/
namespace Reach.Gap
variable {I : Type} {R : I → Row} {n q a b : Nat} {P Q : Row}

def Pivot (R : I → Row) (P : Row) : Prop :=
  (∀ x, ¬P x) ∨ ∃ i, P = R i

def Outside (a b x : Nat) := x < a ∨ b ≤ x
def Inside (a b x : Nat) := a ≤ x ∧ x < b
def Residue (D P Q : Row) (x : Nat) := D x ∧ ¬P x ∧ ¬Q x

def Separated (R : I → Row) (n a b : Nat) (P Q : Row) : Prop :=
  ∀ i x y, x < n → y < n → Outside a b x → Inside a b y →
    Residue (R i) P Q x → Residue (R i) P Q y → False

theorem min_witness (D : Nat → Prop) (n : Nat) (h : D n) :
    ∃ a, D a ∧ ∀ b, D b → a ≤ b := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases t : ∃ b, b < n ∧ D b
    · obtain ⟨b,hb,db⟩ := t
      exact ih b hb db
    · exact ⟨n,h,fun b db => Nat.le_of_not_lt (fun hb => t ⟨b,hb,db⟩)⟩

/-- A cut at the first point of a row meeting both sectors, or their
boundary if there is no such row. -/
structure Guard (R : I → Row) (l m r a : Nat) (P : Row) : Prop where
  left : l ≤ a
  right : a ≤ m
  pivot : Pivot R P
  cross : ∀ i x y, l ≤ x → x < m → m ≤ y → y < r → R i x → R i y → a ≤ x
  moved : a < m → ∃ z, m ≤ z ∧ z < r ∧ P a ∧ P z

theorem get_guard (R : I → Row) (l m r : Nat) (lm : l ≤ m) :
    ∃ a P, Guard R l m r a P := by
  let D := fun x => x = m ∨
    (l ≤ x ∧ x < m ∧ ∃ i y, m ≤ y ∧ y < r ∧ R i x ∧ R i y)
  obtain ⟨a,ha,hmin⟩ := min_witness D m (Or.inl rfl)
  have cross : ∀ i x y, l ≤ x → x < m → m ≤ y → y < r → R i x → R i y → a ≤ x :=
    fun i x y l1 l2 r1 r2 hx hy => hmin x (.inr ⟨l1,l2,i,y,r1,r2,hx,hy⟩)
  rcases ha with eq | ⟨la,am,i,y,my,yr,pa,py⟩
  · subst a
    exact ⟨m,fun _ => False,lm,Nat.le_refl _,.inl (fun _ h => h),cross,
      fun h => False.elim (Nat.lt_irrefl _ h)⟩
  · exact ⟨a,R i,la,Nat.le_of_lt am,.inr ⟨i,rfl⟩,cross,fun _ => ⟨y,my,yr,pa,py⟩⟩

theorem pivot_alt (h : Family R) (p : Pivot R P) (i : I) {x y c d : Nat}
    (ord : Alt c x d y) (hc : P c) (hd : P d) (hx : R i x) (hy : R i y)
    (nx : ¬P x) (ny : ¬P y) : False := by
  rcases p with e | ⟨j,rfl⟩
  · exact e c hc
  · exact h j i _ _ _ _ ord hc hx nx hd hy ny

def Opposite (q x y : Nat) : Prop :=
  (x < q ∧ 2*q ≤ y ∧ y < 3*q) ∨
  (q ≤ x ∧ x < 2*q ∧ 3*q ≤ y)

def Wide (R : I → Row) (n q : Nat) : Prop :=
  ∃ i x y, y < n ∧ Opposite q x y ∧ R i x ∧ R i y

theorem guard_separation (h : Family R) (hn : ¬Wide R n q)
    (g : Guard R 0 q (2*q) a P) (f : Guard R (2*q) (3*q) n b Q) :
    Separated R n a b P Q := by
  have aq := g.right
  have qb := f.left
  have bq := f.right
  rintro i x y xn yn out ⟨ay,yb⟩ ⟨rx,px,qx⟩ ⟨ry,py,qy⟩
  rcases out with xa | bx
  · by_cases z : y < q
    · obtain ⟨v,qv,_,pa,pv⟩ := g.moved (by omega)
      have : y ≠ a := by intro e; exact py (e ▸ pa)
      exact pivot_alt h g.pivot i (.inr ⟨xa,by omega,by omega⟩) pa pv rx ry px py
    · by_cases yy : y < 2*q
      · have le := g.cross i x y (by omega) (by omega) (by omega) yy rx ry
        omega
      · exact hn ⟨i,x,y,yn,.inl ⟨by omega,by omega,by omega⟩,rx,ry⟩
  · by_cases z : x < 3*q
    · obtain ⟨v,qv,_,pb,pv⟩ := f.moved (by omega)
      have : x ≠ b := by intro e; exact qx (e ▸ pb)
      exact pivot_alt h f.pivot i (.inr ⟨yb,by omega,by omega⟩) pb pv ry rx qy qx
    · by_cases yq : y < q
      · obtain ⟨v,qv,vq,pa,pv⟩ := g.moved (by omega)
        have : y ≠ a := by intro e; exact py (e ▸ pa)
        exact pivot_alt h g.pivot i (.inl ⟨by omega,by omega,by omega⟩) pa pv ry rx py px
      · by_cases yz : y < 2*q
        · exact hn ⟨i,y,x,xn,.inr ⟨by omega,yz,by omega⟩,ry,rx⟩
        · have le := f.cross i y x (by omega) (by omega) (by omega) xn ry rx
          omega

theorem one_pivot_separation (h : Family R) (i : I)
    (ha : R i a) (hb : R i b) :
    Separated R n a b (R i) (fun _ => False) := by
  rintro j x y _ _ out ⟨ay,yb⟩ ⟨rx,px,_⟩ ⟨ry,py,_⟩
  have ya : y ≠ a := by intro e; exact py (e ▸ ha)
  have xb : x ≠ b := by intro e; exact px (e ▸ hb)
  rcases out with xa | bx
  · exact h i j a x b y (.inr ⟨xa,by omega,yb⟩) ha rx px hb ry py
  · exact h i j a y b x (.inl ⟨by omega,yb,by omega⟩) ha ry py hb rx px

structure Split (R : I → Row) (n q a b : Nat) (P Q : Row) : Prop where
  pivot₁ : Pivot R P
  pivot₂ : Pivot R Q
  within : b ≤ n
  lower : a + q ≤ b
  upper : b + q ≤ n + a
  separate : Separated R n a b P Q

/-- Both arcs contain at most n - floor(n/4) old points before deleting
the two pivot rows. No residual row meets both. -/
theorem balanced_split (h : Family R) (n : Nat) :
    ∃ a b P Q, Split R n (n/4) a b P Q := by
  classical
  by_cases w : Wide R n (n/4)
  · obtain ⟨i,x,y,yn,op,rx,ry⟩ := w
    unfold Opposite at op
    exact ⟨x,y,R i,fun _ => False,.inr ⟨i,rfl⟩,.inl (fun _ z => z),
      by omega,by omega,by omega,one_pivot_separation h i rx ry⟩
  · obtain ⟨a,P,g⟩ := get_guard R 0 (n/4) (2*(n/4)) (by omega)
    obtain ⟨b,Q,f⟩ := get_guard R (2*(n/4)) (3*(n/4)) n (by omega)
    have := g.right
    have := f.left
    have := f.right
    exact ⟨a,b,P,Q,g.pivot,f.pivot,by omega,by omega,by omega,guard_separation h w g f⟩

theorem one_child (s : Split R n q a b P Q) (i : I) :
    (∀ x, x < n → Residue (R i) P Q x → Inside a b x) ∨
    (∀ y, y < n → Residue (R i) P Q y → Outside a b y) := by
  classical
  by_cases f : ∃ x, x < n ∧ Residue (R i) P Q x ∧ Outside a b x
  · obtain ⟨x,xn,hx,out⟩ := f
    right
    intro y yn hy
    have c : ¬ Inside a b y := fun h => s.separate i x y xn yn out h hx hy
    unfold Inside at c
    unfold Outside
    omega
  · left
    intro x xn hx
    have c : ¬ Outside a b x := fun h => f ⟨x,xn,hx,h⟩
    unfold Outside at c
    unfold Inside
    omega

end Reach.Gap
