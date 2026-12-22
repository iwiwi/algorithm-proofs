module
public import Reach.SparsePort

@[expose] public section

/-! A predicate with a small exact intersection representation. Only the entry codes are materialized. -/
namespace Reach.Alg
open Word
variable {I J K X Y Z : Type} {n c d i j k l x y z t : Nat}
variable {Γ : Env I} {Δ : Env J} {Ω : Env K}
variable [Store X] [Store Y] [Store Z] {f : I → X} {g : I → Y} {r : I → Z}
  {a b m : I → Nat}

structure Covering (X Y : Type) [Store X] [Store Y] (P : X → Y → Prop) where
  left : X → List Nat
  right : Y → List Nat
  fastL : Sparse left
  fastR : Sparse right
  ok : ∀ x y, P x y ↔ ∃ i, i ∈ left x ∧ i ∈ right y

abbrev Covers (P : X → Y → Prop) := Covering X Y P
def Indexable (P : X → Y → Prop) := Nonempty (Covering X Y P)

variable {P Q : X → Y → Prop} {W : Type} [Store W]

def Covering.pull {l : Z → X} {r : W → Y} (k : Covers P) (u : Fast l) (v : Fast r) :
    Covers (fun z w => P (l z) (r w)) :=
  ⟨_,_,Fast.pre (u:=l) (v:=k.left) @u k.fastL,Fast.pre (u:=r) (v:=k.right) @v k.fastR,
    fun _ _ => k.ok ..⟩

def Covering.flip (k : Covers P) : Covers (fun y x => P x y) :=
  ⟨k.right,k.left,k.fastR,k.fastL,by intro y x; rw [k.ok]; simp [and_comm]⟩

def Covering.iff (k : Covers P) (e : ∀ x y, P x y ↔ Q x y) : Covers Q :=
  ⟨k.left,k.right,k.fastL,k.fastR,fun x y => (e x y).symm.trans (k.ok x y)⟩

theorem Indexable.pull {l : Z → X} {r : W → Y} (p : Indexable P) (u : Fast l) (v : Fast r) :
    Indexable (fun z w => P (l z) (r w)) := by
  obtain ⟨k⟩ := p
  exact ⟨k.pull @u @v⟩

theorem Indexable.flip (p : Indexable P) : Indexable (fun y x => P x y) := by
  obtain ⟨k⟩ := p
  exact ⟨k.flip⟩

theorem Indexable.iff (p : Indexable P) (e : ∀ x y, P x y ↔ Q x y) : Indexable Q := by
  have q : P = Q := funext fun x => funext fun y => propext (e x y)
  exact q ▸ p

def axes (l r : List Nat) := l.flatMap (fun x => r.map (pair x))

theorem axes_sparse {l r : X → List Nat} (u : Sparse l) (v : Sparse r) :
    Sparse (fun x => axes (l x) (r x)) := by
  intro I Γ x q
  exact (u q).cross (m:=pair) (v q) (by intro _ _ _ h; exact h.first.code h.second)

theorem axes_mem {l r : List Nat} {a : Nat} :
    a ∈ axes l r ↔ ∃ i ∈ l, ∃ j ∈ r, pair i j = a := by simp [axes]

def Covering.both (k : Covers P) (w : Covers Q) :
    Covers (fun x y => P x y ∧ Q x y) := by
  refine ⟨fun x => axes (k.left x) (w.left x),fun y => axes (k.right y) (w.right y),axes_sparse k.fastL w.fastL,axes_sparse k.fastR w.fastR,?_⟩
  intro x y
  simp only [k.ok,w.ok,axes_mem]
  constructor
  · rintro ⟨⟨i,a,b⟩,⟨j,c,d⟩⟩
    exact ⟨pair i j,⟨i,a,j,c,rfl⟩,i,b,j,d,rfl⟩
  rintro ⟨_,⟨i,a,j,b,rfl⟩,t,c,u,d,e⟩
  obtain ⟨rfl,rfl⟩ := pair_inj e
  exact ⟨⟨_,a,c⟩,_,b,d⟩

theorem Indexable.both (p : Indexable P) (q : Indexable Q) :
    Indexable (fun x y => P x y ∧ Q x y) := by
  obtain ⟨k⟩ := p; obtain ⟨w⟩ := q
  exact ⟨k.both w⟩

def sides (l r : List Nat) := l.map (pair 0) ++ r.map (pair 1)

theorem sides_sparse {l r : X → List Nat} (u : Sparse l) (v : Sparse r) :
    Sparse (fun x => sides (l x) (r x)) := by
  intro I Γ x q
  exact ((u q).map (m:=fun _ => pair 0) (fun _ _ _ _ _ k => (constant _ 0).code k)).append
    ((v q).map (m:=fun _ => pair 1) (fun _ _ _ _ _ k => (constant _ 1).code k))

def Covering.either (k : Covers P) (w : Covers Q) :
    Covers (fun x y => P x y ∨ Q x y) := by
  refine ⟨fun x => sides (k.left x) (w.left x),fun y => sides (k.right y) (w.right y),sides_sparse k.fastL w.fastL,sides_sparse k.fastR w.fastR,?_⟩
  intro x y
  simp only [k.ok,w.ok,sides,List.mem_append,List.mem_map]
  constructor
  · rintro (⟨i,a,b⟩|⟨i,a,b⟩)
    · exact ⟨pair 0 i,.inl ⟨i,a,rfl⟩,.inl ⟨i,b,rfl⟩⟩
    exact ⟨pair 1 i,.inr ⟨i,a,rfl⟩,.inr ⟨i,b,rfl⟩⟩
  rintro ⟨_,(⟨i,a,rfl⟩|⟨i,a,rfl⟩),(⟨j,b,e⟩|⟨j,b,e⟩)⟩ <;> rw [pair_iff] at e <;> grind

theorem Indexable.either (p : Indexable P) (q : Indexable Q) :
    Indexable (fun x y => P x y ∨ Q x y) := by
  obtain ⟨k⟩ := p; obtain ⟨w⟩ := q
  exact ⟨k.either w⟩

end Reach.Alg
