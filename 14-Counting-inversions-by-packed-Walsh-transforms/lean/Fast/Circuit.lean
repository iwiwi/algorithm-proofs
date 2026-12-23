module

public import Fast.Prelude

@[expose] public section
namespace Fast

/-- A wire is interpreted simultaneously on the test inputs indexed by Ω. -/
abbrev Wire (F Ω : Type) := Ω → F

variable {F Ω : Type} [Field F] {S T U V : Set (Wire F Ω)} {c d : ℕ}

/-- Two previously available signals with arbitrary, fixed scalar coefficients. -/
def Gate (S : Set (Wire F Ω)) (z : Wire F Ω) : Prop :=
  ∃ x ∈ insert 0 S, ∃ y ∈ insert 0 S, ∃ a b : F, ∀ ω, z ω = a*x ω + b*y ω

/-- A topologically ordered list of internal wire values. -/
def Valid (S : Set (Wire F Ω)) : List (Wire F Ω) → Prop
  | [] => True
  | x :: xs => Gate S x ∧ Valid (insert x S) xs

def haveAll {α : Type} (S : Set α) (l : List α) := S ∪ {x | x ∈ l}

/-- An explicit bound on the number of binary gates. Wires in the output
set may reference inputs or any entries in the list. -/
def Can (S T : Set (Wire F Ω)) (c : ℕ) : Prop :=
  ∃ l, Valid S l ∧ T ⊆ haveAll S l ∧ l.length ≤ c

theorem Gate.mono {z : Wire F Ω} (h : Gate S z) (e : S ⊆ T) : Gate T z := by
  obtain ⟨x,hx,y,hy,a,b,h⟩ := h
  exact ⟨x, Set.insert_subset_insert e hx, y, Set.insert_subset_insert e hy,a,b,h⟩

theorem Valid.mono {l : List (Wire F Ω)} (h : Valid S l) (e : S ⊆ T) : Valid T l := by
  induction l generalizing S T with
  | nil => trivial
  | cons a l ih => exact ⟨h.1.mono e,ih h.2 (Set.insert_subset_insert e)⟩

theorem Valid.append {l r : List (Wire F Ω)} (hl : Valid S l)
    (hr : Valid (haveAll S l) r) : Valid S (l ++ r) := by
  induction l generalizing S with
  | nil => simpa [haveAll] using hr
  | cons x l ih =>
    have eq : haveAll S (x :: l) = haveAll (insert x S) l := by
      ext
      simp [haveAll,or_assoc,or_left_comm]
    rw [eq] at hr
    exact ⟨hl.1,ih hl.2 hr⟩

namespace Can

theorem free (e : T ⊆ S) : Can S T c :=
  ⟨[],trivial,fun _ hx => Or.inl (e hx),Nat.zero_le _⟩

theorem mono (h : Can S T c) (e : S ⊆ U) (f : V ⊆ T) (g : c ≤ d) : Can U V d := by
  obtain ⟨l,hl,ht,hc⟩ := h
  exact ⟨l,hl.mono e,fun _ hx => (ht (f hx)).imp (fun a => e a) (fun u => u),hc.trans g⟩

theorem more (h : Can S T c) (g : c ≤ d) : Can S T d := h.mono (by rfl) (by rfl) g

theorem src (h : Can S T c) (e : S ⊆ U) : Can U T c := h.mono e (by rfl) (by rfl)
theorem dst (h : Can S T c) (e : U ⊆ T) : Can S U c := h.mono (by rfl) e (by rfl)

theorem step (h : Can S T c) (g : Can (S ∪ T) U d) : Can S U (c+d) := by
  obtain ⟨l,hl,ht,hc⟩ := h
  obtain ⟨r,hr,hu,hd⟩ := g
  have e : S ∪ T ⊆ haveAll S l := Set.union_subset (fun _ hx => Or.inl hx) ht
  refine ⟨l++r,hl.append (hr.mono e),?_,by rw [List.length_append]; omega⟩
  intro x hx
  rcases hu hx with h|h
  · rcases e h with h|h
    · exact Or.inl h
    · exact Or.inr (List.mem_append.mpr (Or.inl h))
  · exact Or.inr (List.mem_append.mpr (Or.inr h))

theorem trans (h : Can S T c) (g : Can T U d) : Can S U (c+d) :=
  h.step (g.src Set.subset_union_right)

theorem keep (h : Can S T c) : Can S (S ∪ T) c := by
  obtain ⟨l,hl,ht,hc⟩ := h
  exact ⟨l,hl,Set.union_subset (fun _ hx => Or.inl hx) ht,hc⟩

theorem pair (h : Can S T c) (g : Can S U d) : Can S (T ∪ U) (c+d) := by
  apply h.step
  apply ((g.src (Set.subset_union_left (s:=S) (t:=T))).keep).dst
  exact Set.union_subset_union Set.subset_union_right (by rfl)

theorem single {z : Wire F Ω} (h : Gate S z) : Can S {z} 1 :=
  ⟨[z],⟨h,trivial⟩,by simp [haveAll],Nat.le_refl _⟩

theorem combine {x y z : Wire F Ω} (hx : x ∈ S) (hy : y ∈ S) (a b : F)
    (hz : ∀ ω, z ω = a*x ω + b*y ω) : Can S {z} 1 :=
  single ⟨x,.inr hx,y,.inr hy,a,b,hz⟩

theorem scale {x z : Wire F Ω} (hx : x ∈ S) (a : F)
    (hz : ∀ ω, z ω = a*x ω) : Can S {z} 1 :=
  combine hx hx a 0 (by simpa using hz)

theorem zero : Can S {(0 : Wire F Ω)} 1 :=
  single ⟨0,.inl rfl,0,.inl rfl,0,0,by simp⟩

variable {I J : Type}

theorem collect {A : Finset I} (T : I → Set (Wire F Ω)) (w : I → ℕ)
    (h : ∀ i ∈ A, Can S (T i) (w i)) :
    Can S {x | ∃ i ∈ A, x ∈ T i} (∑ i ∈ A, w i) := by
  classical
  induction A using Finset.induction_on with
  | empty => apply free; simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    apply ((h a (Finset.mem_insert_self a s)).pair
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))).dst
    rintro x ⟨i,hi,hx⟩
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact Or.inl hx
    · exact Or.inr ⟨i,hi,hx⟩

theorem parallel [Fintype I] (T : I → Set (Wire F Ω))
    (h : ∀ i, Can S (T i) c) {U : Set (Wire F Ω)}
    (e : ∀ x ∈ U, ∃ i, x ∈ T i) :
    Can S U (Fintype.card I * c) := by
  have g := collect (A:=Finset.univ) T (fun _ => c) (fun i _ => h i)
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at g
  apply g.dst
  intro x hx
  obtain ⟨i,hi⟩ := e x hx
  exact ⟨i,Finset.mem_univ _,hi⟩

theorem each [Fintype I] {f : I → Wire F Ω} (h : ∀ i, Can S {f i} c) :
    Can S (Set.range f) (Fintype.card I * c) := by
  apply parallel (fun i => {f i}) h
  rintro _ ⟨i,rfl⟩
  exact ⟨i,rfl⟩

theorem sum (A : Finset I) (f : I → Wire F Ω) (a : I → F) (h : ∀ i ∈ A, f i ∈ S) :
    Can S {fun ω => ∑ i ∈ A, a i * f i ω} (A.card+1) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,Finset.card_empty]; exact zero
  | @insert i A hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    apply (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))).step
    refine combine (x:=f i) (Or.inl (h i (Finset.mem_insert_self _ _)))
      (y:=fun ω => ∑ j ∈ A, a j * f j ω) (Or.inr rfl) (a i) 1 ?_
    intro ω
    rw [Finset.sum_insert hi,one_mul]

theorem mat [Fintype I] [Fintype J] {f : I → Wire F Ω} {g : J → Wire F Ω}
    (a : J → I → F) (h : ∀ i, f i ∈ S) (e : ∀ j ω, g j ω = ∑ i, a j i * f i ω) :
    Can S (Set.range g) (Fintype.card J * (Fintype.card I+1)) := by
  apply each
  intro j
  rw [funext (e j)]
  exact sum Finset.univ f (a j) (fun i _ => h i)

end Can

/-- A cost bound for an arithmetic map holds simultaneously over arbitrary data. -/
def Cost {I J : Type} (f : (I → F) → J → F) (c : ℕ) : Prop :=
  ∀ ⦃Ω : Type⦄ (x : Ω → I → F),
    Can (Set.range fun i ω => x ω i) (Set.range fun j ω => f (x ω) j) c

end Fast
