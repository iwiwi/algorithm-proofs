module
public import Two.Frontier.TokenEdit

@[expose] public section

variable {δ : Nat}
namespace Two.Machine
open Cell Keys Change Duo

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {P : I → Int} {m n : I → Nat} {f g : I → Cell} {s t u v : I → Keys}

/-- A constant number of temporary records can be built one after the
other within the same asymptotic bill. -/
def Work.withResult (h : Work δ D m f)
    (k : ∀ {E : Context I}, Access E D id → Fast δ E f → Work δ E m g) : Work δ D m g :=
  h.bind (k (Access.plus D f) (Fast.last D f))

def Work.readSet (h : Work δ D m (fun i => (s i).index))
    (k : ∀ {E : Context I}, Access E D id → SetRead δ E s → Work δ E m g) : Work δ D m g :=
  h.withResult k

theorem Budget.plusOne (h : Budget D m n) (p : ∀ i, 1 ≤ m i) :
    Budget D m (fun i => n i+1) := h.add (Budget.le p)

def Period.list (p : Period δ D P) (v : SetRead δ D s) (h : ∀ i, Inside (P i) (s i))
    (a : Budget D m (fun i => (s i).size)) (z : ∀ i, 1 ≤ m i) : Batch δ D m s :=
  (Stored.batch v p.read p.pos h).adjust (a.plusOne z)

def Test.batch (p : Period δ D P) (v : ∀ i, Inside (P i) (s i))
    (a : Budget D m (fun i => (s i).size)) (z : ∀ i, 1 ≤ m i) {q : I → Prop}
    (h : Test δ D q)
    (yes : ∀ {J : Type} {E : Context J} {e : J → I}, Access E D e →
      (∀ j, q (e j)) → Batch δ E (fun j => m (e j)) (fun j => s (e j)))
    (no : ∀ {J : Type} {E : Context J} {e : J → I}, Access E D e →
      (∀ j, ¬q (e j)) → Batch δ E (fun j => m (e j)) (fun j => s (e j))) :
    Batch δ D m s := by
  have index : Work δ D m (fun i => (s i).index) :=
    h.choose (fun k u => (yes k u).store) (fun k u => (no k u).store)
  let E := D.plus (fun i => (s i).index)
  have y : SetRead δ E s := Fast.last _ _
  have r := Access.plus D (fun i => (s i).index)
  obtain ⟨l,w,b,_⟩ := (p.atCtx r).list y v (a.atCtx r) z
  refine ⟨l,⟨index.bind w.read,w.size⟩,b,?_⟩
  intro J F u k j t
  exact (p.atCtx k).short (fun _ => (v _ _ (t _)).1) (fun _ => (v _ _ (t _)).2)

def Batch.retain (a : Batch δ D m s) (old : SetRead δ D u)
    (z : ∀ i x, x ∈ t i ↔ x ∈ u i ∨ x ∈ s i) :
    Batch δ D m (fun i => (t i).diff (u i)) := by
  apply (a.diff old).eq
  intro i
  ext x
  simp only [mem_diff,z]
  grind

def Batch.increment (old : SetRead δ D u) (a : Batch δ D m (fun i => (t i).diff (u i)))
    (h : ∀ i, Grows (P i) ⟨u i,t i⟩) :
    Work δ D m (fun i => (t i).index) :=
  Batch.grow old (fun i => (h i).2.2) a

def Batch.unionChange
    (a : Batch δ D m (fun i => (t i).diff (s i))) (b : Batch δ D m (fun i => (v i).diff (u i)))
    (old : SetRead δ D (fun i => (s i).union (u i))) :
    Batch δ D m (fun i => ((t i).union (v i)).diff ((s i).union (u i))) := by
  apply ((a.union b).diff old).eq
  intro i
  ext x
  simp only [mem_union,mem_diff]
  grind

def Batch.previous (p : Period δ D P) (pos : ∀ i, 1 ≤ m i)
    (old : SetRead δ D s) (u : ∀ i, Inside (P i) (s i))
    (v : ∀ i, (s i).size ≤ 20) : Batch δ D m s := by
  refine p.list old u (Budget.enough (Poly.fixed _ 20) ?_) pos
  exact fun i => Nat.le_trans (v i) (Nat.le_mul_of_pos_right _ (pos _))

end Two.Machine
