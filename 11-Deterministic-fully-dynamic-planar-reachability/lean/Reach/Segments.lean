module
public import Reach.Dyadic

@[expose] public section

/-! Compiling a family of signed range requests to a graph of shared
segment trees. Only materialized cells have to be allocated. Each position
of a block has a terminal address and padding has no outgoing links. -/
namespace Reach.Segments
open _root_.Reach.Dyadic Signs

structure Data (V B : Type) where
  len : B → Nat
  height : B → Nat
  addr : B → Cell → V
  point : B → Nat → V
  request : V → B → Nat → Nat → Bool → Prop

variable {V B : Type} {T : PredV V}

def stored (d : Data V B) (a : B) (c : Cell) := c ∈ all (d.height a) 0

structure Good (d : Data V B) (T : PredV V) : Prop where
  cover : ∀ a, d.len a ≤ 2^(d.height a)
  unique : ∀ a b c e, stored d a c → stored d b e →
    d.addr a c = d.addr b e → a = b ∧ c = e
  priv : ∀ a c, stored d a c → ¬T (d.addr a c)
  dst : ∀ a i, i < d.len a → T (d.point a i)
  src : ∀ x a l r j, d.request x a l r j → T x

def incoming (d : Data V B) (x u : V) (j : Bool) :=
  ∃ a l r c, d.request x a l r j ∧ c ∈ select l r (d.height a) 0 ∧ u = d.addr a c

inductive Below (d : Data V B) : Rel V where
  | child {a c e} : stored d a c → Step c e → Below d (d.addr a c) (d.addr a e)
  | link {a i} : stored d a (i,0) → i < d.len a → Below d (d.addr a (i,0)) (d.point a i)

def program (d : Data V B) : Gadget.Code V := ⟨incoming d,Below d⟩

def decodes (d : Data V B) (x y : V) (j : Bool) :=
  ∃ a l r i, d.request x a l r j ∧ i < d.len a ∧ l ≤ i ∧ i < r ∧ d.point a i = y

variable {d : Data V B} {a : B} {c e : Cell} {x y : V}

theorem privacy (g : Good d T) : Gadget.Private (program d) T := by
  constructor
  · intro u v h
    change Below d u v at h
    cases h with
    | child m _ => exact g.priv _ _ m
    | link m _ => exact g.priv _ _ m
  · rintro u _ b ⟨a,l,r,c,req,_⟩
    exact g.src u a l r b req

theorem descendTree (m : stored d a c) (path : Path Step c e) :
    stored d a e ∧ Path (Below d) (d.addr a c) (d.addr a e) := by
  induction path with
  | nil => exact ⟨m,.nil⟩
  | step _ s ih =>
    exact ⟨closed _ _ ih.1 s,ih.2.step (.child ih.1 s)⟩

theorem trace (g : Good d T) (m : stored d a c)
    (p : Path (Below d) (d.addr a c) y) :
    (∃ z, stored d a z ∧ Path Step c z ∧ y = d.addr a z) ∨
    ∃ i, i < d.len a ∧ member i c ∧ y = d.point a i := by
  induction p with
  | nil => exact .inl ⟨c,m,.nil,rfl⟩
  | @step u v _ h ih =>
    rcases ih with ⟨z,sz,reach,eq⟩ | ⟨i,l,_,eq⟩
    · cases h with
      | @child b f e sf s =>
        obtain ⟨rfl,rfl⟩ := g.unique _ _ _ _ sz sf eq.symm
        exact .inl ⟨e,closed _ _ sz s,reach.step s,rfl⟩
      | @link b i sf l =>
        obtain ⟨eqb,eqz⟩ := g.unique _ _ _ _ sz sf eq.symm
        subst b z
        exact .inr ⟨i,l,subset reach (by simp [member]),rfl⟩
    · have t : T u := eq.symm ▸ g.dst a i l
      exact False.elim ((privacy g).1 u v h t)

theorem read (g : Good d T) (m : stored d a c) (term : T y) :
    Path (Below d) (d.addr a c) y ↔
    ∃ i, i < d.len a ∧ member i c ∧ y = d.point a i := by
  constructor
  · intro h
    rcases trace g m h with ⟨z,m,_,rfl⟩|k
    · exact False.elim (g.priv _ _ m term)
    · exact k
  · rintro ⟨i,l,t,rfl⟩
    have reach := (leaf c.1 c.2 i).mpr t
    obtain ⟨sz,p⟩ := descendTree m reach
    exact p.step (.link sz l)

theorem complete (g : Good d T) (p q : Sheet V) :
    Gadget.relation (program d) T p q ↔ decodes d p.1 q.1 (p.2 ^^ q.2) := by
  constructor
  · rintro ⟨term,z,⟨a,l,r,c,req,used,rfl⟩,walk⟩
    obtain ⟨i,il,t,eq⟩ := (read g (in_tree used) term).mp walk
    have h := (selected l r (d.height a) 0 i).mp ⟨c,used,t⟩
    exact ⟨a,l,r,i,req,il,h.2.1,h.2.2,eq.symm⟩
  · rintro ⟨a,l,r,i,req,il,li,ir,eq⟩
    have term : T q.1 := eq ▸ g.dst a i il
    have root : member i (0,d.height a) :=
      ⟨Nat.zero_le _,by simpa using Nat.lt_of_lt_of_le il (g.cover a)⟩
    obtain ⟨c,used,t⟩ := (selected l r (d.height a) 0 i).mpr ⟨root,li,ir⟩
    exact ⟨term,d.addr a c,⟨a,l,r,c,req,used,rfl⟩,
      (read g (in_tree used) term).mpr ⟨i,il,t,eq.symm⟩⟩

theorem compile {E H : Net V} {D : Publish.Layout V} {R : Rel V}
    (g : Good d T) (cert : Cert E H T) (layout : Publish.Valid D E H T)
    (rows : Publish.Ordinary E T R)
    (ranges : ∀ x y b, decodes d x y b ↔ R x y ∧ b = Publish.label D x y) :
    Cert E (Gadget.edges (program d)) T := by
  apply Gadget.generated cert layout rows (privacy g)
  funext p q
  apply propext
  rw [complete g,ranges]
  simp only [Publish.publish]
  cases p.2 <;> cases q.2 <;> cases Publish.label D p.1 q.1 <;> simp

theorem tree_words {h n : Nat} (s : 2^h ≤ 2*n) :
    (all h 0).length ≤ 4*n := by
  have := all_size h 0
  omega

theorem per_request (l r h b : Nat) :
    (select l r h b).length ≤ 1 + 4*h :=
  Nat.le_trans (output_le l r h b) (logarithmic l r h b)

end Reach.Segments
