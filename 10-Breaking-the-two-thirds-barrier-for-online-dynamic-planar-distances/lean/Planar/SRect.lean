module
public import Planar.SVector

@[expose] public section

namespace Planar.SCPU
open QFast QCircuit Credit Cell

/-- A rectangle in one of the matrices. Only the two ordered
    lists and the identifier are stored. -/
structure Rect (T V : Type) where
  id : T
  row : List V
  col : List V

variable {V T A B : Type}

namespace Rect
variable {x y s : V} {c : Nat} {r : Rect T V} {d : T → V → V → Nat}
    {R : List (Rect T V)} {e : V → Nat} {g : T → Nat}

def push (f : V → B) (a : T → A) (z : Rect T V) : Rect A B :=
  ⟨a z.id,z.row.map f,z.col.map f⟩
def flip (z : Rect T V) : Rect T V := ⟨z.id,z.col,z.row⟩
def dim (z : Rect T V) := z.row.length+z.col.length
def full (z : Rect T V) := 0 < z.row.length ∧ 0 < z.col.length
def clean (R : List (Rect T V)) := R.filter (fun z => decide (0 < z.row.length ∧ 0 < z.col.length))
def volume (R : List (Rect T V)) := total dim R
def edge (d : T → V → V → Nat) (z : Rect T V) (x y : V) (c : Nat) :=
  x ∈ z.row ∧ y ∈ z.col ∧ d z.id x y = c
def tile (s : V) (d : T → V → V → Nat) (z : Rect T V) : Tile V :=
  ⟨z.row.length,z.col.length,fun i => z.row[i]?.getD s,fun j => z.col[j]?.getD s,
    fun i j => if i < z.row.length ∧ j < z.col.length then
        d z.id (z.row[i]?.getD s) (z.col[j]?.getD s) else 0⟩

def nice (d : T → V → V → Nat) (r : Rect T V) :=
  ∀ i j k l, (ij : i < j) → (u : j < r.row.length) → (kl : k < l) → (v : l < r.col.length) →
     d r.id r.row[i] r.col[l] + d r.id r.row[j] r.col[k] ≤
       d r.id r.row[i] r.col[k] + d r.id r.row[j] r.col[l]

def store (g : T → Nat) (e : V → Nat) (z : Rect T V) :=
  pair (nat (g z.id)) (pair (Vector.pack (fun v => nat (e v)) z.row)
    (Vector.pack (fun v => nat (e v)) z.col))
def raw (g : T → Nat) (e : V → Nat) (z : Rect T V) :=
  pair (nat (g z.id)) (pair (seq (fun v => nat (e v)) z.row) (seq (fun v => nat (e v)) z.col))

theorem mem_clean : r ∈ clean R ↔ r ∈ R ∧ r.full := by simp [clean,full]
theorem clean_small (R : List (Rect T V)) : volume (clean R) ≤ volume R := by
  induction R with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    simp only [clean,volume,List.filter_cons,total] at *
    split
    · rw [total];omega
    · omega
theorem push_dim (f : V → B) (a : T → A) (z : Rect T V) :
    (z.push f a).dim = z.dim := by simp [dim,push]
theorem push_volume (f : V → B) (a : T → A) (R : List (Rect T V)) :
    volume (R.map (push f a)) = volume R := by simp [volume,total_map,push_dim]
theorem flip_volume (R : List (Rect T V)) : volume (R.map flip) = volume R := by
  simp only [volume,total_map]
  exact total_congr _ _ _ (fun _ _ => Nat.add_comm ..)
theorem add_volume (R S : List (Rect T V)) : volume (R++S) = volume R + volume S :=
  QPiece.total_append ..
theorem flat_volume (L : List A) (h : A → List (Rect T V)) :
    volume (L.flatMap h) = total (fun i => volume (h i)) L := by
  induction L <;> simp_all [volume,total,QPiece.total_append]
theorem grid_eq (s : V) (d : T → V → V → Nat) (R : List (Rect T V)) :
    grid (R.map (tile s d)) = volume R := total_map ..

theorem edge_iff : (tile s d r).edge x y c ↔ r.edge d x y c := by
  constructor
  · rintro ⟨i,j,a,b,rfl,rfl,rfl⟩
    change i < r.row.length at a
    change j < r.col.length at b
    simp only [tile,edge,List.getElem?_eq_getElem a,List.getElem?_eq_getElem b,Option.getD_some,
      ite_eq_left (And.intro a b)]
    exact ⟨List.getElem_mem a,List.getElem_mem b,trivial⟩
  · rintro ⟨m,n,rfl⟩
    obtain ⟨i,a,rfl⟩ := List.mem_iff_getElem.mp m
    obtain ⟨j,b,rfl⟩ := List.mem_iff_getElem.mp n
    exact ⟨i,j,a,b,by simp [tile,a],by simp [tile,b],by simp [tile,a,b]⟩

theorem nice.tile (h : nice d r) (s : V) : (r.tile s d).nice := by
  intro i j k l ij u kl v
  change j < r.row.length at u
  change l < r.col.length at v
  have a := Nat.lt_trans ij u
  have b := Nat.lt_trans kl v
  simp [Tile.score,Rect.tile,u,v,a,b]
  have := h i j k l ij u kl v
  omega

theorem nice.flip (h : nice d r) :
    nice (fun t x y => d t y x) r.flip := by
  intro i j k l u v w z
  have := h k l i j w z u v
  simp only [Rect.flip] at *
  omega

theorem nice.push (h : nice d r) (f : V → B) (a : T → A)
    (p : A → B → B → Nat)
    (same : ∀ x ∈ r.row, ∀ y ∈ r.col, p (a r.id) (f x) (f y) = d r.id x y) :
    nice p (r.push f a) := by
  intro i j k l ij u kl v
  simp only [Rect.push,List.length_map] at u v
  have z := h i j k l ij u kl v
  simp only [Rect.push,List.getElem_map]
  rw [same _ (List.getElem_mem (Nat.lt_trans ij u)) _ (List.getElem_mem v),
    same _ (List.getElem_mem u) _ (List.getElem_mem (Nat.lt_trans kl v)),
    same _ (List.getElem_mem (Nat.lt_trans ij u)) _ (List.getElem_mem (Nat.lt_trans kl v)),
    same _ (List.getElem_mem u) _ (List.getElem_mem v)]
  exact z

structure Cover (d : T → V → V → Nat) (R : List (Rect T V)) (P : Relation V) : Prop where
  ok : ∀ r ∈ R, r.nice d ∧ r.full
  edges : ∀ x y a, (∃ r ∈ R, r.edge d x y a) ↔ P x y a

variable {P : Relation V}

theorem Cover.rep (h : Cover d R P) (s : V) : Represents (R.map (tile s d)) P := by
  constructor
  · intro t q;obtain ⟨z,w,rfl⟩ := List.mem_map.mp q
    exact ⟨(h.ok _ w).1.tile s,(h.ok _ w).2⟩
  · intro x y a
    simp only [←h.edges,List.mem_map]
    constructor
    · rintro ⟨_,⟨z,m,rfl⟩,e⟩
      exact ⟨z,m,edge_iff.mp e⟩
    · rintro ⟨z,m,e⟩
      exact ⟨_,⟨_,m,rfl⟩,edge_iff.mpr e⟩

theorem Cover.count (h : Cover d R P) : R.length ≤ volume R := by
  have a := total_le R (fun _ => 1) dim (by
    intro r m;have := (h.ok r m).2;unfold full at this;dsimp only [dim];omega)
  rwa [total_const,Nat.one_mul] at a

theorem store_push (f : V → B) (a : T → A) (g : A → Nat) (e : B → Nat) (z : Rect T V) :
    store g e (z.push f a) = store (g ∘ a) (e ∘ f) z := by
  simp [store,push,Vector.pack_map]
theorem raw_push (f : V → B) (a : T → A) (g : A → Nat) (e : B → Nat) (z : Rect T V) :
    raw g e (z.push f a) = raw (g ∘ a) (e ∘ f) z := by
  simp [raw,push,seq_map]

end Rect
end Planar.SCPU
