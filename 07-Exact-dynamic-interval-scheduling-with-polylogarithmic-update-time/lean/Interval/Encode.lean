module

public import Interval.InsertToken

@[expose] public section

/-!
Correctness of endpoint encoding. The mixed ordering puts every finish
before every start at the same time, exactly the half-open convention.
-/
namespace Interval.OrderedKeys

variable {τ : Domain}

def Covers (t : Tree τ) (p : Pool τ.T) :=
  ∀ j ∈ p, start j ∈ t.elements ∧ finish j ∈ t.elements

structure Embeds (t : Tree τ) (d : Nat) (p : Pool τ.T) : Prop where
  ord : t.ordered
  short : t.height ≤ d
  all : Covers t p

def label (t : Tree τ) (d : Nat) (i : Job τ.T) : Job :=
  let l := t.code d 0 (start i)
  let r := t.code d 0 (finish i)
  if h : l < r then ⟨i.key,l,r,h⟩ else ⟨i.key,0,1,by decide⟩

def encode (t : Tree τ) (d : Nat) (p : Pool τ.T) := p.map (label t d)

variable {d n k : Nat} {t u : Tree τ} {i j : Job τ.T} {p q v : Pool τ.T}

@[simp] theorem label_key (t : Tree τ) (d : Nat) (j : Job τ.T) :
    (label t d j).key = j.key := by
  unfold label; dsimp only; split <;> rfl

@[simp] theorem keys (t : Tree τ) (d : Nat) (p : Pool τ.T) :
    (encode t d p).map Job.key = p.map Job.key := by
  simp [encode, Function.comp_def]

@[simp] theorem encode_length (t : Tree τ) (d : Nat) (p : Pool τ.T) :
    (encode t d p).length = p.length := List.length_map _

theorem encoded_valid (t : Tree τ) (d : Nat) (v : Valid n p) : Valid n (encode t d p) := by
  refine ⟨by rw [keys]; exact v.1, by rw [encode_length]; exact v.2.1, ?_⟩
  intro i hi
  obtain ⟨j, mem, rfl⟩ := List.mem_map.mp hi
  rw [label_key]
  exact v.2.2 j mem

theorem encode_without (t : Tree τ) (d k : Nat) (p : Pool τ.T) :
    without (encode t d p) k = encode t d (without p k) := by
  unfold encode without
  induction p with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, List.filter_cons, label_key, ih]
    split <;> rfl

theorem Embeds.coordinates (e : Embeds t d p) (m : i ∈ p) :
    (label t d i).l = t.code d 0 (start i) ∧
    (label t d i).r = t.code d 0 (finish i) := by
  have order := e.ord.rank e.short (e.all i m).1 (e.all i m).2 (Token.own i) 0
  simp [label, order]

theorem Embeds.bounded {w : Params} (e : Embeds t w.w p) : Bounded w (encode t w.w p) := by
  intro z hz
  obtain ⟨i, mem, rfl⟩ := List.mem_map.mp hz
  rw [(e.coordinates mem).2]
  simpa using (e.ord.bounds e.short (e.all i mem).2 0).2

theorem Embeds.sep (e : Embeds t d p) (m : i ∈ p) (h : j ∈ p) :
    (label t d i).r ≤ (label t d j).l ↔ i.r ≤ j.l := by
  rw [(e.coordinates m).2, (e.coordinates h).1]
  constructor
  · intro ij
    by_cases yes : i.r ≤ j.l
    · exact yes
    have bad := e.ord.rank e.short (e.all j h).1 (e.all i m).2
      (Token.incompatible _ _ (Domain.apart yes)) 0
    omega
  · intro ij
    exact Nat.le_of_lt (e.ord.rank e.short (e.all i m).2 (e.all j h).1
      ((Token.compatible _ _).mpr ij) 0)

theorem Embeds.pair (e : Embeds t d p) (m : i ∈ p) (h : j ∈ p) :
    Compatible (label t d i) (label t d j) ↔ Compatible i j :=
  or_congr (e.sep m h) (e.sep h m)

theorem Embeds.independent (e : Embeds t d p) (sub : v ⊆ p) :
    Independent (encode t d p) (encode t d v) ↔ Independent p v := by
  constructor
  · intro h
    refine ⟨sub, ?_⟩
    have pw := List.pairwise_map.mp h.2
    exact pw.imp_of_mem (fun mi mj rel => (e.pair (sub mi) (sub mj)).mp rel)
  · intro h
    refine ⟨List.map_subset _ sub, List.pairwise_map.mpr ?_⟩
    exact h.2.imp_of_mem (fun mi mj rel => (e.pair (sub mi) (sub mj)).mpr rel)

theorem lift_list {v : Pool} {f : Job τ.T → Job} (sub : v ⊆ p.map f) :
    ∃ z, z ⊆ p ∧ z.map f = v := by
  induction v with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons y ys ih =>
    obtain ⟨x, m, rfl⟩ := List.mem_map.mp (sub (List.mem_cons_self ..))
    obtain ⟨z, sz, rfl⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    exact ⟨x :: z, List.cons_subset.mpr ⟨m, sz⟩, rfl⟩

theorem Embeds.optimal (e : Embeds t d p) (opt : Optimal (encode t d p) 0 k) :
    MaximumPacking p k := by
  rw [packing_iff] at opt
  obtain ⟨⟨v, h, eq⟩, upper⟩ := opt
  obtain ⟨z, sub, hz⟩ := lift_list h.1
  subst v
  refine ⟨⟨z, (e.independent sub).mp h, by simpa using eq⟩, ?_⟩
  intro y hy
  simpa using upper _ ((e.independent hy.1).mpr hy)

end Interval.OrderedKeys
