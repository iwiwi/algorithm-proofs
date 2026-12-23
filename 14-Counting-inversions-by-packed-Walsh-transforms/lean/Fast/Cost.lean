module

public import Fast.Circuit

@[expose] public section
namespace Fast

abbrev Rows (F I : Type) := I → F
abbrev Map (F I J : Type) := (I → F) → J → F

variable {F Ω I J K L : Type} [Field F] {c d : ℕ}

theorem Cost.apply {f : Map F I J} (h : Cost f c)
    {S : Set (Wire F Ω)} (x : Ω → I → F) (e : ∀ i, (fun ω => x ω i) ∈ S) :
    Can S (Set.range fun j ω => f (x ω) j) c := by
  apply (h x).src
  rintro _ ⟨i,rfl⟩
  exact e i

namespace Cost

variable {f : Map F I J} {g : Map F J K}

theorem more (h : Cost f c) (e : c ≤ d) : Cost f d := fun ⦃_⦄ x => (h x).more e

theorem eq (h : Cost f c) {g : Map F I J} (e : ∀ x i, f x i = g x i) : Cost g c := by
  rwa [← (show f = g from funext fun x => funext (e x))]

theorem comp (a : Cost f c) (b : Cost g d) :
    Cost (fun x => g (f x)) (c+d) := fun ⦃_⦄ x => (a x).trans (b (fun ω => f (x ω)))

theorem reindex (e : J → I) : Cost (fun x : I → F => fun j => x (e j)) 0 := by
  intro Ω x
  apply Can.free
  rintro _ ⟨i,rfl⟩
  exact ⟨e i,rfl⟩

theorem pre (h : Cost f c) (e : I → K) :
    Cost (fun x => f (fun i => x (e i))) c := by
  simpa using (reindex e).comp h

theorem post (h : Cost f c) (e : L → J) : Cost (fun x l => f x (e l)) c := by
  simpa using h.comp (reindex e)

/-- Transform an arbitrary number of slices using the same cost guarantee. -/
theorem batch [Fintype K] (h : Cost f c) :
    Cost (fun x : K × I → F => fun t : K × J => f (fun i => x (t.1,i)) t.2)
      (Fintype.card K * c) := by
  intro Ω x
  refine Can.parallel (fun k => Set.range fun j ω => f (fun i => x ω (k,i)) j)
    (fun k => h.apply (S:=Set.range fun i ω => x ω i) (fun ω i => x ω (k,i)) (fun i => ⟨(k,i),rfl⟩)) ?_
  rintro _ ⟨⟨k,j⟩,rfl⟩
  exact ⟨k,j,rfl⟩

theorem slices [Fintype K] (h : Cost f c) (e : K → I → L) (a : Ω → K) (b : Ω → J) :
    Cost (fun x : L → F => fun t : Ω => f (fun i => x (e (a t) i)) (b t))
      (Fintype.card K * c) :=
  ((h.batch (K:=K)).pre (fun u => e u.1 u.2)).post (fun t => (a t,b t))

theorem vary [Fintype K] {f : K → Map F I J} (h : ∀ k, Cost (f k) c) :
    Cost (fun x : K × I → F => fun t : K × J => f t.1 (fun i => x (t.1,i)) t.2)
      (Fintype.card K * c) := by
  intro Ω x
  refine Can.parallel (fun k => Set.range fun j ω => f k (fun i => x ω (k,i)) j)
    (fun k => (h k).apply (S:=Set.range fun i ω => x ω i) (fun ω i => x ω (k,i)) (fun i => ⟨(k,i),rfl⟩)) ?_
  rintro _ ⟨⟨k,j⟩,rfl⟩
  exact ⟨k,j,rfl⟩

theorem two [Fintype J] (a b : J → F) (l r : J → I) :
    Cost (fun x : I → F => fun j => a j*x (l j) + b j*x (r j)) (Fintype.card J) := by
  intro Ω x
  rw [← Nat.mul_one (Fintype.card J)]
  exact Can.each fun j => Can.combine (Set.mem_range_self (l j)) (Set.mem_range_self (r j))
    _ _ (fun _ => rfl)

theorem scalar [Fintype J] (h : Cost f c) (a : J → F) :
    Cost (fun x j => a j * f x j) (c + Fintype.card J) := by
  apply (h.comp (two a (fun _ => 0) id id)).eq
  intro x j
  simp

theorem linear [Fintype I] [Fintype J] (a : J → I → F) (e : I → K) :
    Cost (fun x : K → F => fun j => ∑ i, a j i * x (e i))
       (Fintype.card J * (Fintype.card I + 1)) := by
  intro Ω x
  exact Can.mat (f:=fun i ω => x ω (e i)) a (fun i => ⟨e i,rfl⟩) (fun _ _ => rfl)

theorem reduce [Fintype I] [Fintype J] (a : J → I → F) (e : J → I → K) :
    Cost (fun x : K → F => fun j => ∑ i, a j i * x (e j i))
      (Fintype.card J * (Fintype.card I + 1)) := by
  intro Ω x
  apply Can.each
  intro j
  exact Can.sum Finset.univ (fun i ω => x ω (e j i)) (a j) (fun i _ => ⟨e j i,rfl⟩)

theorem add [Fintype J] {g : Map F I J} (h : Cost f c) (k : Cost g d) :
    Cost (fun x j => f x j + g x j) (c+d+Fintype.card J) := by
  intro Ω x
  apply ((h x).pair (k x)).trans
  rw [← Nat.mul_one (Fintype.card J)]
  apply Can.each
  intro j
  exact Can.combine (x:=fun ω => f (x ω) j) (y:=fun ω => g (x ω) j)
    (.inl ⟨j,rfl⟩) (.inr ⟨j,rfl⟩) 1 1 (by simp)

theorem sum [Fintype J] [Fintype K] {f : K → Map F I J} (h : ∀ k, Cost (f k) c) :
    Cost (fun x j => ∑ k, f k x j)
      (Fintype.card K * c + Fintype.card J * (Fintype.card K + 1)) := by
  apply ((vary h).pre (fun t => t.2)).comp
    (g:=fun y j => ∑ k, y (k,j))
  apply (reduce (F:=F) (fun _ _ => 1) (fun j k => (k,j))).eq
  intro x j
  simp

end Cost
end Fast
