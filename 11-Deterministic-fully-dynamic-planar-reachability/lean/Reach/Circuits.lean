module
public import Reach.Reindex

@[expose] public section

/-! Enumerating the orbit of an injective finite successor map. A route
records departure positions. The stopping position is omitted. -/
namespace Reach.Tape
open Flux
variable {X Y : Type}

inductive Line (f : X → X) : X → X → List X → Prop where
  | stop (x) : Line f x x []
  | go {x y l} : Line f (f x) y l → Line f x y (x::l)

abbrev Step (f : X → X) : Rel X := fun x y => f x = y

variable {f : X → X} {x y z : X} {l k : List X}

theorem Line.join (h : Line f x y l) (t : Line f y z k) :
    Line f x z (l++k) := by
  induction h with
  | stop => exact t
  | go _ ih => exact .go (ih t)

theorem Line.breakAt (h : Line f x y (l++k)) :
    ∃ u, Line f x u l ∧ Line f u y k := by
  induction l generalizing x with
  | nil => exact ⟨x,.stop _,h⟩
  | cons a l ih =>
    cases h with
    | go h =>
      obtain ⟨_,p,q⟩ := ih h
      exact ⟨_,.go p,q⟩

theorem Line.start (h : Line f x y l) (long : l ≠ []) : x ∈ l := by
  cases h
  · contradiction
  · exact .head _

theorem Line.endPath (h : Line f x y l) : Path (Step f) x y := by
  induction h with
  | stop => exact .nil
  | go _ ih => exact (Path.edge (E := Step f) rfl).trans ih

theorem Line.around (h : Line f x y l) (m : z ∈ l) :
    Path (Step f) x z ∧ Path (Step f) (f z) y := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp m
  obtain ⟨_,u,v⟩ := h.breakAt
  cases v with
  | go t => exact ⟨u.endPath,t.endPath⟩

theorem Line.next (h : Line f x y l) (m : z ∈ l) : f z ∈ l ∨ f z = y := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp m
  obtain ⟨_,u,v⟩ := h.breakAt
  cases v with
  | go t =>
    by_cases e : b = []
    · subst b; cases t; exact .inr rfl
    · exact .inl (List.mem_append.mpr (.inr (.tail _ (t.start e))))

theorem Line.index (h : Line f x y l) : x :: l.map f = l ++ [y] := by
  induction h with
  | stop => rfl
  | go _ ih => simp only [List.map_cons,List.cons_append,ih]

theorem map_nd {j : X → Y} (nd : l.Nodup)
    (inj : ∀ a, a ∈ l → ∀ b, b ∈ l → j a = j b → a = b) :
    (l.map j).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h,r⟩ := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_,ih r (fun b u c v => inj b (.tail _ u) c (.tail _ v))⟩
    intro m
    obtain ⟨b,t,e⟩ := List.mem_map.mp m
    exact h (inj _ (.tail _ t) _ (.head _) e ▸ t)

structure Ring (f : X → X) (x : X) (l : List X) : Prop where
  line : Line f x x l
  start : x ∈ l
  once : l.Nodup

theorem Ring.closed (h : Ring f x l) (m : y ∈ l) : f y ∈ l := by
  rcases h.line.next m with p|e
  · exact p
  · exact e.symm ▸ h.start

theorem Ring.mem (h : Ring f x l) : y ∈ l ↔ Path (Step f) x y := by
  refine ⟨fun m => (h.line.around m).1,?_⟩
  intro r
  induction r with
  | nil => exact h.start
  | step _ e ih => exact e ▸ h.closed ih

theorem Ring.backward (h : Ring f x l) (m : y ∈ l) : Path (Step f) y x :=
  (Path.edge (E := Step f) rfl).trans (h.line.around m).2

theorem Ring.recut (h : Ring f x (l++y::k)) : Ring f y (y::k++l) := by
  obtain ⟨_,s,t⟩ := h.line.breakAt
  have eq := t
  cases t
  exact ⟨eq.join s,.head _,List.perm_append_comm.nodup_iff.mp h.once⟩

theorem Ring.read (h : Ring f x l) : (l.map f).Perm l := by
  have m := List.Perm.trans (List.Perm.refl (x::l.map f)) (h.line.index ▸
    (show (l++[x]).Perm (x::l) from List.perm_append_comm))
  simpa using m

theorem exists_ring (f : X → X) (inj : Inject f) (A : List X) (all : ∀ a, a ∈ A)
    (x : X) : ∃ l, Ring f x l := by
  classical
  suffices grow : ∀ n a k, Line f (f x) a k → (x::k).Nodup →
      A.length < (x::k).length + n → ∃ l, Ring f x l from
    grow (A.length+1) (f x) [] (.stop _) (by simp) (by simp; omega)
  intro n
  induction n with
  | zero =>
    intro a k _ nd h
    obtain ⟨b,p⟩ := take_labels (L := A) nd (fun i _ => all i)
    have t := p.length_eq
    rw [List.length_append] at t
    omega
  | succ n ih =>
    intro a k path nd h
    by_cases eq : a = x
    · subst a; exact ⟨_,⟨.go path,.head _,nd⟩⟩
    have endFree : a ∉ k := by
      have free : ((x::k).map f).Nodup :=
        map_nd nd (fun _ _ _ _ e => inj e)
      rw [List.map_cons,path.index] at free
      exact fun m => (List.nodup_append.mp free).2.2 _ m _ (.head _) rfl
    refine ih (f a) (k++[a]) (path.join (.go (.stop _))) ?_ ?_
    · rw [← List.cons_append]
      apply List.nodup_append.mpr
      refine ⟨nd,by simp,?_⟩
      simp
      exact ⟨Ne.symm eq,fun _ m e => endFree (e ▸ m)⟩
    · simp at h ⊢; omega

theorem symmetry (inj : Inject f) (A : List X) (all : ∀ a, a ∈ A)
    (h : Path (Step f) x y) : Path (Step f) y x := by
  obtain ⟨l,r⟩ := exists_ring f inj A all x
  exact r.backward (r.mem.mpr h)

end Reach.Tape
