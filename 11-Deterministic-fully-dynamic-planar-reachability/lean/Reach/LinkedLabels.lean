module
public import Reach.RayTickets

@[expose] public section

/-! Short labels from a spanning tree of the live graph. Isolated vertices use the equality test. -/
namespace Reach.Paths
open Wagner _root_.Reach.Sep Flux Tape
variable {V X E : Type} {G T : Rel V} {r : V} {d : V → Nat} {x y z : X}

variable [Listed V] {u v : V} {A : PredV V} {k : Nat}

structure Labeled (G : Rel V) (A : PredV V) (k : Nat) (L : V → List (Ticket V)) : Prop where
  short : ∀ v, (L v).length ≤ 12*k
  bounded : ∀ v t, t ∈ L v → small t
  live : ∀ v t, t ∈ L v → endAt (plain G) t.ray
  sound : ∀ u v, accepts (L u) (L v) → Path G u v
  cover : ∀ u v, A u → A v → Path G u v → u = v ∨ accepts (L u) (L v)

theorem tickets_hit {M N : List V}
    (l : linked (plain G)) (a : endAt (plain G) r) (b : endAt (plain G) u)
    (c : endAt (plain G) v) (s : Span (plain G) T r d) (w : V)
    (i : w ∈ M) (j : w ∈ N) (live : endAt (plain G) w)
    (h : hit G (fun z => Path T z w) u v) :
    accepts (tickets G T r u M) (tickets G T r v N) := by
  obtain ⟨z,t,q,p⟩ := h
  have e : endAt (plain G) z := by
    clear q p i j
    induction t with
    | nil => exact live
    | step _ e ih => exact ih (s.tree.present _ _ e).1
  have x := window_mem (l _ _ a b) (l _ _ a e) (.inl q)
  have y := window_mem (l _ _ a c) (l _ _ a e) (.inr p)
  exact ⟨_,tickets_mem.mpr ⟨w,i,_,x,rfl⟩,_,tickets_mem.mpr ⟨w,j,_,y,rfl⟩,issue_complete t q p⟩

theorem tree_labels (c : Drawing (plain G)) (s : Span (plain G) T r d)
    (h : aligned G T r) (l : linked (plain G))
    (a : ∀ v, A v → endAt (plain G) v) (b : size A < 2^k) :
    ∃ L, Labeled G A k L := by
  obtain ⟨M,f,g,w⟩ := traces c s k A a b
  refine ⟨fun v => tickets G T r v (M v),?_,?_,?_,?_,?_⟩
  · intro v; rw [tickets_length]; have := f v; omega
  · intro v t m
    obtain ⟨x,_,i,_,rfl⟩ := tickets_mem.mp m
    exact issue_small _ _ _ _ _ _
  · intro v t m
    obtain ⟨x,y,i,_,rfl⟩ := tickets_mem.mp m
    exact g _ _ y
  · rintro u v ⟨i,t,j,q,y⟩
    obtain ⟨_,_,_,_,rfl⟩ := tickets_mem.mp t
    obtain ⟨_,_,_,_,rfl⟩ := tickets_mem.mp q
    exact issue_sound h s y
  intro u v m n p
  obtain ⟨z,x,y,q⟩ := w _ _ m n p
  exact .inr (tickets_hit l s.tree.root (a _ m) (a _ n) s z x y (g _ _ x) q)

omit [Listed V] in
theorem weakness (t : Path G u v) : Path (plain G) u v := by
  apply t.expand
  intro x y e
  by_cases h : x=y
  · subst y; exact .nil
  exact .edge ⟨h,.inl e⟩

omit [Listed V] in
theorem starts (t : Path G u v) (n : u ≠ v) : endAt (plain G) u := by
  have p := weakness t
  clear t
  induction p with
  | nil => exact (n rfl).elim
  | @step x y _ e ih =>
    by_cases h : u=x
    · subst x; exact ⟨_,e⟩
    exact ih h

omit [Listed V] in
theorem finishes (t : Path G u v) (n : u ≠ v) : endAt (plain G) v := by
  cases weakness t with
  | nil => exact (n rfl).elim
  | step _ e => exact ⟨_,plain_sym _ e⟩

theorem linked_labels (l : linked (plain G)) (a : allowed (plain G))
    (h : size A < 2^k) : ∃ L, Labeled G A k L := by
  by_cases t : ∃ v, endAt (plain G) v
  · obtain ⟨c⟩ := connected_drawing _ _ (plain_sym G) (plain_simple G) a l t
    obtain ⟨r,j⟩ := t
    obtain ⟨T,s,w⟩ := alternating_tree l j
    obtain ⟨L,m⟩ := tree_labels (A:=A ⋒ endAt (plain G)) c s w l
      (fun _ b => b.2) (Nat.lt_of_le_of_lt (size_mono (fun _ b => b.1)) h)
    refine ⟨L,m.short,m.bounded,m.live,m.sound,?_⟩
    intro u v x y p
    by_cases n : u=v
    · exact .inl n
    exact m.cover _ _ ⟨x,starts p n⟩ ⟨y,finishes p n⟩ p
  refine ⟨fun _ => [],(fun _ => by simp),(fun _ _ h => by cases h),
    (fun _ _ h => by cases h),?_,?_⟩
  · rintro _ _ ⟨_,m,_⟩; cases m
  exact fun u v _ _ p => .inl (Classical.byContradiction fun n => t ⟨u,starts p n⟩)

end Reach.Paths
