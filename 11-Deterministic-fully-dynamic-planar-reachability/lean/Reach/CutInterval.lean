module
public import Reach.SwitchCycles

@[expose] public section

/-! Splitting intervals, disjoint unions and change of dart names. -/
namespace Reach.Wagner
open Flux Tape
variable {X Y : Type} {f : X → X} {g : Y → Y} {a b x y : X} {l k : List X}

theorem line_hit (s : Line f a b l) (m : x ∈ l) (off : x ≠ a) :
    ∃ y, y ∈ l ∧ f y = x := by
  have h := s.index
  have t : x ∈ a::l.map f := by rw [h]; exact List.mem_append_left _ m
  exact List.mem_map.mp ((List.mem_cons.mp t).resolve_left off)

theorem line_tail (s : Line f a b l) (h : a ≠ b) :
    ∃ y, y ∈ l ∧ f y = b := by
  have t : b ∈ a::l.map f := by rw [s.index]; simp
  exact List.mem_map.mp ((List.mem_cons.mp t).resolve_left h.symm)

theorem line_free (s : Line f a b l) (z : l.Nodup) (ne : a ≠ b) (m : x ∈ l) : f x ≠ a := by
  cases s with
  | stop => contradiction
  | @go c d u h =>
    have free := List.nodup_cons.mp z
    have t : f x ∈ u ++ [b] := by
      rw [← h.index]
      simpa using (List.mem_map_of_mem m : f x ∈ (a::u).map f)
    intro e; rw [e] at t
    rcases List.mem_append.mp t with q|q
    · exact free.1 q
    exact ne (List.mem_singleton.mp q)

theorem cut_closed (s : Line f a b l) (z : l.Nodup) (m : a ∈ l) (n : b ∉ l)
    (u : x ∈ l) : turn f a b x ∈ l := by
  have lt : f x ≠ a := line_free s z (fun eq => n (eq ▸ m)) u
  rcases s.next u with h|h
  · rw [turn,trade_else lt (fun (e : f x = b) => n (e ▸ h))]; exact h
  · rw [turn,h,trade_right]; exact m

theorem walk_in {P : X → Prop} (h : ∀ x, P x → P (f x)) (m : P x) (t : Orbit f x y) :
    P y := by
  induction t with
  | nil => exact m
  | step _ e ih => exact e ▸ h _ ih

theorem split_witness (o : Ring f a (a::l++b::k)) : ¬ Orbit (turn f a b) a b := by
  have z := List.nodup_append.mp o.once
  have n : b ∉ a::l := fun m => z.2.2 _ m _ (.head _) rfl
  obtain ⟨_,p,q⟩ := o.line.breakAt
  cases q
  intro t
  apply n
  exact walk_in (P:=fun u => u ∈ a::l) (fun _ => cut_closed p z.1 (.head _) n) (.head _) t

variable [Listed X]

theorem split_interval (i : Inject f) (h : Orbit f a b) (n : a ≠ b) :
    ∃ l k, Ring f a (a::l++b::k) := by
  obtain ⟨w,r⟩ := exists_ring f i _ all a
  have m := r.mem.mpr h
  obtain ⟨l,e⟩ : ∃ l, w = a::l := by
    have step := r.line
    cases step with
    | stop => exact (List.not_mem_nil r.start).elim
    | go => exact ⟨_,rfl⟩
  subst w
  obtain ⟨l,k,rfl⟩ := List.mem_iff_append.mp ((List.mem_cons.mp m).resolve_left n.symm)
  exact ⟨_,_,r⟩

theorem split_turn (i : Inject f) (h : Orbit f a b) (n : a ≠ b) :
    ¬Orbit (turn f a b) a b := by
  obtain ⟨_,_,o⟩ := split_interval i h n
  exact split_witness o

theorem split_count (i : Inject f) (h : Orbit f a b) (n : a ≠ b) :
    cycles (turn f a b) = cycles f + 1 := by
  have e := join_count (turn_inj i _ _) (split_turn i h n)
  rw [turn_twice] at e
  exact e.symm

theorem cut_orbit (i : Inject f) (o : Ring f a (a::l++b::k)) :
    Orbit (turn f a b) a x ↔ x ∈ a::l := by
  have z := List.nodup_append.mp o.once
  have n : b ∉ a::l := fun m => z.2.2 _ m _ (.head _) rfl
  obtain ⟨_,p,q⟩ := o.line.breakAt
  cases q
  constructor
  · intro t
    induction t with
    | nil => exact .head _
    | step _ e ih => exact e ▸ cut_closed p z.1 (.head _) n ih
  intro m
  have t := (o.line.around (List.mem_append_left _ m)).1
  have u := turn_cases (x:=a) (y:=x) (turn_inj i _ _) (split_witness o)
  rw [turn_twice] at u
  rcases u.mp t with w|⟨_,w⟩|⟨w,_⟩
  · exact w
  · exfalso; apply n
    exact walk_in (P:=fun u => u ∈ a::l) (fun _ => cut_closed p z.1 (.head _) n) m w
  · exact (split_witness o w).elim

theorem after_turn (i : Inject f) (a b : X) : cycles (turn f a b) ≤ cycles f + 1 := by
  by_cases e : a = b
  · subst b
    have eq : turn f a a = f := by
      funext x; by_cases t : f x = a
      · rw [turn,t,trade_left]
      rw [turn,trade_else t t]
    rw [eq]; omega
  by_cases h : Orbit f a b
  · exact Nat.le_of_eq (split_count i h e)
  have t : cycles (turn f a b)+1 = cycles f := join_count i h
  omega

omit [Listed X] in
theorem comp_inj {h : X → Y} {Z : Type} {k : Y → Z} (a : Inject k) (b : Inject h) :
    Inject (k ∘ h) := fun {_ _} e => b (a e)

theorem move_cycles [Listed Y] (i : Inject f) (j : Inject g)
    (k : X → Y) (one : Inject k) (onto : ∀ y, ran k y)
    (comm : ∀ x, k (f x) = g (k x)) : cycles g = cycles f := by
  apply parts_transfer k
  · intro x y
    rw [orb_eq j,orb_eq i]
    refine ⟨fun p => ?_,orbit_map comm⟩
    suffices ∀ z, Orbit g (k x) z → ∀ y, k y = z → Orbit f x y from this _ p _ rfl
    intro z h
    induction h with
    | nil => intro y e; rw [one e]; exact .nil
    | @step b c _ h ih =>
      intro y e
      obtain ⟨a,rfl⟩ := onto b
      exact (ih _ rfl).step (one ((comm a).trans (h.trans e.symm)))
  · intro y
    obtain ⟨x,rfl⟩ := onto y
    exact ⟨x,rfl⟩

theorem cycles_comm {u : X → X} (i : Inject f) (j : Inject u) :
    cycles (f ∘ u) = cycles (u ∘ f) :=
  move_cycles (comp_inj j i) (comp_inj i j) f i (onto_inj (f:=f) i) (fun _ => rfl)

omit [Listed X] in
theorem sum_inj (i : Inject f) (j : Inject g) : Inject (Sum.map f g) := by
  rintro (x|x) (y|y) eq
  · exact congrArg _ (i (Sum.inl.inj eq))
  · contradiction
  · contradiction
  exact congrArg _ (j (Sum.inr.inj eq))

omit [Listed X] in
theorem orbit_inl (x : X) (z : X ⊕ Y) :
    Orbit (Sum.map f g) (.inl x) z ↔ ∃ y, z = .inl y ∧ Orbit f x y := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨x,rfl,.nil⟩
    | step _ e ih =>
      obtain ⟨y,rfl,p⟩ := ih
      exact ⟨f y,e.symm,p.step rfl⟩
  rintro ⟨y,rfl,p⟩
  exact orbit_map (k:=Sum.inl) (fun _ => rfl) p

omit [Listed X] in
theorem orbit_inr (x : Y) (z : X ⊕ Y) :
    Orbit (Sum.map f g) (.inr x) z ↔ ∃ y, z = .inr y ∧ Orbit g x y := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨x,rfl,.nil⟩
    | step _ e ih =>
      obtain ⟨y,rfl,p⟩ := ih
      exact ⟨g y,e.symm,p.step rfl⟩
  rintro ⟨y,rfl,p⟩
  exact orbit_map (k:=Sum.inr) (fun _ => rfl) p

theorem cycles_sum [Listed Y] (i : Inject f) (j : Inject g) :
    cycles (Sum.map f g) = cycles f + cycles g := by
  rw [cycles,cycles,cycles,←parts_sum]
  apply parts_eq
  rintro (x|x) (y|y)
  all_goals simp [orb_eq (sum_inj i j),orbit_inl,orbit_inr,orb_eq i,orb_eq j]

end Reach.Wagner
