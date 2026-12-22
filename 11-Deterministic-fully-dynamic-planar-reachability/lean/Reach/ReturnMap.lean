module
public import Reach.Circuits

@[expose] public section

/-! Compressing a permutation to selected positions. The arcs of the
return map are the literal departure lists up to the next selected
position. Concatenation recovers every route with selected ends. -/
namespace Reach.Tape
open Flux
variable {X B : Type} {f : X → X} {sel : X → Prop} {x y z : X} {l k : List X}

structure First (f : X → X) (sel : X → Prop) (x y : X) (l : List X) : Prop where
  walk : Line f x y l
  hit : sel y
  openRun : ∀ v, v ∈ l → ¬sel v

def Leg (f : X → X) (sel : X → Prop) (x y : X) (l : List X) :=
  ∃ t, l = x :: t ∧ First f sel (f x) y t

theorem nil_line (h : Line f x y []) : x = y := by cases h; rfl

theorem step_line (h : Line f x y (z::l)) :
    x = z ∧ Line f (f x) y l := by cases h; exact ⟨rfl,by assumption⟩

theorem first (h : Line f x y l) (m : sel y) :
    ∃ u a b, l = a++b ∧ First f sel x u a ∧ Line f u y b := by
  induction h with
  | stop x => exact ⟨x,[],[],rfl,⟨.stop _,m,by simp⟩,.stop _⟩
  | @go x y l h ih =>
    by_cases s : sel x
    · exact ⟨x,[],_,rfl,⟨.stop _,s,by simp⟩,.go h⟩
    obtain ⟨w,a,b,rfl,p,q⟩ := ih m
    exact ⟨w,x::a,b,rfl,⟨.go p.walk,p.hit,by
      intro v t; rcases List.mem_cons.mp t with rfl|t
      · exact s
      · exact p.openRun v t⟩,q⟩

theorem First.unique (h : First f sel x y l) (t : First f sel x z k) :
    y = z ∧ l = k := by
  obtain ⟨h,s,a⟩ := h
  induction h generalizing k with
  | stop =>
    obtain ⟨t,_,u⟩ := t
    cases t with
    | stop => exact ⟨rfl,rfl⟩
    | go => exact False.elim (u _ (.head _) s)
  | @go x y l d ih =>
    obtain ⟨t,g,u⟩ := t
    cases t with
    | stop => exact False.elim (a _ (.head _) g)
    | go r =>
      obtain ⟨e,l⟩ := ih ⟨r,g,fun v j => u v (.tail _ j)⟩ s (fun v j => a v (.tail _ j))
      exact ⟨e,congrArg _ l⟩

theorem Leg.unique (h : Leg f sel x y l) (t : Leg f sel x z k) :
    y = z ∧ l = k := by
  obtain ⟨a,rfl,p⟩ := h
  obtain ⟨b,rfl,q⟩ := t
  obtain ⟨rfl,rfl⟩ := p.unique q
  exact ⟨rfl,rfl⟩

theorem Leg.walk (h : Leg f sel x y l) : Line f x y l := by
  obtain ⟨a,rfl,p⟩ := h
  exact .go p.walk

theorem Leg.filter {pred : Signal X} (h : Leg f sel x y l) (start : sel x)
    (rule : ∀ z, z ∈ l → (pred z = true ↔ sel z)) : l.filter pred = [x] := by
  obtain ⟨a,rfl,p⟩ := h
  have yes := (rule _ (.head _)).mpr start
  have off : a.filter pred = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z m
    obtain ⟨b,c⟩ := List.mem_filter.mp m
    exact p.openRun z b ((rule _ (.tail _ b)).mp c)
  simp [yes,off]

def imageOf (atPos : B → X) (x : X) := ∃ b, atPos b = x

structure Compression (f : X → X) (atPos : B → X) (g : B → B)
    (arc : B → List X) : Prop where
  inject : Inject atPos
  leg : ∀ b, Leg f (imageOf atPos) (atPos b) (atPos (g b)) (arc b)

theorem compress (f : X → X) (inj : Inject f) (A : List X) (all : ∀ x, x ∈ A)
    (atPos : B → X) (one : Inject atPos) :
    ∃ g arc, Compression f atPos g arc := by
  classical
  have pick (b : B) :
      ∃ c l, Leg f (imageOf atPos) (atPos b) (atPos c) l := by
    obtain ⟨u,h⟩ := exists_ring f inj A all (atPos b)
    have nonempty : u ≠ [] := fun e => by have := h.start; simp [e] at this
    have w := h.line
    cases w with
    | stop => contradiction
    | go t =>
      obtain ⟨y,a,_,_,s,_⟩ := first t (show imageOf atPos (atPos b) from ⟨_,rfl⟩)
      obtain ⟨c,rfl⟩ := s.hit
      exact ⟨c,_,_,rfl,s⟩
  have second (b : B) := Classical.choose_spec (pick b)
  exact ⟨_,_,one,fun b => Classical.choose_spec (second b)⟩

variable {g : B → B} {atPos : B → X} {arc : B → List X} {a b : B}

theorem Compression.split (h : Compression f atPos g arc)
    (line : Line f (atPos a) (atPos b) l) :
    ∃ u, Line g a b u ∧ l = u.flatMap arc := by
  suffices ∀ n, l.length ≤ n → ∃ u, Line g a b u ∧ l = u.flatMap arc from
    this l.length (Nat.le_refl _)
  intro n
  induction n generalizing l a with
  | zero =>
    intro short
    have zero := List.eq_nil_of_length_eq_zero (by omega : l.length = 0)
    subst l
    have eq : atPos a = atPos b := nil_line line
    obtain rfl := h.inject eq
    exact ⟨[],.stop _,rfl⟩
  | succ n ih =>
    intro short
    cases l with
    | nil =>
      have eq : atPos a = atPos b := nil_line line
      obtain rfl := h.inject eq
      exact ⟨[],.stop _,rfl⟩
    | cons x l =>
      have eq : atPos a = x := (step_line line).1
      subst x
      have path : Line f (f (atPos a)) (atPos b) l := (step_line line).2
      obtain ⟨y,t,u,rfl,p,q⟩ := first path (show imageOf atPos (atPos b) from ⟨_,rfl⟩)
      have v : Leg f (imageOf atPos) (atPos a) y (atPos a::t) := ⟨t,rfl,p⟩
      obtain ⟨rfl,e⟩ := (h.leg a).unique v
      obtain ⟨d,s,rfl⟩ := ih q (by simp at short; omega)
      exact ⟨a::d,.go s,by simp [e]⟩

theorem Compression.project (h : Compression f atPos g arc)
    {pred : Signal X} (rule : ∀ z, z ∈ l → (pred z = true ↔ imageOf atPos z))
    {u : List B} (expand : l = u.flatMap arc) :
    l.filter pred = u.map atPos := by
  subst l
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.flatMap_cons] at rule ⊢
    rw [List.filter_append,(h.leg a).filter ⟨a,rfl⟩ (fun _ m => rule _ (List.mem_append.mpr (.inl m))),
      ih (fun _ m => rule _ (List.mem_append.mpr (.inr m)))]
    rfl

end Reach.Tape
