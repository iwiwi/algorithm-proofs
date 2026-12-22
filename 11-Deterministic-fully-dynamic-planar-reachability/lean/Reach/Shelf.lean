module
public import Reach.TwinTags

@[expose] public section

/-! Combining the logical and physical catalogues of old components. -/
namespace Reach.Thirds
open Flux Tape
variable {V Y E J : Type} {p : Ends V E} {q : Ends Y J}
    {r : Dart E → Dart E} {s : Dart J → Dart J} {M : Signal (Dart E)} {N : Signal (Dart J)}
    {j : Point V E → Nat} {k : Point Y J → Nat} {u : E → J}
    {v : V} {w : Y} {b : Bool} {x : Dart E}

variable {D C : PredV Nat} {old bank left right : Cache}
    {F K : Type} [DecidableEq F] [DecidableEq K] {d : Ends F E} {c : Ends K J}
    {L : List E} {A : List J} {B W : Nat}
    {R : Panel (numberedEdges p j) (side d) (rot r) (rails L)}

theorem branch_cache (ok : Consistent bank) {a l : Layout}
    (g : cached bank l) (f : a.branchOf l) : cached bank a := by
  induction l with
  | leaf => rw [Layout.branchOf] at f; rwa [f]
  | fork _ _ ih =>
    rw [Layout.branchOf] at f
    rcases f with rfl|⟨i,h⟩
    · exact g
    exact ih i (ok.children _ _ g i) h

def tracks (p : Ends V E) (j : Point V E → Nat) (D C : PredV Nat) :=
  ∀ x, C (j x) ↔ D (tag j (owner p x))

theorem tracks_marks (i : Inject j) (p : Ends V E) (D : PredV Nat) :
    tracks p j D (marks p j (D ∘ tag j)) := by
  intro x
  exact ⟨fun ⟨y,m,e⟩ => i e ▸ m,fun h => ⟨_,h,rfl⟩⟩

theorem tracks.unmarked (g : tracks p j D C) {a : Signal Nat} (h : freeOf a D) :
    freeOf (inflate p j a) C := by
  intro l m
  obtain ⟨x,rfl,z⟩ := inflate_on.mp m
  exact fun e => h _ z ((g x).mp e)

variable [DecidableEq E] [DecidableEq J] {t : Signal Y} {z : Signal V}

structure Welcome (q : Ends Y J) (c : Ends K J) (s : Dart J → Dart J) (A : List J)
    (N : Signal (Dart J)) (k : Point Y J → Nat) (t : Signal Y) (B W : Nat)
    (old bank : Cache) (D C : PredV Nat) : Prop where
  access : Accessible (numberedEdges q k) (side c) (rot s) (rails A)
    (arrows q k N) B W bank C (VertexTree.labels q k t)
  matchesOn : Available old bank D C (inflate q k) (tags k t)

theorem Welcome.both (x : Welcome q c s A N k t B W old bank D C)
    (y : Welcome q c s A N k t B W left right D C) :
    Welcome q c s A N k t B W (combined old left) (combined bank right) D C := by
  refine ⟨combined_access x.access y.access,?_⟩
  rintro l ⟨v,h⟩ m
  rcases cache_or.mp h with a|a
  · have w := x.matchesOn _ ⟨v,a⟩ m
    exact ⟨w.1,cache_or.mpr (.inl w.2)⟩
  · have w := y.matchesOn _ ⟨v,a⟩ m
    exact ⟨w.1,cache_or.mpr (.inr w.2)⟩

def EmptyCache : Cache := fun _ _ => False

theorem Welcome.empty : Welcome q c s A N k t B W EmptyCache EmptyCache D C :=
  ⟨fun _ _ _ _ _ _ h => h.elim,fun _ h _ => h.2.elim (fun _ a => a.elim)⟩

theorem empty_consistent : Consistent EmptyCache :=
  ⟨fun _ _ h => h.elim (fun _ a => a.elim),fun _ _ h => h.elim (fun _ a => a.elim)⟩

theorem from_component (h : Archive (arrows p j M) B W R)
    {l : Layout} (part : l.Partition) (names : l.area = tags j z)
    (model : h.layout = l.maps (inflate p j)) (full : ∃ U : List K, Universe U)
    (i : Inject j) (new : Inject k) (flags : tracks p j D C) {a : Signal V}
    (flat : parallel p (D ∘ tag j) a)
    (ok : coincides p q r s M N j k u (D ∘ tag j) a (VertexTree.labels q k t)) :
    Welcome q c s A N k t B W l.archive h.bank D C := by
  have inScope : R.area = inflate p j l.area := by
    rw [← h.layout_area,model,Layout.maps_area]
  have old : ∀ v, R.area v = true → ∃ x, j x = v := by
    intro v m; rw [inScope] at m
    obtain ⟨x,e,_⟩ := inflate_on.mp m
    exact ⟨_,e⟩
  have marked : ∀ v, marks p j (D ∘ tag j) v → C v := by
    rintro _ ⟨x,m,rfl⟩; exact (flags x).mpr m
  obtain ⟨_,change⟩ := local_change i new old marked flat ok
  refine ⟨h.local_access full change,?_⟩
  rintro w ⟨f,m⟩ covered
  have u := Layout.stored.mp m
  obtain ⟨s,g⟩ := part.inherits u
  rw [names] at g
  rw [← (stars new ok).lift new s g covered f]
  exact ⟨by rw [Layout.maps_area]; exact flags.unmarked f,
    branch_cache h.consistent h.saved (by rw [model]; exact Layout.branchOf_maps _ u)⟩

end Reach.Thirds
