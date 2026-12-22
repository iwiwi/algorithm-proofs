module
public import Reach.RailTriples

@[expose] public section

/-! Grouping by the starting endpoint. Each expanded list contains the full live stars of its region. -/
namespace Reach.Rails
open Alg Flux Tape Thirds Bracket
variable {V E F X : Type} {p : Ends V E} {d : Ends F E} {r : Dart E → Dart E}
  {u : E → Nat} {v : V → Nat} {j : Dart E → Nat} {L H : List E} {U : List V} {W : List F}
  {N M : Tree Nat} {S : Foil.Sheet} {T : Foil.Tags} {a : Signal V} {x y z : V}
  {e : E} {w : Dart E} {i k n b : Nat}

def Class (p : Ends V E) (r : Dart E → Dart E)
    (u : E → Nat) (v : V → Nat) (j : Dart E → Nat) (N : Tree Nat) (i : Nat)
    (S : Foil.Sheet) :=
  ∀ t, t ∈ S ↔ ∃ x, partId v N (site p x) = i ∧ Foil.form p r u v j x = t

def slice (N : Tree Nat) (S : Foil.Sheet) := S.flatMap (triple N)

theorem live_slots (h : Inject v) (q : Inject j) (x : Dart (Rail E)) :
    Bay.live (graph p v j) (zone p v j (block v N i)) x ↔
    ∃ w, partId v N (site p w) = i ∧ (x = outer w ∨ x = back w ∨ x = Thirds.inner w) := by
  have s (w : Dart E) (m : x = outer w ∨ x = back w ∨ x = Thirds.inner w) :
      Bay.live (graph p v j) (zone p v j (block v N i)) x ↔ partId v N (site p w) = i := by
    rw [Bay.live,at_dart h q]
    rcases m with rfl|rfl|rfl
    · exact decide_eq_true_iff
    · exact decide_eq_true_iff
    rw [site_inner]; exact decide_eq_true_iff
  exact ⟨fun n => by obtain ⟨w,t⟩ := slots x; exact ⟨w,(s w t).mp n,t⟩,
    fun ⟨w,e,t⟩ => (s w t).mpr e⟩

theorem expand (h : Inject v) (q : Inject j) (e : Inject u)
    (g : Class p r u v j N i S) :
    Bay.Input (graph p v j) (rot r) (zone p v j (block v N i)) (keep p v j (block v N i))
      (edge u j) (dart j) (slice N S) := by
  refine ⟨edges e q,darts q,?_⟩
  intro t
  rw [slice,List.mem_flatMap]
  constructor
  · rintro ⟨y,m,n⟩
    obtain ⟨w,l,rfl⟩ := (g y).mp m
    obtain ⟨a,b,c⟩ := forms h q r u l
    rw [triple,a,b,c] at n
    simp only [List.mem_cons,List.not_mem_nil,or_false] at n
    rcases n with rfl|rfl|rfl
    · exact ⟨_,(live_slots h q _).mpr ⟨w,l,.inl rfl⟩,rfl⟩
    · exact ⟨_,(live_slots h q _).mpr ⟨w,l,.inr (.inl rfl)⟩,rfl⟩
    exact ⟨_,(live_slots h q _).mpr ⟨w,l,.inr (.inr rfl)⟩,rfl⟩
  rintro ⟨x,m,rfl⟩
  obtain ⟨w,l,d⟩ := (live_slots h q _).mp m
  obtain ⟨a,b,c⟩ := forms h q r u l
  refine ⟨_,(g _).mpr ⟨_,l,rfl⟩,?_⟩
  rw [triple,a,b,c]
  rcases d with rfl|rfl|rfl <;> simp [row]

theorem size_slice (N : Tree Nat) (S) : (slice N S).length = 3*S.length := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    rw [slice,List.flatMap_cons,List.length_append,List.length_cons]
    change 3 + (slice N S).length = _
    omega

end Reach.Rails
