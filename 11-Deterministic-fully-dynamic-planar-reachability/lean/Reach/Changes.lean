module
public import Reach.CutsAt

@[expose] public section

/-! Count changes to ordered support incidences with their two
flag bits. The vertex sets may differ. Deleted and newly arriving
vertices must be marked. -/
namespace Reach.Naming
open Flux Tape Thirds
variable {V Y E J : Type} {p : Ends V E} {q : Ends Y J}
    {r : Dart E → Dart E} {s : Dart J → Dart J} {M : Signal (Dart E)} {N : Signal (Dart J)}
    {a : V → Nat} {b : Y → Nat} {x : Dart E} {y : Dart J}

variable {D : PredV Nat} {t : Signal V} {L : List E} {A : List J} {n : Nat}

abbrev Data := (Nat × Nat) × Bool × Bool

def entry (p : Ends V E) (a : V → Nat) (M : Signal (Dart E)) (x : Dart E) : Data :=
  (key p a x,M x,M (twin x))

def present (p : Ends V E) (a : V → Nat) (M : Signal (Dart E)) (z : Data) :=
  ∃ x, entry p a M x = z

def exits (p : Ends V E) (q : Ends Y J) (a : V → Nat) (b : Y → Nat)
    (M : Signal (Dart E)) (N : Signal (Dart J)) (z : Data) :=
  present p a M z ∧ ¬present q b N z

theorem paired_entry (u : Paired p q M N a b x y) :
    entry p a M x = entry q b N y := by rw [entry,entry,u.pair,u.out,u.back]

theorem star_records [DecidableEq V] (i : Inject a) (sub : Cubic p L)
    (all : ∀ e, e ∈ L) (M : Signal (Dart E)) (v : Nat) :
    Budget (fun z : Data => present p a M z ∧ z.1.1 = v) 3 := by
  by_cases k : ∃ u, a u = v
  · obtain ⟨u,rfl⟩ := k
    refine ⟨(blockAt p L u).map (entry p a M),?_,?_⟩
    · rw [List.length_map]
      exact Nat.le_trans (Nat.le_of_eq (star_size p u L)) (sub u)
    · rintro _ ⟨⟨x,rfl⟩,h⟩
      exact List.mem_map.mpr ⟨_,List.mem_filter.mpr
        ⟨all_slots all x,decide_eq_true (i h)⟩,rfl⟩
  refine ⟨[],by decide,?_⟩
  rintro _ ⟨⟨x,rfl⟩,h⟩
  exact (k ⟨site p x,h⟩).elim

theorem count_records [DecidableEq V] (i : Inject a) (sub : Cubic p L)
    (all : ∀ e, e ∈ L) (M : Signal (Dart E)) (k : Budget D n) :
    Budget (fun z : Data => present p a M z ∧ D z.1.1) (3*n) := by
  obtain ⟨l,h,w⟩ := k
  exact (Budget.many l _ (fun v _ => star_records i sub all M v)).sub (by omega)
    (fun z g => ⟨_,w _ g.2,g.1,rfl⟩)

theorem Edit.count [DecidableEq V] [DecidableEq Y] (e : Edit p q r s M N a b D t)
    (i : Inject a) (j : Inject b) (g : Ports.Simple q)
    (lp : Cubic p L) (lq : Cubic q A) (op : ∀ e, e ∈ L) (oq : ∀ e, e ∈ A)
    (left : ∀ x, ¬D (a x) → ∃ y, a x = b y) (right : ∀ y, ¬D (b y) → ∃ x, a x = b y)
    (k : Budget D n) :
    Budget (exits p q a b M N) (3*n) ∧ Budget (exits q p b a N M) (3*n) := by
  constructor
  · apply (count_records i lp op M k).sub (Nat.le_refl _)
    rintro _ ⟨⟨x,rfl⟩,missing⟩
    refine ⟨⟨x,rfl⟩,?_⟩
    apply Classical.byContradiction
    intro clean
    obtain ⟨w,m⟩ := left (site p x) clean
    obtain ⟨y,_,a,_⟩ := (e.compare _ _ m clean).around _ rfl
    exact missing ⟨y,(paired_entry a).symm⟩
  apply (count_records j lq oq N k).sub (Nat.le_refl _)
  rintro _ ⟨⟨y,rfl⟩,missing⟩
  refine ⟨⟨y,rfl⟩,?_⟩
  apply Classical.byContradiction
  intro clean
  obtain ⟨v,m⟩ := right (site q y) clean
  have u := e.compare _ _ m (by rw [m]; exact clean)
  obtain ⟨x,k,o⟩ := u.onto _ rfl
  obtain ⟨z,_,w,_⟩ := u.around _ k
  obtain rfl := key_inj j g (o.symm.trans w.pair)
  exact missing ⟨x,paired_entry w⟩

end Reach.Naming
