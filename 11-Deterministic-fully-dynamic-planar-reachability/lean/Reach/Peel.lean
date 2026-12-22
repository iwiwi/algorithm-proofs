module
public import Reach.Flux

@[expose] public section

/-! Leaf elimination, both for coloring a forest and for solving its
binary incidence equations. The elimination order records the chosen
leaf of each remaining edge. -/
namespace Reach.Flux

variable {X E : Type} [DecidableEq X]
abbrev Choices (X E : Type) := List (E × X)
def names (L : Choices X E) := L.map Prod.fst

inductive Order (p : Ends X E) : Choices X E → Prop
  | nil : Order p []
  | cons {e : E} {v : X} {L : Choices X E} :
      e ∉ names L → column p e v = true →
      (∀ a, a ∈ names L → ¬meets p a v) → Order p L → Order p ((e,v)::L)

def Forest (p : Ends X E) (L : List E) := ∃ C, Order p C ∧ names C = L

variable {p : Ends X E} {L : Choices X E}

omit [DecidableEq X] in
theorem names_cons (e : E) (v : X) (L : Choices X E) :
    names ((e,v)::L) = e :: names L := rfl

theorem nodup (o : Order p L) : (names L).Nodup := by
  induction o with
  | nil => exact List.nodup_nil
  | cons fresh _ _ _ ih => exact List.nodup_cons.mpr ⟨fresh,ih⟩

theorem read_leaf {v : X} {e : E} (hit : column p e v = true)
    (miss : ∀ a, a ∈ names L → ¬meets p a v) (s : Signal E) :
    balance p (names ((e,v)::L)) s v = s e := by
  simp [names_cons,balance,plus,bit,hit,unused s miss]

theorem unique (o : Order p L) {a b : Signal E}
    (eq : balance p (names L) a = balance p (names L) b) :
    ∀ e, e ∈ names L → a e = b e := by
  induction o with
  | nil => simp [names]
  | @cons e v C fresh hit miss _ ih =>
    have first := congrFun eq v
    rw [read_leaf hit miss,read_leaf hit miss] at first
    have tail : balance p (names C) a = balance p (names C) b := by
      funext u
      have k := congrFun eq u
      simp only [names_cons,balance,plus,first,Bool.xor_right_inj] at k
      exact k
    intro f m
    rcases List.mem_cons.mp m with rfl | m
    · exact first
    · exact ih tail _ m

theorem toggle (p : Ends X E) (c : Signal X) (e : E) (v : X) :
    delta p (plus c (unit v)) e = (delta p c e ^^ column p e v) := by
  simp only [delta,plus,unit,column]
  simp only [eq_comm (a := (p e).1) (b := v),eq_comm (a := (p e).2) (b := v)]
  simp only [Bool.xor_assoc]
  rw [Bool.xor_left_comm (decide (v = (p e).1))]

theorem potential (o : Order p L) (s : Signal E) :
    ∃ c, ∀ e, e ∈ names L → delta p c e = s e := by
  induction o with
  | nil => exact ⟨zero,by simp [names]⟩
  | @cons e v C _ hit miss _ ih =>
    obtain ⟨c,h⟩ := ih
    by_cases eq : delta p c e = s e
    · refine ⟨c,?_⟩
      intro f m
      rcases List.mem_cons.mp m with rfl | m
      · exact eq
      · exact h _ m
    · refine ⟨plus c (unit v),?_⟩
      intro f m
      rw [toggle]
      rcases List.mem_cons.mp m with rfl | m
      · rw [hit]
        cases a : delta p c f <;> cases b : s f <;> simp_all
      · have out := miss _ m
        simp [meets] at out
        simp [column,plus,unit,out,h _ m]

variable [DecidableEq E]

def solve (p : Ends X E) : Choices X E → Signal X → Signal E × Signal X
  | [],q => (zero,q)
  | (e,v)::C,q =>
    let (z,r) := solve p C (plus q (bit p e (q v)))
    (fun a => if a = e then q v else z a,r)

theorem untouched {e : E} (m : e ∉ names L) (p : Ends X E) (q : Signal X) :
    (solve p L q).1 e = false := by
  induction L generalizing q with
  | nil => rfl
  | cons a C ih =>
    obtain ⟨f,u⟩ := a
    simp only [names_cons,List.mem_cons,not_or] at m
    simp only [solve,ite_eq_right m.1,ih m.2]

theorem conservation (o : Order p L) (q : Signal X) :
    plus (balance p (names L) (solve p L q).1) (solve p L q).2 = q := by
  induction o generalizing q with
  | nil => exact left_zero _
  | @cons e v C fresh hit miss rest ih =>
    let next := plus q (bit p e (q v))
    let s := solve p C next
    have change : balance p (names C) (solve p ((e,v)::C) q).1 =
        balance p (names C) s.1 := by
      apply congruent
      intro a m
      have ne : a ≠ e := fun eq => fresh (eq ▸ m)
      simp only [solve,ite_eq_right ne,s,next]
    rw [names_cons,balance,change]
    have same : (solve p ((e,v)::C) q).1 e = q v := by simp [solve]
    rw [same]
    have h : plus (balance p (names C) s.1) s.2 = next := ih next
    change plus (plus (bit p e (q v)) (balance p (names C) s.1)) s.2 = q
    funext x
    have t := congrFun h x
    unfold plus at t ⊢
    rw [Bool.xor_assoc,t]
    simp [next,plus,Bool.xor_left_comm]

theorem exact_zero (o : Order p L) (s : Signal E) :
    (solve p L (balance p (names L) s)).2 = zero := by
  induction o with
  | nil => rfl
  | @cons e v C fresh hit miss rest ih =>
    let q := balance p (names ((e,v)::C)) s
    have first : q v = s e := read_leaf hit miss s
    have change : plus q (bit p e (q v)) = balance p (names C) s := by
      rw [first,swap]
      exact recover _ _
    change (solve p C (plus q (bit p e (q v)))).2 = _
    rw [change]
    exact ih

theorem solvable (o : Order p L) (q : Signal X) :
    (solve p L q).2 = zero ↔ ∃ s, balance p (names L) s = q := by
  constructor
  · intro k
    have h := conservation o q
    rw [k,right_zero] at h
    exact ⟨_,h⟩
  · rintro ⟨s,rfl⟩
    exact exact_zero o s

def Spans (p : Ends X E) (tree full : List E) :=
  ∀ e, e ∈ full → Path (links p (fun a => a ∈ tree)) (p e).1 (p e).2

/-- A feasible unrestricted vector can be moved onto a spanning forest.
Used to justify setting all other variables to zero. -/
theorem reduce {tree full : List E} (nd : tree.Nodup) (h : Spans p tree full)
    (s : Signal E) : ∃ t, balance p tree t = balance p full s := by
  induction full with
  | nil => exact ⟨zero,no_flow _ _ _ (fun _ _ => rfl)⟩
  | cons e l ih =>
    obtain ⟨y,tail⟩ := ih (fun a m => h a (.tail _ m))
    by_cases v : s e = true
    · obtain ⟨x,eq,_⟩ := along p nd (fun _ m => m) (h _ (.head _))
      refine ⟨plus x y,?_⟩
      rw [balance,sum,tail,eq,v,bit_true]
      rfl
    · refine ⟨y,?_⟩
      rw [balance,show s e = false by simpa using v,bit_false,left_zero,tail]

theorem correct {other : List E} (o : Order p L)
    (disjoint : ∀ e, e ∈ other → e ∉ names L)
    (span : Spans p (names L) (names L ++ other)) (q : Signal X) :
    ((solve p L q).2 = zero ↔ ∃ s, balance p (names L ++ other) s = q) ∧
    ((solve p L q).2 = zero → balance p (names L ++ other) (solve p L q).1 = q) := by
  have out : balance p other (solve p L q).1 = zero :=
    no_flow p _ _ (fun e m => untouched (disjoint _ m) p q)
  have works (k : (solve p L q).2 = zero) :
      balance p (names L ++ other) (solve p L q).1 = q := by
    have solved := conservation o q
    rw [k,right_zero] at solved
    rw [concat,out,right_zero,solved]
  refine ⟨⟨fun k => ⟨_,works k⟩,?_⟩,works⟩
  rintro ⟨s,rfl⟩
  rw [solvable o]
  exact reduce (nodup o) span s

end Reach.Flux
