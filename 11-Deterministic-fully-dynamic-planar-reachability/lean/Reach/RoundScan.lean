module
public import Reach.RoundMarks

@[expose] public section

/-! A direct fold invariant for the actual trie updates. Once an endpoint is covered it remains covered. -/
namespace Reach.Bracket
open Flux Tape Thirds Pairs Alg
variable {V E : Type} {p : Ends V E} {r : Dart E → Dart E} {u : E → Nat} {v : V → Nat}
  {j : Dart E → Nat} {S : Foil.Sheet} {T : Foil.Tags} {L : List E} {U : List V}
  {B C : V → VertexTree V} {N M : Tree Nat} {x y z : V} {e b : E} {m : PredV E} {k i n : Nat}

theorem Marks.add (t : Marks p v B N m M) (q : Names v B N)
    (a : joins p e x y) (h : ¬blocked (qends p B) m e) :
    Marks p v B N (Free.insert m e) (twinSet M (partId v N x,partId v N y)) := by
  constructor
  · intro z k
    have l : ¬meets (qends p B) e (rep B z) := fun w => k ⟨e,.inr rfl,w⟩
    rw [both q a z,ite_eq_right l]
    exact t.free _ fun ⟨w,d,g⟩ => k ⟨w,.inl d,g⟩
  rintro z b (g|rfl) w
  · have l : ¬meets (qends p B) e (rep B z) := fun l => h (stop ⟨_,g,w⟩ l)
    rw [both q a z,ite_eq_right l,t.held _ _ g w]
  rw [both q a z,ite_eq_left w]

variable [DecidableEq V]
namespace Stage
variable (s : Stage p r u v j S T L B N k)
include s

theorem progress (a : selection p L B m) (q : Marks p v B N m M)
    (t : fits p L B e) (w : joins p e x y) :
    ∃ b, selection p L B b ∧ Marks p v B N b (offer M (partId v N x,partId v N y)) ∧
      extendsOn m b ∧ blocked (qends p B) b e := by
  by_cases d : blocked (qends p B) m e
  · exact ⟨m,a,by rw [offer,ite_eq_left ((q.test w).mpr d)]; exact q,fun _ e => e,d⟩
  rw [offer,ite_eq_right (mt (q.test w).mp d)]
  exact ⟨_,a.add t d,q.add s.key w d,fun _ g => .inl g,.inl ⟨e,.inr rfl,.inl rfl⟩⟩

theorem scan (A : Wave.Arcs) (l : A ⊆ jobs (arcs S T N))
    (a : selection p L B m) (q : Marks p v B N m M) :
    ∃ b, selection p L B b ∧ Marks p v B N b (A.foldl offer M) ∧ extendsOn m b ∧
      ∀ z ∈ A, ∃ x y, (partId v N x,partId v N y) = z ∧
        (hits p B b x ∨ hits p B b y) := by
  induction A generalizing m M with
  | nil => exact ⟨_,a,q,fun _ g => g,by simp⟩
  | cons z A ih =>
    obtain ⟨e,x,y,t,w,rfl⟩ := s.tasks (l (.head _))
    obtain ⟨b,h,k,d,c⟩ := s.progress a q t w
    obtain ⟨f,r,m,v,o⟩ := ih (fun _ g => l (.tail _ g)) h k
    refine ⟨f,r,m,fun _ g => v _ (d _ g),?_⟩
    intro t z
    rcases List.mem_cons.mp z with rfl|p
    · exact ⟨x,y,rfl,by
        have m := locked v c
        rcases w with w|w <;> simp only [blocked,qends,relabel,w,hits,or_comm] at m ⊢ <;> exact m⟩
    exact o t p

theorem maximal :
    ∃ m, full p L B m ∧ Marks p v B N m (greedy (jobs (arcs S T N))) := by
  obtain ⟨m,a,g,_,c⟩ := s.scan _ (fun _ h => h)
    (empty _ _ _) (initial_marks _ _ _ _)
  refine ⟨m,⟨a,fun e t => ?_⟩,g⟩
  obtain ⟨x,y,h,v⟩ := c _ (s.present t)
  obtain ⟨l,r⟩ := Prod.mk.inj h
  unfold hits at v
  rw [(s.key.ids _ _).mp l,(s.key.ids _ _).mp r] at v
  exact v

end Stage

end Reach.Bracket
