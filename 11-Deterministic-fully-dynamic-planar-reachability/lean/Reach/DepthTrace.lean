module
public import Reach.DepthBounds

@[expose] public section

/-! Read the nested trace at any discovery. The outcome supplies the exact subtrace of the vertex's adjacency and the possible location of its parent. -/
namespace Reach.DF
open Alg Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {V X Y : Type} {E L R : Wave.Arcs} {c k i j x y z p u v w : Nat}
variable {S T U A D : State} {q : Job} {r : Stack}

structure Clock (A : State) : Prop where
  bounds : ∀ {x}, has A x → ranged A x 0 A.2
  compare : ∀ {x y}, has A x → has A y → separate A x y

theorem clock (E L : Wave.Arcs) : Clock (execute E L) := by
  have q (x) (h : has (execute E L) x) : new empty (execute E L) x :=
    ⟨by simp [has,empty,Wave.marked,Tree.tip_get],h⟩
  exact ⟨fun h => (actual E L).bounds (q _ h),fun h k => (actual E L).compare (q _ h) (q _ k)⟩

theorem Clock.distinct (c : Clock A) (u : has A x) (v : has A y) (e : pre A x = pre A y) :
    x=y := by
  have h := (c.bounds u).2.1
  have k := (c.bounds v).2.1
  have m := c.compare u v
  unfold separate sits at m; grind

theorem Clock.no_end (c : Clock A) (u : has A x) (v : has A y) : pre A x ≠ post A y := by
  have h := (c.bounds u).2.1
  have k := (c.bounds v).2.1
  have m := c.compare u v
  unfold separate sits at m; grind

theorem Trace.mono (w : Trace A E i L j) : i ≤ j := by
  induction w <;> omega

theorem Trace.scanned (w : Trace A E i L j) (h : (p,y) ∈ L) : has A y ∧ pre A y < j := by
  induction w with
  | nil => cases h
  | skip a t q ih =>
    rcases List.mem_cons.mp h with h|h
    · cases h; exact ⟨a,Nat.lt_of_lt_of_le t q.mono⟩
    exact ih h
  | take a e q r _ ih =>
    rcases List.mem_cons.mp h with h|h
    · cases h
      have := q.mono; have := r.mono
      exact ⟨a,by rw [pre,e]; dsimp only; omega⟩
    exact ih h

def parented (A : State) (E L : Wave.Arcs) (i x : Nat) :=
  (par A x,x) ∈ L ∨
    has A (par A x) ∧ i ≤ pre A (par A x) ∧ pre A (par A x) < pre A x ∧
      Wave.arc E (par A x) x

theorem Trace.find (c : Clock A) (u : has A y) (w : Trace A E i L j)
    (l : i ≤ pre A y) (h : pre A y < j) :
    Trace A E (pre A y + 1) (next E y) (post A y) ∧ parented A E L i y := by
  induction w with
  | nil => omega
  | skip _ _ _ ih =>
    obtain ⟨f,b⟩ := ih l h
    exact ⟨f,b.imp_left (List.mem_cons_of_mem _)⟩
  | @take i j k R p x a e q r iq ir =>
    have d : pre A x = i := by rw [pre,e]
    have t : post A x = k := by rw [post,e]
    have ne := c.no_end u a
    by_cases b : y=x
    · subst y
      exact ⟨by rw [d,t]; exact q,.inl (by rw [par,e]; exact List.Mem.head _)⟩
    have st : i < pre A y := Nat.lt_of_le_of_ne l (fun v => b (c.distinct u a (v.symm.trans d.symm)))
    by_cases m : pre A y < k
    · obtain ⟨f,g⟩ := iq st m
      refine ⟨f,.inr ?_⟩
      rcases g with g|⟨o,s,z,n⟩
      · obtain ⟨p,n⟩ := next_iff.mp g
        rw [p]; exact ⟨a,by omega,by omega,n⟩
      exact ⟨o,by omega,z,n⟩
    obtain ⟨f,g⟩ := ir (by omega) h
    refine ⟨f,?_⟩
    rcases g with g|⟨o,s,z,n⟩
    · exact .inl (List.mem_cons_of_mem _ g)
    exact .inr ⟨o,by have := q.mono; omega,z,n⟩

end Reach.DF
