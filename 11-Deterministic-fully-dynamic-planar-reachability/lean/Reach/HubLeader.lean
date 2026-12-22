module
public import Reach.HubPaths

@[expose] public section

/-! The first variable whose two copies meet a target component. The same prefix is skipped in both copies. -/
namespace Reach.Hub
open Alg Word
variable {I J K X Y Z : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {n i j x y z k : Nat}
variable {G H : Wiring} {a b c : Lit} {s : Nat → Bool} {l r : Bool}
variable {L M N : List Nat} {T : Tree Bool}

def seed (x : Nat) : Wave.Seeds Bool :=
  [(address (x,false),false),(address (x,true),true)]

def seeds (L : List Nat) : Wave.Seeds Bool := L.flatMap seed

def run (G H : Wiring) (L : List Nat) :=
  Wave.search (graph (wire G H)) (seeds L)

def sign (T : Tree Bool) (x : Nat) := (T.get (address (x,false))).getD false

def Hits (G H : Wiring) (a : Lit) (x : Nat) := ∃ l, Path (rule2 G H) (x,l) a

def Skips (G H : Wiring) (a : Lit) (L : List Nat) := ∀ x ∈ L, ¬Hits G H a x

theorem leader (q : ∃ x ∈ L, Hits G H a x) :
    ∃ M x N l, L = M ++ x::N ∧ Skips G H a M ∧ Path (rule2 G H) (x,l) a := by
  induction L with
  | nil => simp at q
  | cons y R ih =>
    by_cases e : Hits G H a y
    · obtain ⟨l,r⟩ := e
      exact ⟨[],y,R,l,rfl,(by simp [Skips]),r⟩
    obtain ⟨x,m,k⟩ := q
    have t : x ∈ R := (List.mem_cons.mp m).resolve_left (fun z => e (z ▸ k))
    obtain ⟨M,x,N,l,rfl,p,v⟩ := ih ⟨x,t,k⟩
    exact ⟨y::M,x,N,l,rfl,by simp [Skips] at p ⊢; exact ⟨e,p⟩,v⟩

theorem Skips.walk (q : Skips G H a L) (p : Path (rule2 G H) a b) :
    Skips G H b L :=
  fun x m ⟨l,k⟩ => q x m ⟨l,k.trans (symmetric p)⟩

theorem Skips.twin (q : Skips G H a L) : Skips G H (flip a) L := by
  rintro x m ⟨l,k⟩
  have v := dual k
  rw [twice] at v
  exact q x m ⟨!l,v⟩

theorem Skips.sources (q : Skips G H a L) :
    ∀ t b, (t,b) ∈ seeds L → ¬Path (Wave.arc (graph (wire G H))) t (address a) := by
  intro t b m
  obtain ⟨x,k,w⟩ := List.mem_flatMap.mp m
  simp [seed] at w
  rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    exact fun p => q x k ⟨_,connected.mp p⟩

theorem recover (q : Sat G H s) (z : Skips G H a M) (p : Path (rule2 G H) (x,l) a)
    (N : List Nat) : (run G H (M ++ x::N)).get (address a) = some l := by
  cases l
  · have d := Wave.first_source _ _ ( (address (x,true),true) :: seeds N)
      _ _ false z.sources (connected.mpr p)
    simpa [run,seeds,seed] using d
  have e : ¬ Path (rule2 G H) (x,false) a := fun k =>
    q.no_twin (x,false) (k.trans (symmetric p))
  have d := Wave.first_source (graph (wire G H))
    (seeds M ++ [(address (x,false),false)]) (seeds N)
    _ _ true (by
      intro t b m
      rcases List.mem_append.mp m with k|k
      · exact z.sources t b k
      have := congrArg Prod.fst (List.mem_singleton.mp k)
      change t = address (x,false) at this
      rw [this,connected]
      exact e) (connected.mpr p)
  simpa [run,seeds,seed] using d

end Reach.Hub
