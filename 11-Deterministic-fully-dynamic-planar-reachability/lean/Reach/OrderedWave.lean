module
public import Reach.RoundCost

@[expose] public section

/-! The charged word-RAM search agrees with the specification of the earlier interval extraction, including repeated priorities and unreachable nodes. -/
namespace Reach.Sweeps
open Alg Contours Signs Gap Same Prune Publish Brush
variable {n i j k p x y z a b d : Nat} {A B : Wave.Arcs} {H : Rel Nat}
  {pos : Nat → Nat} {l : List Arc} {v w : List Nat} {c : Frame Nat} {T : PredV Nat}
  {E : Net Nat} {s t : Sheet Nat} {u : Bool}

def invert (A : Wave.Arcs) := A.map Prod.swap
def paint (G A : Wave.Arcs) := Wave.search G (invert A)

theorem first_row (A : Wave.Arcs) (G : Wave.Arcs) (x : Nat)
    (h : ∃ i, leads (Wave.arc G) A i x) :
    ∃ l r k v, A = l++(k,v)::r ∧ (∀ a ∈ l, ¬Path (Wave.arc G) a.2 x) ∧
      Path (Wave.arc G) v x := by
  induction A with
  | nil => simp [leads] at h
  | cons a L ih =>
    by_cases d : Path (Wave.arc G) a.2 x
    · exact ⟨[],L,a.1,a.2,rfl,by simp,d⟩
    obtain ⟨i,v,m,w⟩ := h
    have hit : (i,v) ∈ L := (List.mem_cons.mp m).resolve_left fun e =>
      d ((congrArg Prod.snd e : v=a.2) ▸ w)
    obtain ⟨l,r,k,v,rfl,g,b⟩ := ih ⟨i,v,hit,w⟩
    exact ⟨a::l,r,k,v,rfl,fun z m => (List.mem_cons.mp m).elim
      (fun e => e.symm ▸ d) (g z),b⟩

theorem paint_first (G : Wave.Arcs) (h : ordered A) :
    First (Wave.arc G) A (paint G A).get := by
  constructor
  · intro x i q
    obtain ⟨v,e,p⟩ := Wave.search_sound q
    obtain ⟨⟨a,b⟩,m,r⟩ := List.mem_map.mp e
    change (b,a)=(v,i) at r
    cases r; exact ⟨_,m,p⟩
  intro x i q
  obtain ⟨l,r,k,v,rfl,d,w⟩ := first_row A G x ⟨i,q⟩
  obtain ⟨a,m,g⟩ := q
  have b : k ≤ i := by
    rcases List.mem_append.mp m with m|m
    · exact (d _ m g).elim
    rcases List.mem_cons.mp m with m|m
    · exact Nat.le_of_eq (congrArg Prod.fst m.symm)
    exact (List.pairwise_cons.mp (List.pairwise_append.mp h).2.1).1 _ m
  refine ⟨k,b,?_⟩
  rw [paint,invert,List.map_append,List.map_cons]
  apply Wave.first_source G _ _ v x k _ w
  intro y j e p
  obtain ⟨z,m,h⟩ := List.mem_map.mp e
  exact d _ m (by rw [show z.2=y from congrArg Prod.fst h]; exact p)

theorem same_first {f g : Nat → Option Nat} (q : First H A f) (t : First H A g) : f = g := by
  funext x
  cases e : f x with
  | none =>
    cases h : g x with
    | none => rfl
    | some i => exact e.symm.trans (q.exact.mpr (t.exact.mp h))
  | some i => exact (t.exact.mpr (q.exact.mp e)).symm

end Reach.Sweeps
