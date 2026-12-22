module
public import Reach.Unroll

@[expose] public section

/-! All unbranched boundary cycles lift separately. The lifted edge
potential can be made independent of the sheet by one vertex switch. -/
namespace Reach.Words
open Flux Signs
variable {V E : Type} {p : Ends V E} {L : List E} {s : Signal E}
    {W : List (List E)} {u v : List (Sheet E)} {A : List (List (Sheet E))}

def paired (A : List (List (Sheet E))) := A.flatMap (fun e => [e,other e])
def looped (p : Ends V E) (W : List (List E)) :=
  ∀ w, w ∈ W → ∃ x, Walk p x x w

theorem pairs_twice (A : List (List (Sheet E))) :
    (paired A).flatten.Perm (two (A.map forget).flatten) := by
  induction A with
  | nil => simp [paired,two]
  | cons w A ih =>
    rw [show paired (w::A) = w :: other w :: paired A from rfl,
      List.flatten_cons,List.flatten_cons,← List.append_assoc,
      List.map_cons,List.flatten_cons,show two (forget w ++ (A.map forget).flatten) =
         two (forget w) ++ two (A.map forget).flatten from List.flatMap_append]
    exact (together w).append ih

theorem pairs_exist (q : looped p W) (f : flat W s) :
    ∃ A, A.map forget = W ∧ looped (lift p s) (paired A) := by
  induction W with
  | nil => exact ⟨[],rfl,by simp [looped,paired]⟩
  | cons w W ih =>
    obtain ⟨A,eq,k⟩ := ih (fun v m => q _ (.tail _ m)) (fun v m => f _ (.tail _ m))
    obtain ⟨x,h⟩ := q w (.head _)
    obtain ⟨u,t,g⟩ := step_lift h s false
    rw [f _ (.head _),Bool.xor_false] at g
    refine ⟨u::A,by rw [List.map_cons,t,eq],?_⟩
    intro z m
    change z ∈ u :: other u :: paired A at m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,g⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,reflect g⟩
    · exact k z m

theorem original {z : List (Sheet E)} (m : z ∈ A) : z ∈ paired A ∧ other z ∈ paired A :=
  ⟨List.mem_flatMap.mpr ⟨z,m,List.mem_cons_self⟩,
    List.mem_flatMap.mpr ⟨z,m,List.mem_cons_of_mem _ List.mem_cons_self⟩⟩

theorem down {t : Signal (Sheet E)} (h : flat (paired A) t) :
    flat (A.map forget) (trace t) := by
  intro w m
  obtain ⟨v,k,rfl⟩ := List.mem_map.mp m
  obtain ⟨a,b⟩ := original k
  rw [trace_word,h _ a,h _ b]
  rfl

theorem pull {t : Signal E} (h : flat (paired A) (same t)) :
    flat (A.map forget) t := by
  intro w m
  obtain ⟨v,k,rfl⟩ := List.mem_map.mp m
  rw [← base_word]
  exact h _ (original k).1

theorem flat_switch {G : Ends V E} {s : Signal E} (cover : looped G W)
    (h : flat W s) (c : Signal V) : flat W (plus s (delta G c)) := by
  intro w m
  obtain ⟨_,q⟩ := cover _ m
  rw [linear,h _ m,gradient q,Bool.xor_self]
  rfl

theorem flat_local {s t : Signal E} (dom : W.flatten.Perm (L++L))
    (h : flat W s) (ok : ∀ e, e ∈ L → s e = t e) : flat W t := by
  intro w m
  have eq (e) (r : e ∈ w) : s e = t e := by
    have k : e ∈ W.flatten := List.mem_flatten.mpr ⟨w,m,r⟩
    exact ok e ((List.mem_append.mp (dom.mem_iff.mp k)).elim id id)
  rw [← equal eq]
  exact h _ m

def oneSheet (c : Signal V) : Signal (Sheet V) := fun x => x.2 && c x.1

theorem half_gradient (p : Ends V E) (s : Signal E) (c : Signal V) :
    trace (delta (lift p s) (oneSheet c)) = delta p c := by
  funext e
  simp only [trace,delta,lift,oneSheet]
  cases s e <;> simp [Bool.xor_comm]

theorem unmix {t : Signal (Sheet E)} (c : Signal V)
    (h : ∀ e, e ∈ L → trace t e = delta p c e) (s : Signal E) :
    ∃ r, ∀ k, k ∈ two L →
      plus t (delta (lift p s) (oneSheet c)) k = same r k := by
  let z := plus t (delta (lift p s) (oneSheet c))
  refine ⟨fun e => z (e,false),?_⟩
  rintro ⟨e,_|_⟩ m
  · rfl
  · have eq : trace z e = false := by
      have lin : trace z e =
          (trace t e ^^ trace (delta (lift p s) (oneSheet c)) e) := by
        simp only [trace,z,plus,Bool.xor_assoc]
        rw [Bool.xor_left_comm (delta _ _ (e,false))]
      rw [lin,half_gradient,h _ (doubled.mp m),Bool.xor_self]
    change z (e,true) = z (e,false)
    exact (show z (e,false) = z (e,true) by simpa [trace] using eq).symm

theorem remix {t : Signal (Sheet E)} {r : Signal E} {c b : Signal (Sheet V)}
    (s : Signal E)
    (eq : ∀ k, k ∈ two L → plus t (delta (lift p s) c) k = same r k)
    (done : ∀ k, k ∈ two L → same r k = delta (lift p s) b k) :
    ∃ a, ∀ k, k ∈ two L → t k = delta (lift p s) a k := by
  refine ⟨plus b c,?_⟩
  intro k m
  rw [delta_plus,plus,← done k m,← eq k m]
  simp [plus]

end Reach.Words
