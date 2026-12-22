module
public import Reach.Rotation
public import Reach.Subsequence

@[expose] public section

/-! Face words over a multigraph. Labels may repeat on a boundary.
The only arithmetic needed is addition of bits. -/
namespace Reach.Words
open Flux
variable {E V : Type} {L X Y : List E} {W : List (List E)} {s t : Signal E}

def parity : List E → Signal E → Bool
  | [],_ => false
  | e::l,s => s e ^^ parity l s

def flat (W : List (List E)) (s : Signal E) := ∀ w, w ∈ W → parity w s = false

theorem append (a b : List E) (s : Signal E) :
    parity (a++b) s = (parity a s ^^ parity b s) := by
  induction a with
  | nil => simp [parity]
  | cons e l ih => simp only [List.cons_append,parity,ih,Bool.xor_assoc]

theorem linear (l : List E) (s t : Signal E) :
    parity l (plus s t) = (parity l s ^^ parity l t) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [parity,plus,ih,Bool.xor_assoc]
    rw [Bool.xor_left_comm (t e)]

theorem perm (h : X.Perm Y) (s : Signal E) : parity X s = parity Y s := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [parity,parity,ih]
  | swap => simp only [parity]; exact Bool.xor_left_comm _ _ _
  | trans _ _ ih jh => exact ih.trans jh

theorem equal (h : ∀ e, e ∈ L → s e = t e) : parity L s = parity L t := by
  induction L with
  | nil => rfl
  | cons e l ih => rw [parity,parity,h _ (.head _),ih (fun _ m => h _ (.tail _ m))]

theorem empty (l : List E) : parity l zero = false := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [parity,ih,zero]

theorem off (h : ∀ e, e ∈ L → s e = false) : parity L s = false :=
  (equal (t := zero) h).trans (empty L)

theorem joined (h : flat W s) : parity W.flatten s = false := by
  induction W with
  | nil => rfl
  | cons w W ih =>
    rw [List.flatten_cons,append,h _ (.head _),ih (fun _ m => h _ (.tail _ m))]
    rfl

theorem gradient {p : Ends V E} {x y : V} (w : Walk p x y L) (c : Signal V) :
    parity L (delta p c) = (c x ^^ c y) := by
  induction w with
  | nil => simp [parity]
  | step j _ ih => simp [parity,delta_pair j,ih]

theorem common (s : Signal E) (L : List E) :
    parity (L.filter s) s = parity L s := by
  induction L with
  | nil => rfl
  | cons x l ih => cases e : s x <;> simp [parity,e,ih]

theorem even_two (l : List E) (k : parity l s = false) (m : 0 < (l.filter s).length) :
    2 ≤ (l.filter s).length := by
  have t := (common s l).trans k
  cases e : l.filter s with
  | nil => rw [e] at m; contradiction
  | cons a x =>
    cases x with
    | cons => simp
    | nil =>
      have y : a ∈ l.filter s := by simp [e]
      rw [e,parity,(List.mem_filter.mp y).2] at t
      contradiction

theorem filtered (s : Signal E) (W : List (List E)) :
    (W.flatten.filter s).length =
      (W.map (fun w => (w.filter s).length)).sum := by
  induction W with
  | nil => simp
  | cons w W ih => rw [List.flatten_cons,List.filter_append,List.length_append,ih,List.map_cons,List.sum_cons]

theorem mapped {F : Type} {a : List F} {f : F → E} {v : Signal F}
    (h : ∀ x, x ∈ a → s (f x) = v x) : parity (a.map f) s = parity a v := by
  induction a with
  | nil => rfl
  | cons x a ih => rw [List.map_cons,parity,parity,h _ (.head _),ih (fun _ m => h _ (.tail _ m))]

def carried (X : List E) (s : Signal E) := ∀ e, s e = true → e ∈ X
def nontrivial (s : Signal E) := ∃ e, s e = true

variable [DecidableEq E]

theorem basis (h : ∀ e, e ∈ X → parity L (unit e) = false) (k : carried X s) :
    parity L s = false := by
  induction X generalizing s with
  | nil =>
    exact off (fun e _ => by
      have n : ¬s e = true := fun m => List.not_mem_nil (k e m)
      simpa using n)
  | cons e l ih =>
    have sub (x) (m : x ∈ l) := h x (.tail _ m)
    by_cases bit : s e = true
    · have smaller : carried l (plus s (unit e)) := by
        intro x a
        by_cases ne : x = e
        · subst x; simp [plus,unit,bit] at a
        · exact (List.mem_cons.mp (k x (by simpa [plus,unit,ne] using a))).resolve_left ne
      have z := ih sub smaller
      simpa [linear,h e (.head l)] using z
    · exact ih sub (fun x m => (List.mem_cons.mp (k x m)).resolve_left
        (fun eq => bit (eq ▸ m)))

def eliminate (e : E) (w a : List E) :=
  if parity a (unit e) then a++w else a

theorem eliminated {e : E} {a w : List E} (h : parity (eliminate e w a) s = false) :
    parity a (if parity w s then plus s (unit e) else s) = false := by
  cases p : parity a (unit e) <;> cases b : parity w s <;>
    simp [eliminate,p,b,append,linear] at h ⊢ <;> simp [h]

/-- Fewer homogeneous equations than active variables leave a nonzero
vector. The proof uses a pivot and an explicit xor row operation. -/
theorem dependent {X : List E} {W : List (List E)} (nd : X.Nodup) (lt : W.length < X.length) :
    ∃ s, carried X s ∧ nontrivial s ∧ flat W s := by
  cases W with
  | nil =>
    cases X with
    | nil => contradiction
    | cons e l =>
      refine ⟨unit e,?_,⟨e,by simp [unit]⟩,by simp [flat]⟩
      intro a m
      have eq : a = e := by simpa [unit] using m
      exact eq.symm ▸ List.mem_cons_self
  | cons w W =>
    rw [List.length_cons] at lt
    by_cases found : ∃ e, e ∈ X ∧ parity w (unit e) = true
    · obtain ⟨e,m,k⟩ := found
      let residual := W.map (eliminate e w)
      have few : residual.length < (X.erase e).length := by
        rw [List.length_erase_of_mem m,List.length_map]; omega
      obtain ⟨s,sub,⟨a,used⟩,ok⟩ := dependent (nd.erase _) few
      have apart : a ≠ e := fun eq => (List.Nodup.not_mem_erase nd) (eq ▸ sub a used)
      let z := if parity w s then plus s (unit e) else s
      have inc : carried X z := by
        intro f hit
        by_cases eq : f = e
        · exact eq.symm ▸ m
        · have f1 : s f = true := by
            unfold z at hit
            split at hit
            · simpa [plus,unit,eq] using hit
            · exact hit
          exact List.mem_of_mem_erase (sub f f1)
      have live : z a = true := by
        unfold z
        split <;> simp [used,plus,unit,apart]
      refine ⟨z,inc,⟨a,live⟩,?_⟩
      intro v t
      rcases List.mem_cons.mp t with rfl|t
      · unfold z
        cases h : parity v s <;> simp [linear,h,k]
      · exact eliminated (ok _ (List.mem_map.mpr ⟨v,t,rfl⟩))
    · obtain ⟨s,sub,nz,ok⟩ := dependent (W := W) nd (by omega)
      have clean (e) (m : e ∈ X) : parity w (unit e) = false := by
        have n : ¬ parity w (unit e) = true := fun t => found ⟨e,m,t⟩
        simpa using n
      refine ⟨s,sub,nz,?_⟩
      intro a h
      rcases List.mem_cons.mp h with rfl|h
      · exact basis clean sub
      · exact ok _ h

termination_by W.length
decreasing_by all_goals simp_all

end Reach.Words
