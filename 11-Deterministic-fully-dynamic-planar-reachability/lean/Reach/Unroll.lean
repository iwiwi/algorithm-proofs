module
public import Reach.Surface

@[expose] public section

/-! Lifting along an unoriented edge with a Boolean voltage. The index
of a lifted label is always measured at the first endpoint. -/
namespace Reach.Words
open Flux Signs
variable {V E A B : Type} {p : Ends V E} {L R : List E} {s : Signal E}
    {a b c : V} {w : List (Sheet E)}

def lift (p : Ends V E) (s : Signal E) : Ends (Sheet V) (Sheet E) :=
  fun k => (((p k.1).1,k.2),((p k.1).2,k.2 ^^ s k.1))

def two (L : List E) : List (Sheet E) := L.flatMap (fun e => [(e,false),(e,true)])

def other (u : List (Sheet E)) : List (Sheet E) := u.map flip
def forget (u : List (Sheet E)) : List E := u.map Prod.fst

theorem doubled {e : E} {i : Bool} : (e,i) ∈ two L ↔ e ∈ L := by
  cases i <;> simp [two]

theorem unique (nd : L.Nodup) : (two L).Nodup := by
  induction L with
  | nil => simp [two]
  | cons e l ih =>
    obtain ⟨h,k⟩ := List.nodup_cons.mp nd
    change ((e,false)::(e,true)::two l).Nodup
    simp [doubled,ih k,h]

theorem together (w : List (Sheet E)) :
    (w++other w).Perm (two (forget w)) := by
  induction w with
  | nil => simp [other,two,forget]
  | cons a w ih =>
    have pair : [a,flip a].Perm [(a.1,false),(a.1,true)] := by
      rcases a with ⟨x,_|_⟩
      · exact List.Perm.refl _
      · exact List.Perm.swap _ _ _
    exact (interleave [a] w [flip a] (other w)).trans (pair.append ih)

theorem compose (x : Walk p a b L) (y : Walk p b c R) : Walk p a c (L++R) := by
  induction x with
  | nil => exact y
  | step j _ ih => exact .step j (ih y)

theorem convert (q : Ends A B) (f : V → A) (g : E → B)
    (h : ∀ e x y, joins p e x y → joins q (g e) (f x) (f y))
    (w : Walk p a b L) : Walk q (f a) (f b) (L.map g) := by
  induction w with
  | nil => exact .nil _
  | step j _ ih => exact .step (h _ _ _ j) ih

theorem reflect_join (p : Ends V E) (s : Signal E)
    {k : Sheet E} {x y : Sheet V} (j : joins (lift p s) k x y) :
    joins (lift p s) (flip k) (flip x) (flip y) := by
  have eq : lift p s (flip k) = (flip (lift p s k).1,flip (lift p s k).2) := by
    simp [lift,Signs.flip]
  rcases j with j|j <;> simp [joins,eq,j]

theorem reflect {x y : Sheet V} (r : Walk (lift p s) x y w) :
    Walk (lift p s) (flip x) (flip y) (other w) :=
  convert _ flip flip (fun _ _ _ => reflect_join p s) r

theorem lift_edge {e : E} (j : joins p e a b) (s : Signal E) (i : Bool) :
    ∃ t, joins (lift p s) (e,t) (a,i) (b,i ^^ s e) := by
  rcases j with x|x
  · exact ⟨i,.inl (by simp [lift,x])⟩
  · exact ⟨i ^^ s e,.inr (by simp [lift,x])⟩

theorem step_lift (r : Walk p a b L) (s : Signal E) (i : Bool) :
    ∃ u, forget u = L ∧ Walk (lift p s) (a,i) (b,i ^^ parity L s) u := by
  induction r generalizing i with
  | nil => exact ⟨[],rfl,by simp [parity]; exact .nil _⟩
  | @step a b c e l j _ ih =>
    obtain ⟨t,k⟩ := lift_edge j s i
    obtain ⟨u,rfl,h⟩ := ih (i ^^ s e)
    refine ⟨(e,t)::u,rfl,?_⟩
    rw [parity,← Bool.xor_assoc]
    exact .step k h

theorem lift_graph {G : Net V} (h : Respects G L p s) : InGraph G (lift p s) (two L) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ arc
  obtain ⟨e,m,z,h⟩ := h _ _ arc
  obtain ⟨t,k⟩ := lift_edge z s i
  have eq : (i ^^ s e) = j := by
    change (i ^^ j) = s e at h
    rw [← h]; simp
  rw [eq] at k
  exact ⟨_,doubled.mpr m,k⟩

def trace (t : Signal (Sheet E)) : Signal E :=
  fun e => t (e,false) ^^ t (e,true)

def same (f : Signal E) : Signal (Sheet E) := fun k => f k.1

theorem trace_word (w : List (Sheet E)) (t : Signal (Sheet E)) :
    parity (forget w) (trace t) = (parity w t ^^ parity (other w) t) := by
  rw [← append,perm (together w)]
  generalize forget w = l
  induction l with
  | nil => rfl
  | cons e l ih =>
    change (trace t e ^^ parity l (trace t)) =
      (t (e,false) ^^ (t (e,true) ^^ parity (two l) t))
    rw [ih,← Bool.xor_assoc]; rfl

theorem base_word (w : List (Sheet E)) (s : Signal E) :
    parity w (same s) = parity (forget w) s :=
  (mapped (s := s) (a := w) (f := Prod.fst) (fun _ _ => rfl)).symm

theorem forget_other (w : List (Sheet E)) : forget (other w) = forget w := by
  simp only [forget,other,List.map_map]
  rfl

end Reach.Words
