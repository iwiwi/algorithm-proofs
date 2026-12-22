module
public import Reach.DepthRun

@[expose] public section

/-! Each newly discovered vertex pays for all its outgoing calls and for its own closing frame. The measure covers every counter increment too. -/
namespace Reach.DF
open Alg Word
variable {I J : Type} {Γ : Env I} {Δ : Env J} {π : J → I}
  {V X Y : Type} {E L R : Wave.Arcs} {c k i j x y z p u v w : Nat}
variable {S T U A D : State} {q : Job} {r : Stack}

def todo (E : Wave.Arcs) (S : State) := (Wave.active E S.1).length
def weight (r : Stack) := r.length + (r.filter Prod.fst).length
def rank (E : Wave.Arcs) (q : Job) := 3*todo E q.1 + weight q.2

theorem save_drop (E : Wave.Arcs) (S : State) (x : Nat) (z : Info) :
    todo E (save S x z) ≤ todo E S := by
  induction E with
  | nil => exact Nat.le_refl _
  | cons a R ih =>
    simp only [todo,Wave.active,save,Tree.save,List.filter_cons,Tree.get_set] at *
    by_cases h : x=a.1
    · simp [h] at *; split <;> simp_all <;> omega
    simp only [ite_eq_right h]
    split <;> simp_all

theorem charge (E : Wave.Arcs) (h : ¬has S x) (p : Nat) :
    todo E (enter S p x) + ((group E).bucket x).length = todo E S := by
  rw [bucket_group,List.length_reverse]
  exact Wave.active_mark E S.1 (x,(p,S.2,S.2)) (Bool.eq_false_iff.mpr h)

theorem batch (L : Wave.Arcs) (r : Stack) :
    weight (L.map request ++ r) = 2*L.length + weight r := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [weight,List.map_cons,List.cons_append,List.length_cons,List.filter_cons,
      show (request a).1 = true from rfl,ite_true] at *
    omega

theorem pay (E : Wave.Arcs) (q : Job) (h : cont q = true) :
    cost (group E) q + rank E (step (group E) q) < rank E q := by
  obtain ⟨S,_|⟨⟨b,p,x,c⟩,r⟩⟩ := q
  · contradiction
  cases b
  · have u : todo E (leave S p x c) ≤ todo E S := save_drop _ _ _ _
    simp [cost,rank,step,weight]; omega
  cases t : (S.1.get x).isSome with
  | true => simp [cost,rank,step,t,weight]; omega
  | false =>
    have u := charge (S:=S) (x:=x) E (Bool.eq_false_iff.mp t) p
    simp only [cost,rank,step,t,Bool.false_eq_true,ite_false,openCall,batch]
    simp [requests,weight,close]; omega

def finish (E : Wave.Arcs) (q : Job) : State :=
  if _h : cont q then finish E (step (group E) q) else q.1
termination_by rank E q
decreasing_by exact Nat.lt_of_le_of_lt (Nat.le_add_left ..) (pay E q _h)

def execute (E : Wave.Arcs) (L : Wave.Arcs) := finish E (empty,L.map request)

theorem finish_empty (E : Wave.Arcs) (S : State) : finish E (S,[]) = S := by
  rw [finish,dite_eq_right (by simp [cont])]

theorem finish_nonempty (E : Wave.Arcs) (S : State) (a : Event) (r : Stack) :
    finish E (S,a::r) = finish E (step (group E) (S,a::r)) := by
  rw [finish,dite_eq_left (by rfl)]

end Reach.DF
