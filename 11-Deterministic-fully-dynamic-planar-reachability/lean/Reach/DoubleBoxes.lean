module
public import Reach.IntervalCost
public import Reach.ConcreteRows

@[expose] public section

/-! Constructing both signed copies, including their index keys, and sweeping the doubled graph. -/
namespace Reach.Sweeps
open Alg Contours Signs Gap Same Prune Publish Brush
variable {n i j k p x y z a b d : Nat} {A B : Wave.Arcs} {H : Rel Nat}
  {pos : Nat → Nat} {l : List Arc} {v w : List Nat} {c : Frame Nat} {T : PredV Nat}
  {E : Net Nat} {s t : Sheet Nat} {u : Bool}
open Word
variable {I J K : Type} {Γ : Env I} {Δ : Env J} {Ω : Env K} {π : J → I} {ρ : K → J}
  {l : I → List Arc} {v w : I → List Nat} {A B : I → Wave.Arcs}
  {p x y z a b n m : I → Nat} {Q : I → Tree Nat} {D : I → PairTable}
  {s t : I → Option Nat} {u : I → Bool}
variable {pos : I → Nat → Nat} {F G : I → Column}
  {d e : I → Hit} {r q : I → Option Hit} {o : I → Choice}

variable {e : I → Arc} {w : I → Bool}

theorem xor_fast (p : Quick Γ u) (q : Quick Γ w) :
    Quick Γ (fun i => u i ^^ w i) :=
  (p.ifTrue q.neg q).congr (by intro i; cases u i <;> cases w i <;> rfl)

theorem bit_value (p : Quick Γ u) : Quick Γ (fun i => (u i).toNat) :=
  p.eq (by intro i; cases u i <;> rfl)

theorem fast_key (a : Quick Γ x) (p : Quick Γ u) :
    Quick Γ (fun i => Code.key (x i,u i)) :=
  ((constant _ 2).mul a).add (bit_value p)

theorem fast_copy (a : Quick Γ e) (b : Bool) :
    Quick Γ (fun i => Code.copy (e i) b) :=
  (fast_key a.first (flag _ b)).pair
    ((fast_key a.second.first (xor_fast (flag _ b) a.second.second)).pair (flag _ false))

theorem make_double (a : Quick Γ l) :
    Makes Γ (fun i => Code.doubled (l i)) (fun i => (l i).length) := by
  have d := a.concatMap (op:=fun _ e => [Code.copy e false, Code.copy e true])
    (w:=fun _ _ => 2)
    (fun _ _ _ _ _ x => ((fast_copy x false).cons ((fast_copy x true).cons (empty _))).cost _)
    (fun _ _ _ => Nat.le_refl _)
  exact d.slow (((tinyConst Γ 3).multiplied _).weaken (by
    intro i; rw [tally_const,Nat.mul_comm]; exact Nat.le_refl _))

theorem make_keyList (h : Access Γ pos) (g : Quick Γ n) (b : Bool) :
    Makes Γ (fun i => Code.keyList (pos i) (n i) b) n := by
  apply g.range.join
  intro J Δ π u t
  exact (t.map (m:=fun j i => (i,Code.key (pos (π j) i,b))) (fun _ _ _ q _ x =>
    x.pair (fast_key (h _ _ _ (u.compose q) x) (flag _ b)))).relax (by intro i; simp)

def rawBox (l : List Arc) (pos : Nat → Nat) (n : Nat) (b : Bool) :=
  both (Code.doubled l) (Code.keyList pos n b) n

def boxData (l pos n) := (rawBox l pos n false,rawBox l pos n true)

theorem make_rawBox (q : Quick Γ l) (h : Access Γ pos) (g : Quick Γ n) (b : Bool) :
    Makes Γ (fun i => rawBox (l i) (pos i) (n i) b) (fun i => (l i).length + n i) := by
  let work i := (l i).length + n i
  apply (((make_double q).relax (b:=work) (fun _ => Nat.le_add_right ..)).pair
    ((make_keyList h g b).relax (b:=work) (fun _ => Nat.le_add_left ..))).join
  intro J Δ π p t
  exact (make_both t.first t.second (p.get g)).slow
    (((tinyConst Δ 2).multiplied _).weaken (by
      intro i; rw [Code.double_size,Code.keyList,List.length_map,List.length_range]
      unfold work; omega))

theorem make_boxes (q : Quick Γ l) (h : Access Γ pos) (g : Quick Γ n) :
    Makes Γ (fun i => boxData (l i) (pos i) (n i)) (fun i => (l i).length + n i) :=
  (make_rawBox q h g false).pair (make_rawBox q h g true)

theorem fast_boxes (q : Quick Γ (fun i => boxData (l i) (pos i) (n i)))
    (g : Quick Γ n) (a : Quick Γ x) (b : Bool) :
    Quick Γ (fun i => Code.boxes (l i) (pos i) (n i) (x i) b) := by
  have z := fast_key a (flag _ false)
  have k (b) (d : Quick Γ (fun i => rawBox (l i) (pos i) (n i) b)) :=
    fast_range (l:=fun i => Code.doubled (l i)) (A:=fun i => Code.keyList (pos i) (n i) b)
      d (fun _ => Code.key_order ..) g z
  cases b
  · exact k false q.first
  exact k true q.second

end Reach.Sweeps
