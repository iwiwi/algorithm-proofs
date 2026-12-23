module

public import Diameter.Double

@[expose] public section

namespace Diameter.Climb
open Planar.QCircuit

variable {V D : Type} {A : Layout V D} {t : A.Tree}
  {K : V → Nat} {k b i n h j : Nat} {old xs : List (Link V)}
  {ls : List (Layer V)} {T : Layer V}

def repeatDouble (K : V → Nat) (xs : List (Link V)) : Nat → Layer V → Meter (Layer V)
  | 0, T => ⟨T,1⟩
  | n+1, T => (store K (twice K T) xs).next (repeatDouble K xs n)

def newLayer (K : V → Nat) (n : Nat) (ls : List (Layer V)) (xs : List (Link V)) :=
  (store K (start K ls) xs).next (repeatDouble K xs n)

theorem repeat_spec (keys : Keys K k) (st : Stage K t old xs b i T) (n : Nat) :
    Stage K t old xs (b+n) (i+n) (repeatDouble K xs n T).out := by
  induction n generalizing b i T with
  | zero => exact st
  | succ n ih =>
    have := ih (twice_ok keys st)
    rw [repeatDouble,Meter.next_out,show b+(n+1) = b+1+n by omega,
      show i+(n+1) = i+1+n by omega]
    exact this

theorem insert_layer (keys : Keys K k) (closed : Closed K t old ls b) (now : Actual t xs)
    (cap : ∀ x, t.depth x < 2^n) :
    Closed K t (old++xs) ((newLayer K n ls xs).out::ls) (b+(n+2)) := by
  have next := repeat_spec keys (start_ok keys closed now) n
  rw [Nat.zero_add] at next
  rw [newLayer,Meter.next_out,show b+(n+2) = b+1+n+1 by omega]
  exact next.finish closed (by omega) cap

theorem repeat_cost (keys : Keys K k) (T : Layer V) (xs : List (Link V)) (n : Nat) :
    (repeatDouble K xs n T).work ≤ 1+n*(2+xs.length*(3*k+6)) := by
  induction n generalizing T with
  | zero => simp [repeatDouble]
  | succ n ih =>
    have direct := store_cost (xs:=xs) (f:=twice K T) keys (fun u v _ => twice_cost keys T u v)
    rw [show 2*k+4+k+2 = 3*k+6 by omega] at direct
    have := ih (store K (twice K T) xs).out
    rw [repeatDouble,Meter.next_work,Nat.succ_mul n]
    omega

def perLayer (n k levels : Nat) := 5+2*n+levels*(k+3)+k+5+n*(3*k+6)

theorem new_cost (keys : Keys K k) (ls : List (Layer V)) (xs : List (Link V)) (n : Nat)
    (bound : ls.length ≤ h) :
    (newLayer K n ls xs).work ≤ (xs.length+1)*perLayer n k h := by
  have one := store_cost (xs:=xs) (f:=start K ls) (rate:=h*(k+3)+2) keys (by
    intro u v _
    have := resolve_cost keys ls v
    have := Nat.mul_le_mul_right (k+3) bound
    simp only [start]
    omega)
  have other := repeat_cost keys (store K (start K ls) xs).out xs n
  have distribute : (xs.length+1)*perLayer n k h =
      xs.length*(h*(k+3)+2+k+2)+n*(xs.length*(3*k+6))+
        (xs.length*(6+2*n)+perLayer n k h) := by
    have e : perLayer n k h = (h*(k+3)+2+k+2) + n*(3*k+6) + (6+2*n) := by unfold perLayer; omega
    rw [Nat.succ_mul xs.length,e,Nat.mul_add xs.length _ (6+2*n),
      Nat.mul_add xs.length _ (n*(3*k+6)),Nat.mul_left_comm xs.length n]
    omega
  rw [newLayer,Meter.next_work,distribute]
  rw [Nat.mul_add n] at other
  unfold perLayer
  omega

def query (K : V → Nat) (ls : List (Layer V)) : Polygon.Ancestors V where
  level x := let r := resolve K ls x; ⟨r.out.len,r.work+1⟩
  find x i :=
    let r := resolve K ls x
    if i = r.out.len then ⟨x,r.work+1⟩ else
      (r.out.path.get x (r.out.len-i)).add (r.work+1)

def last (t : A.Tree) (xs : List (Link V)) :=
  ∀ x, x ≠ t.root → Assigned xs x

theorem query_spec (keys : Keys K k) (closed : Closed K t old ls b) (complete : last t old)
    (cap : ∀ x, t.depth x+1 < 2^n) (bound : ls.length ≤ h) :
    Polygon.Indexed t (query K ls) n (3+h*(k+3)+b) := by
  have length (x) : (resolve K ls x).out.len = t.depth x := by
    have goal : (resolve K ls x).out.dest = t.root :=
      Classical.byContradiction (fun ne => closed.stop x (complete _ ne))
    have := (closed.path x).length
    rw [goal,t.zero] at this
    omega
  have := Nat.mul_le_mul_right (k+3) bound
  refine ⟨cap,fun x => ⟨length x,?_⟩,?_⟩
  · have := resolve_cost keys ls x
    simp only [query]
    omega
  intro x i le
  have u := length x
  have := resolve_cost keys ls x
  simp only [query]
  split
  · exact ⟨.self,by simp only; omega,by simp only; omega⟩
  obtain ⟨below,val⟩ := (closed.path x).find x ((resolve K ls x).out.len-i) (by omega) (by omega)
  have := closed.short x
  have := Route.cost x (resolve K ls x).out.path ((resolve K ls x).out.len-i)
  simp only [Meter.add_work,Meter.add_out]
  exact ⟨below,by omega,by omega⟩

end Diameter.Climb
