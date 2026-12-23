module

public import Diameter.Scatter

@[expose] public section

/-!
# Depth first forests with a time bound

A discovery pays once for the entire outgoing list. Both passes use
the same routine. The result lists vertices in reverse finishing order.
-/

namespace Diameter.Strong

open Planar.QCircuit Planar.Credit

abbrev Marks := Trie (Option Nat)

variable {V : Type} {n k : Nat} {I : Index V n} {a : V → List V}
  {s t u : Marks} {xs ys zs : List V} {x y : V} {j : Nat}

def color (I : Index V n) (s : Marks) (x : V) := (s.key (I.key x).val).out

def put (I : Index V n) (s : Marks) (x : V) (j : Nat) :=
  (s.put (I.key x).val (some j)).out

theorem self (I : Index V n) (s : Marks) (x : V) (j : Nat) :
    color I (put I s x j) x = some j := by simp [color,put]

theorem different (h : y ≠ x) : color I (put I s x j) y = color I s y :=
  Trie.other _ _ (fun q => h (I.inj (Fin.ext q)))

def forest (I : Index V n) (a : V → List V) (j : Nat) :
    Nat → List V → Marks → Meter (Marks × List V)
  | 0, _, s => ⟨(s,[]),1⟩
  | f+1, xs, s =>
    match xs with
    | [] => ⟨(s,[]),1⟩
    | x::ys =>
      let v := s.key (I.key x).val
      if v.out.isSome then (forest I a j f ys s).add (v.work+3)
      else
        let b := s.put (I.key x).val (some j)
        let d := forest I a j f (a x) b.out
        let e := forest I a j f ys d.out.1
        ⟨(e.out.1,e.out.2 ++ x::d.out.2),v.work+b.work+d.work+e.work+8⟩

inductive Trace (I : Index V n) (a : V → List V) (j : Nat) :
    Marks → List V → Marks → List V → Prop
  | nil {s : Marks} : Trace I a j s [] s []
  | skip {s t : Marks} {x : V} {xs ys : List V} : color I s x ≠ none → Trace I a j s xs t ys → Trace I a j s (x::xs) t ys
  | start {s t u : Marks} {x : V} {xs ys zs : List V} : color I s x = none → Trace I a j (put I s x j) (a x) t ys →
      Trace I a j t xs u zs → Trace I a j s (x::xs) u (zs ++ x::ys)

noncomputable def remaining (I : Index V n) (a : V → List V) (s : Marks) :=
  I.mass (fun v => (a v).length+1) (fun v => color I s v = none)

theorem remaining_put (h : color I s x = none) :
    remaining I a (put I s x j) + ((a x).length+1) = remaining I a s := by
  generalize hw : (fun v => (a v).length+1) = w at *
  have m : (a x).length+1 = w x := congrFun hw x
  unfold remaining
  rw [hw,m,←I.one w x]
  unfold Index.mass
  rw [←total_add]
  apply total_congr
  intro y _
  by_cases e : y = x
  · subst y; simp [self,h]
  simp [different e,e]

def unitFee (k : Nat) := 2*k+12

theorem forest_spec (cap : n ≤ 2^k) (j : Nat) {f : Nat}
    (s : Marks) (xs : List V) (h : xs.length + remaining I a s < f) :
    let r := forest I a j f xs s
    Trace I a j s xs r.out.1 r.out.2 ∧
    remaining I a r.out.1 ≤ remaining I a s ∧
    r.work + unitFee k * remaining I a r.out.1 ≤
      1 + unitFee k * (xs.length + remaining I a s) := by
  induction f generalizing s xs with
  | zero => omega
  | succ f ih =>
    cases xs with
    | nil =>
      simp only [forest,List.length_nil,Nat.zero_add]
      exact ⟨.nil,Nat.le_refl _,Nat.le_refl _⟩
    | cons x xs =>
      rw [List.length_cons] at h
      have lt := Nat.lt_of_lt_of_le (I.key x).isLt cap
      have read := s.key_cost lt
      rw [forest]
      dsimp only
      split
      · rename_i p
        have c : color I s x ≠ none := Option.isSome_iff_ne_none.mp p
        obtain ⟨ok,r,w⟩ := ih s xs (by omega)
        refine ⟨.skip c ok,r,?_⟩
        dsimp only [Meter.add_work,Meter.add_out]
        rw [List.length_cons,Nat.mul_add,Nat.mul_succ]
        rw [Nat.mul_add] at w
        unfold unitFee at *
        omega
      rename_i p
      have c : color I s x = none := by simpa [color] using p
      have drop := remaining_put (a:=a) (j:=j) c
      have write := s.put_cost (some j) lt
      let d := forest I a j f (a x) (put I s x j)
      obtain ⟨ok,r,w⟩ := ih (put I s x j) (a x) (by omega)
      obtain ⟨ok',r',w'⟩ := ih d.out.1 xs (by unfold d; omega)
      refine ⟨.start c ok ok',Nat.le_trans r' (Nat.le_trans r (by omega)),?_⟩
      dsimp only
      rw [List.length_cons,Nat.mul_add,Nat.mul_succ,←drop,Nat.mul_add _ (remaining ..),
        Nat.mul_succ]
      rw [Nat.mul_add] at w w'
      unfold d at w'
      unfold put at w w' ⊢
      unfold unitFee at *
      omega

end Diameter.Strong
