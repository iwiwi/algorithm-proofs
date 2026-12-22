module
public import Planar.SPinned

@[expose] public section

namespace Planar.SCPU.Replant
open QMinimum QMinimum.Tree
variable {m a b n i h : Nat} {d e : Score} {p q : Nat → Bool}

theorem present (w : (plant d m p h a b).rows i) : a ≤ i ∧ i < b ∧ p i = true := by
  induction h generalizing a b with
  | zero =>
    rw [plant] at w;split at w
    · unfold flag at w;split at w
      · change i = a at w;subst i;exact ⟨Nat.le_refl _,by assumption,by assumption⟩
      exact False.elim w
    exact False.elim w
  | succ h ih =>
    rw [plant] at w;split at w
    · rw [combine,rows,union] at w
      rcases w with l|r
      · obtain ⟨u,v,w⟩ := ih l;exact ⟨u,by omega,w⟩
      · obtain ⟨u,v,w⟩ := ih r;exact ⟨by omega,v,w⟩
    · split at w
      · unfold flag at w;split at w
        · change i = a at w;subst i;exact ⟨Nat.le_refl _,by assumption,by assumption⟩
        exact False.elim w
      exact False.elim w

theorem same_fees (h : Nat) (m : Nat)
    (c : ∀ j, a ≤ j → j < b → p j = true → ∀ k, d j k = e j k) :
    plant d m p h a b = plant e m p h a b := by
  induction h generalizing a b with
  | zero => rfl
  | succ h ih =>
    rw [plant,plant]
    split
    · have l := ih (a:=a) (b:=(a+b)/2) (fun j u v => c j u (by omega))
      have r := ih (a:=(a+b)/2) (b:=b) (fun j u v => c j (by omega) v)
      rw [←l,←r]
      unfold combine
      have w : test d (plant d m p h a ((a+b)/2)) (plant d m p h ((a+b)/2) b) =
          test e (plant d m p h a ((a+b)/2)) (plant d m p h ((a+b)/2) b) := by
        funext k
        unfold test
        cases x : (plant d m p h a ((a+b)/2)).pick k with
        | none => rfl
        | some i =>
          cases y : (plant d m p h ((a+b)/2) b).pick k with
          | none => rfl
          | some j =>
            have u := present (Cache.picked_live x)
            have v := present (Cache.picked_live y)
            rw [leftWins,leftWins,c i u.1 (by omega) u.2.2,c j (by omega) v.2.1 v.2.2]
      rw [w]
    · rfl

theorem same_flags (d : Score) (h m : Nat) (eq : ∀ j, a ≤ j → j < b → p j = q j) :
    plant d m p h a b = plant d m q h a b := by
  induction h generalizing a b with
  | zero =>
    rw [plant,plant];split
    · rw [eq a (Nat.le_refl _) (by assumption)]
    · rfl
  | succ h ih =>
    rw [plant,plant];split
    · rw [ih (a:=a) (b:=(a+b)/2) (fun j u _ => eq j u (by omega)),
        ih (a:=(a+b)/2) (b:=b) (fun j _ v => eq j (by omega) v)]
    · split
      · rw [eq a (Nat.le_refl _) (by assumption)]
      · rfl

theorem single (d : Score) (m : Nat) (u : a ≤ i) (v : i < b) (r : b-a ≤ 2^h)
    (eq : ∀ j, a ≤ j → j < b → j ≠ i → p j = q j) :
    change d m i (q i) h a b (plant d m p h a b) = plant d m q h a b := by
  induction h generalizing a b with
  | zero =>
    rw [Nat.pow_zero] at r
    have z : i = a := by omega
    subst i;rw [change,plant,ite_eq_left v]
  | succ h ih =>
    rw [Nat.pow_succ] at r
    rw [change,plant,plant]
    split
    · dsimp only [combine,left,right]
      split
      · have t := ih (a:=a) (b:=(a+b)/2) u (by omega) (by omega) (fun j l _ => eq j l (by omega))
        rw [t,same_flags (a:=(a+b)/2) (b:=b) (p:=p) (q:=q) d h m
          (fun j _ k => eq j (by omega) k (by omega))]
      · have t := ih (a:=(a+b)/2) (b:=b) (by omega) v (by omega) (fun j _ k => eq j (by omega) k)
        rw [t,same_flags (a:=a) (b:=(a+b)/2) (p:=p) (q:=q) d h m
          (fun j l _ => eq j l (by omega) (by omega))]
    · have z : i = a := by omega
      subst i;rw [ite_eq_left v]

end Planar.SCPU.Replant
