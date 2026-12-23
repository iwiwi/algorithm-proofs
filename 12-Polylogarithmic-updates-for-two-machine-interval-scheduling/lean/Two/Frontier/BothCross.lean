module
public import Two.Frontier.Cross

@[expose] public section
namespace Two
open Keys

variable {P x : Int} {a b A B : Int → Int} {s t k l : Keys}

def passing (P : Int) (a A b B : Int → Int) (k l s t : Keys) :=
  ((k.union l).union (transmit P (fun w => b (adj P a w)) k)).union
    (gain P s t (cross P a b) (cross P A B))

theorem Release.fixed_tip (hp : 0 < P) (m : Circle P a) (u : Circle P A)
    (r : Release P k a A) {y : Int} (n : ¬repeats P k (a y)) :
    adj P A (a y) = adj P a (a y) ∧ A (adj P A (a y)) = a y := by
  have h : a (adj P a (a y)) = a y := tip_eq hp m y
  have e : a (adj P a (a y)) = A (adj P a (a y)) :=
    Decidable.byContradiction fun v => n (h ▸ r.whereAt _ v)
  have same : adj P A (a y) = adj P a (a y) := by
    exact Int.le_antisymm ((adj_le hp m ..).mpr (Int.le_trans (r.le _) (adj_at hp u _)))
      ((adj_le hp u ..).mpr (by rw [←e]; exact Int.le_of_eq h))
  exact ⟨same,by rw [same,←e,h]⟩

theorem Release.passing (hp : 0 < P) (ns : Inside P s)
    (m : Circle P a) (u : Circle P A) (n : Circle P b) (v : Circle P B)
    (r : Release P k a A) (p : Release P l b B)
    (covers : ∀ x, B x < A x → repeats P t (B x))
    (h : max (a x) (b x) < A x) :
    repeats P (Two.passing P a A b B k l s t) (max (a x) (b x)) := by
  have changed := r.whereAt x (by omega)
  unfold repeats Two.passing
  rw [mem_union,mem_union,mem_union]
  by_cases ge : b x ≤ a x
  · rw [Int.max_eq_left ge]; exact .inl (.inl (.inl changed))
  have lt : a x < b x := by omega
  rw [Int.max_eq_right (Int.le_of_lt lt)]
  by_cases moved : repeats P l (b x)
  · exact .inl (.inl (.inr moved))
  have fix := p.fixed_tip hp n v moved
  have b' : b x = B x := Decidable.byContradiction (fun e => moved (p.whereAt _ e))
  let y := adj P b (b x)
  have xy : x ≤ y := (adj_le hp n ..).mpr (Int.le_refl _)
  have hit : b y = b x := tip_eq hp n x
  by_cases j : a y ≤ a x
  · have eq := Int.le_antisymm j (m.mono xy)
    have a' : cross P A B (b x) = b x := by
      have h₁ := u.mono xy
      rw [cross,fix.2,fix.1]
      change min (A y) (b x) = b x
      omega
    have yes := trans_hit (cross_circle hp u v)
      (show repeats P t (b x) by rw [b']; exact covers x (by omega))
    rw [a'] at yes
    by_cases z : repeats P (transmit P (cross P a b) s) (b x)
    · rw [transmit_eq ns (cross_circle hp m n)] at z
      obtain ⟨z,_,hz⟩ := z
      left; left; left
      unfold cross at hz
      have q : a (adj P b z) = b x := by
        by_cases d : b (adj P b z) = b x
        · have g : adj P b z ≤ y := (adj_le hp n ..).mpr (Int.le_of_eq d)
          have := m.mono g
          omega
        omega
      rw [←q]
      exact r.pass m u (by omega : a x < a (adj P b z)) (by omega)
    · right; exact (mem_diff ..).mpr ⟨yes,z⟩
  · have q : adj P a (a x) ≤ y :=
      Int.le_of_not_gt fun t => j ((adj_le hp m ..).mp (Int.le_of_lt t))
    have j' := n.mono ((adj_le hp m x (a x)).mpr (Int.le_refl _))
    have j'' := n.mono q
    have val : b (adj P a (a x)) = b x := by omega
    have e := trans_hit ((m.adjoint hp).cat n) changed
    rw [val] at e
    exact .inl (.inr e)

def passSet (P : Int) (a A b B : Int → Int) (k l s t u v : Keys) :=
  (passing P a A b B k l s t).union (passing P b B a A l k u v)

theorem Release.max {r z : Keys} (hp : 0 < P) (ns : Inside P s) (nr : Inside P r)
    (m : Circle P a) (u : Circle P A) (n : Circle P b) (v : Circle P B)
    (i : Release P k a A) (j : Release P l b B)
    (lo : ∀ x, B x < A x → repeats P t (B x))
    (hi : ∀ x, A x < B x → repeats P z (A x)) :
    Release P (passSet P a A b B k l s t r z) (fun x => max (a x) (b x))
      (fun x => max (A x) (B x)) := by
  constructor
  · intro x; have := i.le x; have := j.le x; omega
  intro x e
  dsimp only at e ⊢
  have := i.le x; have := j.le x
  apply (mem_union ..).mpr
  rcases Int.le_total (A x) (B x) with c|c
  · right; rw [Int.max_comm]; exact j.passing hp nr n v m u i hi (by omega)
  · exact .inl (i.passing hp ns m u n v j lo (by omega))

end Two
