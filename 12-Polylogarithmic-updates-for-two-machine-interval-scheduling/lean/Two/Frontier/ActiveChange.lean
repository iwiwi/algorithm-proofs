module
public import Two.Frontier.Switch

@[expose] public section
namespace Two
open Keys
namespace Duo

variable {P : Int} {a A : Duo} {l : Book} {s t : Keys}

def Book.rise (l : Book) (P : Int) (a A : Duo) (s t : Keys) :=
  (((l.moving P a).union (transmit P (fun y => A.f (adj P a.f y)) l.base)).union (t.diff s)).union
    (transmit P A.f (gain P s t (adj P a.f) (adj P A.f)))

theorem Covers.rise (hp : 0 < P) (q : Covers P a A l) (m : a.Ok P) (u : A.Ok P)
    (n : Inside P s) (inc : ∀ x ∈ s, x ∈ t)
    (mid : ∀ x, Supports P l.mid x → Supports P t x) :
    Release P (l.rise P a A s t) (mode P a s) (mode P A t) := by
  have c := q.higher u (s:=s) (fun _ => inc _) mid
  refine ⟨c,?_⟩
  intro x e
  have h := c x
  simp only [repeats,Book.rise,Book.moving,Book.all,mem_union]
  rcases q.release m u x (by omega : mode P a s x < mode P A t x) with k|k|k|⟨k,g,b⟩
  · exact .inl (.inl (.inl (.inl (.inl (.inl k)))))
  · exact .inl (.inl (.inl (.inl (.inr k))))
  · exact .inl (.inr k)
  rw [g]
  let z := adj P A.f (A.f x)
  have he : A.f z = A.f x := tip_eq hp u.base _
  have out (y : Int) (val : a.f y = A.f x) :
      repeats P (transmit P (nextOut P a.f) l.base) (A.f x) := by
    have w := q.adjacent hp m k (by have := (m.mode_le (s:=s) x).2; omega) val
    rw [w.1]; exact trans_hit (next_circle hp m) w.2
  by_cases j : repeats P (transmit P (adj P a.f) s) z
  case neg =>
    have step := trans_hit u.base (s:=gain P s t (adj P a.f) (adj P A.f))
      ((mem_diff ..).mpr ⟨trans_hit (u.base.adjoint hp) b,j⟩)
    change repeats P _ (A.f z) at step
    rw [he] at step
    exact .inr step
  rw [transmit_eq n (m.base.adjoint hp)] at j
  obtain ⟨w,_,ew⟩ := j
  have v₁ := q.lo z
  rcases Int.lt_or_eq_of_le v₁ with a'|a'
  · have step := q.shift z a'
    have t' := trans_hit ((m.base.adjoint hp).cat u.base) step
    have r := adj_fixed hp m.base w
    rw [ew] at r
    rw [r,he] at t'
    exact .inl (.inl (.inr t'))
  exact .inl (.inl (.inl (.inr (out _ (a'.trans he)))))

end Duo
end Two
