module
public import Two.Frontier.Tier
public import Two.Frontier.OneErase

@[expose] public section
namespace Two
open Keys Duo Lamp

/-- A purely mathematical certificate used to count strict changes.
No words or precomputed products for the omitted jobs are stored. -/
def Omit (P : Int) (n : Nat) (x y : Duo) :=
  ∃ s t, Valid t ∧ s.Sublist t ∧ t.length-s.length ≤ n ∧
    x = ofJobs P t ∧ y = ofJobs P s

def Thin (P : Int) (H h n : Nat) (x y : Face) :=
  Omit P n x.duo y.duo ∧
  ∃ k, Release P k x.val y.val ∧ k.size ≤ h*amp H 20 1 n

variable {P : Int} {H h n i j : Nat} {x y : Lamp} {l r a c : Face} {s t k q : Keys}

theorem Omit.cat {u v w z : Duo} (hp : 0<P)
    (m : Omit P i u v) (d : Omit P j w z) (e : i+j ≤ n) :
    Omit P n (u.cat w) (v.cat z) := by
  obtain ⟨l,r,b,h,g,rfl,rfl⟩ := m
  obtain ⟨a,c,p,q,f,rfl,rfl⟩ := d
  have t : Valid (c++r) := by
    intro k hk
    exact (List.mem_append.mp hk).elim (p k) (b k)
  have s : (a++l).Sublist (c++r) := q.append h
  refine ⟨a++l,c++r,t,s,?_,(jobs_cat hp t).symm,(jobs_cat hp (by
    intro k hk
    exact t k (s.subset hk))).symm⟩
  simp only [List.length_append]
  omega

theorem Omit.empty (hp : 0<P) (n : Nat) : Omit P n Face.unit.duo Face.unit.duo := by
  have z : Face.unit.duo = ofJobs P [] := by
    change Duo.mk id id = Duo.mk id (capped P [])
    rw [funext (capped_empty hp)]
    rfl
  exact ⟨[],[],by simp [Valid],List.Sublist.refl _,Nat.zero_le _,z,z⟩

namespace Witness

/-- Only the first labels and exceptional high labels of an omission
certificate enter. The other extra labels are taken from a joint bound
at the preceding rank, using its narrow product for an overtaking. -/
theorem combine (hp : 0<P) (u : x.Ok P) (v : y.Ok P)
    (w : Narrow P y.duo y.raw) (m : Omit P n x.duo y.duo)
    (r : Release P k x.raw y.raw) (g : Release P q (x.light P true) (y.light P true))
    (a : Paid P y.duo (y.light P true) s t) :
    ∃ l, Release P l (x.light P true) (y.light P true) ∧
      l.size ≤ k.size + 5*n + 2*s.size + 5 := by
  obtain ⟨a₀,a₁,y₀,z₀,h,b₀,b₁⟩ := m
  obtain ⟨d,e,h₁,_,h₂⟩ := omission hp z₀ y₀
  rw [←b₀,←b₁] at e
  obtain ⟨N,f,m,c,shape⟩ := w
  let z := k.union (x.cut P)
  let b := d.base.union d.endpts
  let y₁ := N.union (transmit P f s)
  let l := (z.union b).union (s.union y₁)
  have gl : l.size ≤ k.size + 5*n + 2*s.size + 5 := by
    have := card_union (z.union b) (s.union y₁)
    have := card_union z b
    have := card_union s y₁
    have := card_union N (transmit P f s)
    have := card_union d.base d.endpts
    have := card_union k (x.cut P)
    have := transmit_size P f s
    have : (x.cut P).size ≤ 1 := pulse_le ..
    unfold l
    dsimp only [z,b,y₁] at *
    omega
  refine ⟨l,⟨g.le,?_⟩,gl⟩
  intro i ne
  have lt := (Int.lt_or_eq_of_le (g.le i)).resolve_right ne
  by_cases eq : x.light P true i = x.mixed P i
  case neg =>
    exact (mem_union ..).mpr (.inl ((mem_union ..).mpr (.inl
      ((mem_union ..).mpr (.inr ((u.uncap hp).moves.whereAt i eq))))))
  have prev : ∀ j, y.duo.f i = j → j < y.light P true i → Supports P l j := by
    rintro _ rfl hi
    exact (mem_union ..).mpr (.inr ((mem_union ..).mpr (.inl (a.low i hi))))
  have low (p : x.light P true i=x.duo.f i) : Supports P l (x.light P true i) := by
    rcases Int.lt_or_eq_of_le (e.lo i) with q|q
    · rw [p]
      exact (mem_union ..).mpr (.inl ((mem_union ..).mpr (.inr
        ((mem_union ..).mpr (.inl (e.shift i q))))))
    exact prev _ (by omega) lt
  have high (p : x.light P true i=x.duo.d i) : Supports P l (x.light P true i) := by
    by_cases z : x.duo.d i=y.duo.f i
    · exact prev _ (by omega) lt
    rcases Int.lt_or_eq_of_le (e.hi i) with q|q
    · rw [p]
      exact (mem_union ..).mpr (.inl ((mem_union ..).mpr (.inr
        ((mem_union ..).mpr (.inr (e.extra i q z))))))
    rw [p,q]
    exact (mem_union ..).mpr (.inr ((mem_union ..).mpr (.inl (a.high i (by omega)))))
  by_cases raw : x.light P true i = x.raw i
  case neg =>
    unfold mixed at eq
    unfold Lamp.q Duo.mode at eq
    split at eq
    · exact high (by omega)
    exact low (by omega)
  rcases Int.lt_or_eq_of_le (r.le i) with e|e
  · rw [raw]
    exact (mem_union ..).mpr (.inl ((mem_union ..).mpr (.inl
      ((mem_union ..).mpr (.inl (r.whereAt _ (Int.ne_of_lt e)))))))
  rcases Int.lt_or_eq_of_le (v.flags.above i) with l₀|l₀
  case inr => exact prev _ (by omega) lt
  have h₃ := (v.uncap hp).moves.le i
  have h₄ : y.q P i ≤ y.duo.d i := (v.jobs.mode_le _).2
  change y.light P true i ≤ y.mixed P i at h₃
  unfold mixed at h₃
  have p : y.raw i < y.duo.d i := by omega
  have w := a.low i (by omega)
  rw [raw,e]
  refine (mem_union ..).mpr (.inr ((mem_union ..).mpr (.inr ?_)))
  rcases shape i l₀ p with j|⟨j,_⟩
  · exact (mem_union ..).mpr (.inl j)
  rw [j]
  exact (mem_union ..).mpr (.inr (trans_hit c w))

end Witness

theorem Thin.merge {x z : Site} (hp : 0<P) (p : Large H) (size : 0<n)
    (_hL : l.Good P) (hA : a.Good P) (hR : r.Good P) (hC : c.Good P)
    (l₀ : Settled P a.duo a.val) (r₀ : Settled P c.duo c.val)
    (u : x.Good P true) (v : z.Good P true) (g : (x.face P true).Peer P (z.face P true))
    (new : Site.Fits P l r x) (old : Site.Fits P a c z)
    (left : Thin P H h i l a) (right : Thin P H h j r c) (w : i+j≤n)
    (labels : (z.face P true).limit P H (h+1) n) (len : h+1 ≤ H) :
    Thin P H (h+1) n (x.face P true) (z.face P true) := by
  obtain ⟨s,t,m,_,r₀'⟩ := labels
  obtain ⟨d,k,b,y⟩ := left
  obtain ⟨e,o,q,y'⟩ := right
  have narrow : Narrow P z.base.duo z.base.raw := by
    rw [old.duo,old.raw]
    exact Settled.cat (u:=a.val) (v:=c.val) hp hA.ok.core hC.ok.core hA.ok.residual
      hC.ok.residual hA.tags.above hC.tags.above l₀ r₀
  have absent : Omit P n x.base.duo z.base.duo := by
    rw [new.duo,old.duo]
    exact d.cat hp e w
  have line : Release P (o.union (transmit P r.val k)) x.base.raw z.base.raw := by
    rw [new.raw,old.raw]
    constructor
    · intro i
      exact Int.le_trans (hR.ok.residual.mono (b.le i)) (q.le _)
    · intro i ne
      apply (mem_union ..).mpr
      by_cases a₀ : l.val i = a.val i
      · change r.val (l.val i) ≠ c.val (a.val i) at ne
        exact .inl (q.whereAt _ (by rwa [←a₀] at ne))
      exact .inr (trans_hit hR.ok.residual (b.whereAt _ a₀))
  obtain ⟨m₁,q₁,f⟩ := Witness.combine hp u.base v.base narrow absent line g.kept (s:=s) (t:=t) m
  have a₁ := amp_dist H h 20 1 w
  have d₁ := amp_hm len 18 0 n
  have b₁ := amp_inc H h 20 1 n
  have := card_union o (transmit P r.val k)
  have := transmit_size P r.val k
  have := p.minAmp 19 1 n
  have := p.raise (show 18 ≤ 19 by decide) (show 1 ≤ 1 by decide) n
  have := p.boost 19 1 n
  simp only [Nat.reduceAdd] at *
  exact ⟨absent,m₁,q₁,by omega⟩

theorem Thin.limit {u : Nat} (p : Large H) (len : h≤H) (x : Thin P H h n l r)
    (a : Inside P l.sent) (b : (Witness.waste P l.val r.val l.sent).size ≤ u)
    (w : u ≤ group H i n) :
    l.sent.size ≤ 2*group H i n := by
  obtain ⟨_,k,v,e⟩ := x
  have := Nat.le_trans e (Nat.le_trans (amp_hm len _ _ _)
    (p.holds i n (i:=21) (by decide) (by decide)))
  have := Witness.count a v.whereAt
  omega

end Two
