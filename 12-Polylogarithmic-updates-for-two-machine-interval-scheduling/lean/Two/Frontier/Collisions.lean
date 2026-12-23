module
public import Two.Frontier.FrontCredit

@[expose] public section
namespace Two.Duo
open Keys

variable {P z : Int} {l r v : Keys} {c : Int → Int}

theorem card_remainder (u : ∀ z ∈ r, z ∈ l) : (l.diff r).size+r.size=l.size := by
  have h := card_split l r
  have w : r.diff l = empty := by ext; simp; exact u _
  rw [w,show empty.size=0 from rfl,Nat.add_zero] at h
  exact h

theorem card_union_sub (l r : Keys) : (l.union r).size ≤ l.size+(r.diff l).size := by
  have j : l.union r = l.union (r.diff l) := by ext; simp; grind
  calc
    _ = (l.union (r.diff l)).size := congrArg size j
    _ ≤ _ := card_union ..

theorem push_mem (m : Circle P c) (e : Supports P l z) :
    Supports P (transmit P c l) (c z) :=
  (mem_image ..).mpr ⟨z%P,e,m.congr (Int.emod_emod ..)⟩

/-- A projected label can spare its unit if the right child already
supplies the same label, or a later point of the same fibre does. -/
def Spare (P : Int) (c : Int → Int) (l r : Keys) (x : Int) : Prop :=
  Supports P r (c x) ∨ ∃ t, Supports P l t ∧ x<t ∧ c t=c x

theorem spare_same {x y : Int} (m : Circle P c) (e : x%P=y%P)
    (h : Spare P c l r x) : Spare P c l r y := by
  rcases h with h|⟨t,b,a,j⟩
  · exact .inl (by unfold Supports; rw [← m.congr e]; exact h)
  have d := div_diff.mpr e.symm
  right
  refine ⟨t+(y-x),?_,by omega,?_⟩
  · unfold Supports
    rw [shift_mod _ d]
    exact b
  rw [m.shift _ _ d,j,← m.shift _ _ d,show x+(y-x)=y by omega]

theorem top_copy (p : 0<P) (m : Circle P c) (h : Supports P l z) :
    ∃ x, Supports P l x ∧ c x=c z ∧
      ∀ y, Supports P l y → x<y → c y≠c x := by
  suffices ∀ k : Nat, ∀ t, Supports P l t → c t=c z →
      adj P c (c z) - t ≤ k → ∃ x, Supports P l x ∧ c x=c z ∧
        ∀ y, Supports P l y → x<y → c y≠c x by
    exact this ((adj P c (c z) - z).toNat) z h rfl (by omega)
  intro k
  induction k with
  | zero =>
    intro t ht e u
    refine ⟨t,ht,e,?_⟩
    intro y _ a w
    have := (adj_le p m y (c z)).mpr (Int.le_of_eq (w.trans e))
    omega
  | succ k ih =>
    intro t ht e u
    by_cases b : ∃ y, Supports P l y ∧ t<y ∧ c y=c t
    · obtain ⟨y,a,v,w⟩ := b
      exact ih y a (w.trans e) (by omega)
    exact ⟨t,ht,e,fun y a v w => b ⟨y,a,v,w⟩⟩

/-- Count a collision only once, including coincidences between the two children. -/
theorem spare_bound (p : 0<P) (m : Circle P c) (l r : Keys) :
    ∃ s : Keys, (∀ x, Supports P l x → Spare P c l r x → Supports P s x) ∧
      ((transmit P c l).union r).size + s.size ≤ l.size+r.size := by
  classical
  let s := l.keep (fun t => decide (Supports P l t ∧ Spare P c l r t))
  refine ⟨s,?_,?_⟩
  · intro x t a
    exact (mem_keep ..).mpr ⟨t,decide_eq_true
      ⟨by unfold Supports; rw [Int.emod_emod]; exact t,
       spare_same m (Int.emod_emod ..).symm a⟩⟩
  have sub : ∀ x ∈ s, x ∈ l := fun _ hx => ((mem_keep ..).mp hx).1
  have g : ((transmit P c l).union r).size ≤ ((transmit P c (l.diff s)).union r).size := by
    apply card_mono
    intro z hz
    refine (mem_union ..).mpr ?_
    rcases (mem_union ..).mp hz with u|u
    · obtain ⟨x,t,rfl⟩ := (mem_image ..).mp u
      by_cases a : x ∈ s
      · have q := of_decide_eq_true ((mem_keep ..).mp a).2
        obtain ⟨y,b,e,w⟩ := top_copy p m q.1
        by_cases j : c x%P ∈ r
        · exact .inr j
        left
        rw [← e]
        apply push_mem m
        refine (mem_diff ..).mpr ⟨b,?_⟩
        intro u
        have k := of_decide_eq_true ((mem_keep ..).mp u).2
        rcases spare_same m (Int.emod_emod ..) k.2 with d|⟨t,a,g,f⟩
        · exact j (by rw [←e]; exact d)
        exact w t a g f
      exact .inl ((mem_image ..).mpr ⟨x,(mem_diff ..).mpr ⟨t,a⟩,rfl⟩)
    exact .inr u
  have := card_union (transmit P c (l.diff s)) r
  have := transmit_size P c (l.diff s)
  have := card_remainder sub
  omega

end Two.Duo
