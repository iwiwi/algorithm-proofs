module

public import Convolution.Reserve.Rare

@[expose] public section
set_option autoImplicit false

/-! The program needs only yes/no answers. Each report casts one vote.
An assignment can occur more than once without changing any test. -/

namespace MSSC.Reserve

def matchesSum (q : Query) (u : Pair) :=
  decide (q.X u.1 + q.Y u.2 = q.Z (cup u.1 u.2))

theorem length_direct {r : Profile} {j : Nat} {z : Pair} (h : z ∈ direct r j) :
    (cup z.1 z.2).length=r.n := by
  obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨a,b⟩,hp,rfl⟩ := List.mem_map.mp h
  obtain ⟨ha,hb⟩ := mem_cross.mp hp
  obtain ⟨e₁,e₂⟩ := row_lengths (member.mp (subset ha)).1
  obtain ⟨g₁,g₂⟩ := row_lengths (member.mp hb).1
  obtain ⟨h₁,h₂,h₃,_⟩ := valid_half hu
  simp only [together,cup_length,List.length_append,e₁,e₂,g₁,g₂,Profile.n]; omega

def vote (q : Query) (u : Pair) :=
  (cup u.1 u.2, if matchesSum q u then (1 : Int) else 0)

def votes (q : Query) (r : Profile) (j : Nat) := scatter ((direct r j).map (vote q))

def quick (q : Query) (r : Profile) (j : Nat) : List Mask :=
  if light r then (cube r.n).filter fun s => !(decide (votes q r j s=0)) else []

def batch (p : Pattern) (q : Query) (r : Profile) (j : Nat) : List Mask :=
  if winning p r.a r.b r.c then
    let t := p.dims r.n
    (share r.n j (jobs r t)).flatMap (emit q t)
  else []

def pieces (q : Query) (r : Profile) (j : Nat) :=
  quick q r j ++ batch .central q r j ++ batch .adjacent q r j ++ batch .middle q r j ++
    batch .near q r j ++ batch .upper q r j ++ batch .high q r j ++
    batch .higher q r j ++ batch .last q r j ++ batch .low q r j ++ batch .rare q r j

def directed (q : Query) (j : Nat) := q.ranks.flatMap fun u => pieces q (q.profile u) j

def hits (q : Query) (j : Nat) := directed q j ++ directed q.swap j

def flags (q : Query) (j : Nat) := scatter ((hits q j).map fun s => (s,(1:Int)))

variable {j n : Nat} {r : Profile} {q : Query} {s a b : Mask}

theorem votes_mem : votes q r j s ≠ 0 ↔
    ∃ u ∈ direct r j, cup u.1 u.2 = s ∧ matchesSum q u := by
  rw [votes,scatter_apply,total_map,total_nz]
  · apply exists_congr
    intro u
    by_cases h : cup u.1 u.2=s <;> cases e : matchesSum q u <;> simp [vote,h,e]
  · intro u _
    unfold vote
    split <;> simp <;> split <;> decide

theorem pieces_mem : s ∈ pieces q r j ↔ s ∈ quick q r j ∨ ∃ p, s ∈ batch p q r j := by
  simp only [pieces,List.mem_append]
  constructor
  · intro hh
    rcases hh with (((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h
    · exact .inl h
    · exact .inr ⟨.central,h⟩
    · exact .inr ⟨.adjacent,h⟩
    · exact .inr ⟨.middle,h⟩
    · exact .inr ⟨.near,h⟩
    · exact .inr ⟨.upper,h⟩
    · exact .inr ⟨.high,h⟩
    · exact .inr ⟨.higher,h⟩
    · exact .inr ⟨.last,h⟩
    · exact .inr ⟨.low,h⟩
    · exact .inr ⟨.rare,h⟩
  · rintro (h|⟨p,h⟩)
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl h)))))))))
    · cases p
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr h)))))))))
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr h))))))))
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr h)))))))
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr h))))))
      · exact .inl (.inl (.inl (.inl (.inl (.inr h)))))
      · exact .inl (.inl (.inl (.inl (.inr h))))
      · exact .inl (.inl (.inl (.inr h)))
      · exact .inl (.inl (.inr h))
      · exact .inl (.inr h)
      · exact .inr h

theorem flags_mem : flags q j s ≠ 0 ↔ s ∈ directed q j ∨ s ∈ directed q.swap j := by
  rw [flags,scatter_apply,total_map,total_nz (by intros; dsimp; split <;> decide)]
  simp [hits]

theorem directed_sound (h : s ∈ directed q j) :
    ∃ a b, Cut a b s ∧ q.X a + q.Y b = q.Z s := by
  obtain ⟨u,_,h⟩ := List.mem_flatMap.mp h
  rcases pieces_mem.mp h with g|⟨p,g⟩
  · unfold quick at g
    split at g
    · have he : votes q (q.profile u) j s ≠ 0 := by
        simpa using (List.mem_filter.mp g).2
      obtain ⟨v,hv,rfl,hg⟩ := votes_mem.mp he
      exact ⟨_,_,rows_good hv,of_decide_eq_true hg⟩
    · nomatch g
  · unfold batch at g
    split at g
    · rename_i he
      obtain ⟨w,hw,hm⟩ := List.mem_flatMap.mp g
      have hl := legal (outer_pos he) (subset hw)
      rw [q.profile_dim u] at hl hm
      exact hl.sound hm
    · nomatch g

theorem flags_sound (h : flags q j s ≠ 0) :
    ∃ a b, Cut a b s ∧ q.X a + q.Y b = q.Z s := by
  rcases flags_mem.mp h with g|g
  · exact directed_sound g
  obtain ⟨a,b,hc,he⟩ := directed_sound g
  exact ⟨b,a,hc.exchange,(Int.add_comm ..).trans he⟩

theorem pieces_complete (hs : s.length = r.n) (hc : Cut a b s)
    (ha : pop a=r.a) (hb : pop b=r.b) :
    ∃ j < passes r.n, ∀ q : Query, q.n=r.n → q.X a + q.Y b = q.Z s → s ∈ pieces q r j := by
  rcases regions (show r.a+r.b+r.c=r.n from rfl) r.ordered with hl|⟨p,hp⟩
  · obtain ⟨j,hj,he⟩ := enumeration hs hc ha hb
    refine ⟨j,hj,fun q _ e => pieces_mem.mpr (.inl ?_)⟩
    rw [quick,ite_eq_left (show light r from hl)]
    have h : votes q r j s ≠ 0 :=
      votes_mem.mpr ⟨(a,b),he,hc.union_eq,by simp [matchesSum,hc.union_eq,e]⟩
    exact List.mem_filter.mpr ⟨mem_cube.mpr hs,by simpa using h⟩
  · obtain ⟨w,hw,hv⟩ := receive (outer_pos hp) hs hc ha hb
    obtain ⟨j,hj,he⟩ := assigned r.n hw
    refine ⟨j,hj,fun q hq e => pieces_mem.mpr (.inr ⟨p,?_⟩)⟩
    rw [batch,ite_eq_left hp]
    have ho := legal (outer_pos hp) hw
    exact List.mem_flatMap.mpr ⟨w,he,hv.report (hq.symm ▸ ho) (hs.trans hq.symm) hc e⟩

theorem ordered (hs : s.length=n) (hc : Cut a b s) (he : pop a ≤ pop b) :
    ∃ j < passes n, ∀ q : Query, q.n=n → q.X a + q.Y b = q.Z s → s ∈ directed q j := by
  have hm := Nat.le_trans (Nat.le_of_eq hc.ranks) (Nat.le_trans (pop_le s) (Nat.le_of_eq hs))
  let r : Profile := ⟨pop a,pop b,n-(pop a+pop b),he⟩
  have hr : r.n=n := Nat.add_sub_of_le hm
  obtain ⟨j,hj,h⟩ := pieces_complete (hs.trans hr.symm) hc rfl rfl
  refine ⟨j,by rwa [hr] at hj,?_⟩
  intro q hq e
  have hd : q.profile (pop a,pop b) = r := by
    simp only [Query.profile,r,hq,Nat.min_eq_left (show pop b ≤ n by omega),
      Nat.min_eq_left (show pop a ≤ min (pop b) (n-pop b) by omega)]
  apply List.mem_flatMap.mpr
  refine ⟨(pop a,pop b),mem_cross.mpr ⟨List.mem_range.mpr (by omega),List.mem_range.mpr (by omega)⟩,?_⟩
  rw [hd]
  exact h q (hq.trans hr.symm) e

/-- A pass chosen using only the cut works simultaneously for all
values of all three tables, including adaptively chosen thresholds. -/
def Serves (n j : Nat) (a b s : Mask) : Prop :=
  ∀ q : Query, q.n=n → q.X a+q.Y b=q.Z s → flags q j s ≠ 0

theorem covers (hs : s.length=n) (hc : Cut a b s) : ∃ j < passes n, Serves n j a b s := by
  rcases Nat.le_total (pop a) (pop b) with h|h
  · obtain ⟨j,hj,g⟩ := ordered hs hc h
    exact ⟨j,hj,fun q hq e => flags_mem.mpr (.inl (g q hq e))⟩
  · obtain ⟨j,hj,g⟩ := ordered hs hc.exchange h
    exact ⟨j,hj,fun q hq e => flags_mem.mpr (.inr (g q.swap hq ((Int.add_comm ..).trans e)))⟩

end MSSC.Reserve
