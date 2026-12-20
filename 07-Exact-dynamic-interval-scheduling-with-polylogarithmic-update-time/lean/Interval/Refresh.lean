module

public import Interval.Replace

@[expose] public section

namespace Interval.OrderedKeys

variable {τ : Domain}

def hit (p : Params) (dict : Slots τ) (t : Token τ) :=
  if t.slot < p.n then dict.read p.w t.slot else none

/-- A stale record may name a recycled key. Replacing its current
job by its new-label form more than once is legal and paid each time. -/
def refresh (p : Params) (dict : Slots τ) (g : Job τ.T → Job) :
    List (Token τ) → Fast.Store → Result Fast.Store
  | [], s => ⟨s,0,0,0⟩
  | t :: ts, s =>
    match hit p dict t with
    | none => refresh p dict g ts s
    | some i =>
      let step := replace p s (g i)
      merge step (refresh p dict g ts step.state)

def Fixed (xs : Pool τ.T) (f g : Job τ.T → Job) (queue : List (Token τ)) :=
  ∀ i ∈ xs, i.key ∉ queue.map Token.slot → f i = g i

variable {xs : Pool τ.T} {f g : Job τ.T → Job} {queue : List (Token τ)} {p : Params}
  {t : Token τ} {dict : Slots τ} {i : Job τ.T} {s : Fast.Store} {c : Nat}

theorem hit_iff (link : Tracks p dict xs) (valid : Valid p.n xs) :
    hit p dict t = some i ↔ i ∈ xs ∧ i.key = t.slot := by
  unfold hit
  split
  next low => exact link _ low _
  next high =>
    apply iff_of_false (by simp)
    rintro ⟨m, e⟩
    have := valid.2.2 _ m
    omega

theorem Fixed.step (fix : Fixed xs f g (t :: queue)) :
    Fixed xs (alter f g t.slot) g queue := by
  intro i m absent
  unfold alter
  split
  · rfl
  next ne =>
    exact fix i m (by simp [absent, ne])

theorem Fixed.skip (fix : Fixed xs f g (t :: queue))
    (link : Tracks p dict xs) (valid : Valid p.n xs) (noneFound : hit p dict t = none) :
    Fixed xs f g queue := by
  intro i m absent
  have different : i.key ≠ t.slot := by
    intro eq
    have := (hit_iff link valid).mpr ⟨m, eq⟩
    simp [noneFound] at this
  exact fix i m (by simp [absent, different])

theorem refresh_ok (valid : Valid p.n xs) (link : Tracks p dict xs)
    (hf : Keyed f) (hg : Keyed g) (bound : Bounded p (xs.map g))
    (fix : Fixed xs f g queue) (inv : Fast.Invariant p (xs.map f) s c) :
    let done := refresh p dict g queue s
    (∃ c', Fast.Invariant p (xs.map g) done.state c' ∧
      done.work + c' ≤ c + 2*budget p*queue.length) ∧ done.peak ≤ peak p := by
  induction queue generalizing s f c with
  | nil =>
    have eq : xs.map f = xs.map g := List.map_congr_left (fun j m => fix j m (by simp))
    rw [eq] at inv
    exact ⟨⟨c, inv, by simp [refresh]⟩, Nat.zero_le _⟩
  | cons t ts ih =>
    rw [refresh]
    cases e : hit p dict t with
    | none =>
      obtain ⟨⟨c', r, work⟩, size⟩ := ih hf (fix.skip link valid e) inv
      exact ⟨⟨c', r, by simp only [List.length_cons, Nat.mul_succ]; omega⟩, size⟩
    | some i =>
      obtain ⟨m, eq⟩ := (hit_iff link valid).mp e
      have small := bound (g i) (List.mem_map_of_mem m)
      obtain ⟨⟨cost, stage, bill⟩, temp⟩ := replace_ok hf hg valid m small inv
      have more := fix.step
      rw [← eq] at more
      obtain ⟨⟨c', r, work⟩, size⟩ := ih (hf.alter hg _) more stage
      refine ⟨⟨c', r, ?_⟩, Nat.max_le.mpr ⟨temp, size⟩⟩
      simp only [merge, List.length_cons, Nat.mul_succ]
      omega

def grow (t : Tree τ) (i : Job τ.T) : Tree.Growth τ :=
  let l := t.insert (start i)
  let r := l.tree.insert (finish i)
  ⟨r.tree,l.moved ++ r.moved⟩

theorem fixed_token {t : Tree τ} (d : Nat) (q : Token τ) (b : t.balanced)
    (o : t.ordered) (cv : Covers t xs) :
    Fixed xs (label t d) (label (t.insert q).tree d) (t.insert q).moved := by
  intro i mem absent
  have g := Tree.insert_good q b o
  have l := g.stable _ (cv i mem).1
    (fun m => absent (List.mem_map.mpr ⟨_,m,rfl⟩)) d 0
  have r := g.stable _ (cv i mem).2
    (fun m => absent (List.mem_map.mpr ⟨_,m,rfl⟩)) d 0
  simp only [label, l, r]

theorem grow_ok {t : Tree τ} (d : Nat) (i : Job τ.T) (b : t.balanced)
    (o : t.ordered) (cv : Covers t xs) (small : t.size+2 < 2^d) :
    let e := grow t i
    e.tree.balanced ∧ Embeds e.tree (3*d) (i :: xs) ∧
    e.tree.size = t.size+2 ∧
    Fixed xs (label t (3*d)) (label e.tree (3*d)) e.moved ∧
    e.moved.length + e.tree.credit ≤ t.credit + 12*d ∧
    e.moved.length ≤ 2*t.size+1 := by
  let u := t.insert (start i)
  let v := u.tree.insert (finish i)
  have first := Tree.insert_good (start i) b o
  have second := Tree.insert_good (finish i) first.shape first.ord
  have more : Covers u.tree xs := by
    intro j m
    exact ⟨(first.has _).mpr (.inr (cv j m).1), (first.has _).mpr (.inr (cv j m).2)⟩
  have done : Covers v.tree (i :: xs) := by
    intro j m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨(second.has _).mpr (.inr ((first.has _).mpr (.inl rfl))),
        (second.has _).mpr (.inl rfl)⟩
    · exact ⟨(second.has _).mpr (.inr (more j m).1), (second.has _).mpr (.inr (more j m).2)⟩
  have sz1 := first.size
  have sz2 := second.size
  have sh1 := b.depth (d := d) (by omega)
  have sh2 := first.shape.depth (d := d) (by omega)
  refine ⟨second.shape, ⟨second.ord, second.shape.depth (d := d) (by omega), done⟩,
    by simp only [grow]; omega, ?_, ?_, ?_⟩
  · intro j m absent
    simp only [grow, List.map_append, List.mem_append, not_or] at absent
    exact (fixed_token (3*d) (start i) b o cv j m absent.1).trans
      (fixed_token (3*d) (finish i) first.shape first.ord more j m absent.2)
  · have := first.bill
    have := second.bill
    simp only [grow, List.length_append]
    omega
  · have := first.localSize
    have := second.localSize
    simp only [grow, List.length_append]
    omega

end Interval.OrderedKeys
