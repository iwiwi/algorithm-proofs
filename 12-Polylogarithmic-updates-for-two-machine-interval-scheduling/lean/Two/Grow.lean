module

public import Two.SampleCost

@[expose] public section

variable {δ : Nat}

namespace Two

open Keys

variable {P w : Int} {f g : Int → Int} {s t : Keys}

theorem Local.fresh (hp : 0 < P) (ns : Inside P s) (nt : Inside P t)
    (cf : Circle P f) (cg : Circle P g) (d : Local P w f g) (sub : ∀ x ∈ s, x ∈ t) :
    (newly P w t f g).size + (transmit P f s).size ≤ (transmit P g t).size + 5 := by
  have := new_card hp ns nt cf cg d
  have := card_split (transmit P g t) (transmit P f s)
  have := d.loss sub
  omega

theorem Local.outside (hp : 0 < P) (ns : Inside P s) (nt : Inside P t)
    (cf : Circle P f) (cg : Circle P g) (d : Local P w f g) (sub : ∀ x ∈ s, x ∈ t)
    {y : Int} (e : y ∉ affected P w s t f g) :
    y ∈ transmit P f s ↔ y ∈ transmit P g t := by
  by_cases b : 0 ≤ y ∧ y < P
  · have ey := Int.emod_eq_of_lt b.1 b.2
    have u : repeats P (transmit P f s) y ↔ repeats P (transmit P g t) y := by
      rw [transmit_eq ns cf,transmit_eq nt cg]
      exact exists_congr (d.stable (y:=y) hp nt cf cg sub (by rwa [ey]))
    simpa only [repeats,ey] using u
  · exact iff_of_false (fun m => b (transmit_inside hp _ _ y m))
      (fun m => b (transmit_inside hp _ _ y m))

theorem Keys.diff_count (h : ∀ x ∈ s, x ∈ t) :
    (t.diff s).size + s.size = t.size := by
  have u : s.diff t = empty := by
    ext x; simp; exact h x
  have v := card_split t s
  rw [u] at v
  exact v

theorem Keys.Inside.diff (h : Inside P s) (t : Keys) : Inside P (s.diff t) :=
  fun _ hx => h _ ((mem_diff ..).mp hx).1

theorem Keys.Inside.union (h : Inside P s) (u : Inside P t) : Inside P (s.union t) :=
  fun _ hx => ((mem_union ..).mp hx).elim (h _) (u _)

theorem Keys.Inside.one (h : 0 < P) (x : Int) : Inside P (Keys.one (x%P)) := by
  intro y m
  rw [(mem_one ..).mp m]
  exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ h⟩

namespace Machine

open Cell

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {m : I → Nat} {p w a : I → Int} {s t u v : I → Keys} {f g : I → Int → Int}

def Batch.eq (k : Batch δ D m s) (h : ∀ i, s i = t i) : Batch δ D m t := by
  rw [← funext h]; exact k

def Batch.select (k : Batch δ D m s)
    (sub : ∀ i x, x ∈ t i → x ∈ s i)
    (test : ∀ {J : Type} {E : Context J} {e : J → I}, Access E D e →
      ∀ {y : J → Int}, (∀ j, y j ∈ s (e j)) → Word δ E y →
        Test δ E (fun j => y j ∈ t (e j))) : Batch δ D m t := by
  obtain ⟨l,r,b,c⟩ := k
  have out := r.filter (fun i x => decide (x ∈ t i)) (by
    intro J E e a y hy z
    have mem : ∀ j, y j ∈ s (e j) := fun j => (b _ _).mp (hy j)
    exact (test a mem ⟨z,c a mem⟩).iff (by simp))
  refine ⟨_,out,?_,fun e _ h => c e (fun j => sub _ _ (h j))⟩
  intro i z
  simp [b]
  exact sub i z

def transmit_member (h : Period δ D p) (u : SetRead (δ+1) D s) (hs : ∀ i, Inside (p i) (s i))
    (c : ∀ i, Circle (p i) (f i)) (q : Query δ D f) (wa : Word (δ+1) D a) :
    Test (δ+1) D (fun i => a i ∈ transmit (p i) (f i) (s i)) :=
  (Fast.isNil (preEntry h u hs c q wa)).neg.iff (fun _ => Keys.nonempty ..)

def Batch.grow (old : SetRead δ D s) (sub : ∀ i x, x ∈ s i → x ∈ t i)
    (a : Batch δ D m (fun i => (t i).diff (s i))) :
    Work δ D m (fun i => (t i).index) := by
  apply a.patchWork (old:=fun i => (s i).entries (fun _ => .nil))
    (new:=fun i => (t i).entries (fun _ => .nil)) (old.weaken a.pos)
  · intro i x e
    have m : x ∈ s i ↔ x ∈ t i :=
      ⟨sub i x,fun h => Classical.byContradiction (fun n => e ((mem_diff ..).mpr ⟨h,n⟩))⟩
    simp [entries,m]
  · intro J E g k y hy _
    exact ((Fast.nil E).both (Fast.nil E)).eq (fun j => by
      simp [entries,((mem_diff ..).mp (hy j)).1])

/-- Maintain a union of the right child's keys and the image of the left.
The old union suffices. A separate copy of that image is unnecessary. -/
def Batch.propagate (h : Period δ D p) (right : SetRead (δ+1) D v) (left : SetRead (δ+1) D t)
    (old : SetRead (δ+1) D (fun i => (u i).union (Keys.transmit (p i) (f i) (s i))))
    (hs : ∀ i, Inside (p i) (s i)) (ht : ∀ i, Inside (p i) (t i))
    (cf : ∀ i, Circle (p i) (f i)) (cg : ∀ i, Circle (p i) (g i))
    (q : Query δ D f) (q' : Query δ D g) (ww : Word (δ+1) D w)
    (sub : ∀ i x, x ∈ s i → x ∈ t i)
    (d : ∀ i, Local (p i) (w i) (f i) (g i))
    (a : Batch (δ+1) D m (fun i => (t i).diff (s i)))
    (b : Batch (δ+1) D m (fun i => (v i).diff (u i)))
    (cost : Budget D m (fun i => (newly (p i) (w i) (t i) (f i) (g i)).size + 1)) :
    Batch (δ+1) D m (fun i => ((v i).union (Keys.transmit (p i) (g i) (t i))).diff
      ((u i).union (Keys.transmit (p i) (f i) (s i)))) := by
  have aff := Batch.affected h.next left ht cf cg (q.lower h.read h.pos cf) q'.next
    (q'.lower h.read h.pos cg) ww a cost
  apply (b.union aff).select
  · intro i x e
    obtain ⟨l,r⟩ := (mem_diff ..).mp e
    rw [mem_union] at r ⊢
    rcases (mem_union ..).mp l with y|y
    · exact Or.inl ((mem_diff ..).mpr ⟨y,fun z => r (.inl z)⟩)
    · right
      exact Classical.byContradiction (fun n => r (.inr
        (((d i).outside (h.pos i) (hs i) (ht i) (cf i) (cg i) (sub i) n).mpr y)))
  · intro J E g' k y _ wy
    have z := transmit_member (h.atCtx k) (Stored.atCtx left k)
      (fun _ => ht _) (fun _ => cg _) (q'.atCtx k) wy
    exact ((((Stored.atCtx right k).member wy).or z).and
      (((Stored.atCtx old k).member wy).neg)).iff (by simp)

end Machine
end Two
