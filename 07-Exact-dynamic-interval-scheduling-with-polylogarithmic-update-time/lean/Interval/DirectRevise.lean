module

public import Interval.DirectBuild

@[expose] public section

/-! A deletion adds the removed finish as one new anchor at each
affected region. The tests can still use older retained anchors. -/
namespace Interval.Direct
open OrderedKeys (Token Tree)

variable {τ : Domain}

structure Changed (τ : Domain) where
  patch : Book τ
  terminal : Point τ
  work : Nat

def recombine (w : Params) (z : Fence τ) (old : Book τ) (base : IndexTree τ)
    (l r : Book τ) (y : Point τ) (cost : Nat) : Changed τ :=
  let test := updateTest old.top y (joinTest base.top l.top r.top)
  let v := fix w (bound z) test
  ⟨.fork v.table l r,y,1+v.blocks w+cost⟩

def revise (w : Params) (z : Fence τ) (i : Job τ.T) :
    Tree τ → Book τ → IndexTree τ → Changed τ
  | .empty, _, _ => ⟨reuse .empty,.center i.r,1⟩
  | .node _ x l r, u, s =>
    if leftOf x i then
      let a := revise w z i l u.left s.left
      let y := (u.right.top.full.read a.terminal).last
      recombine w z u s a.patch u.right y a.work
    else
      let b := revise w (some x) i r u.right s.right
      recombine w z u s u.left b.patch b.terminal b.work

def Changed.Valid (X : Times τ) (z : Fence τ) (t : Tree τ)
    (q : Pool τ.T) (f : Fresh) (i : Job τ.T) (G : List Nat) (c h : Nat)
    (v : Changed τ) : Prop :=
  ∃ c', Layer X z t q f v.patch ((num X i).r :: G) c' ∧
    v.terminal.Real X ∧ v.terminal.val X = (scan (image X q) (num X i).r).last ∧
    v.work + c' ≤ Fast.fee h + c

variable {X : Times τ} {w : Params} {z : Fence τ} {t l r : Tree τ} {x : Token τ}
  {m h c : Nat} {p q : Pool τ.T} {f : Fresh} {G L R : List Nat} {i : Job τ.T}
  {s : IndexTree τ} {u : Book τ}

theorem Within.add_left (h : Within (L ++ R) G) (a : Nat) :
    Within ((a :: L) ++ R) (a :: G) := by
  rw [List.cons_append]
  exact ⟨List.cons_subset_cons _ h.keep, by simpa using h.size⟩

theorem Within.add_right (h : Within (L ++ R) G) (a : Nat) :
    Within (L ++ a :: R) (a :: G) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    rcases List.mem_append.mp hy with left | right
    · exact List.mem_cons_of_mem _ (h.keep (List.mem_append.mpr (.inl left)))
    rcases List.mem_cons.mp right with same | m
    · exact List.mem_cons.mpr (.inl same)
    exact List.mem_cons_of_mem _ (h.keep (List.mem_append.mpr (.inr m)))
  · have := h.size
    simp only [List.length_append,List.length_cons] at *
    omega

theorem Region.newAbove (zone : Region X z t p) (e : Excise p i q)
    (old : Layer X z t p f u G c) :
    ∀ a ∈ (num X i).r :: G, (bound z).val X ≤ a := by
  intro a m
  rcases List.mem_cons.mp m with rfl | mem
  · exact zone.starts _ (List.mem_map.mpr ⟨i,excise_mem e,rfl⟩)
  exact old.here.above _ mem

theorem deletion_change (zone : Region X z t p) (e : Excise p i q) (G : List Nat) :
    Change (Point.val X (bound z)) (image X p) (image X q) (imageOf (image X p) G)
      (imageOf (image X q) ((num X i).r :: G)) (scan (image X q) (num X i).r).last :=
  mapped_change e zone.sorted zone.starts (List.subset_cons_of_subset _ (List.Subset.refl _))
    (List.mem_cons_self ..) (Nat.le_refl _)

theorem recombine_ok {a b : Book τ} {cl cr cost : Nat} {y : Point τ}
    (world : World w X) (zone : Region X z (.node m x l r) p) (e : Excise p i q)
    (old : Layer X z (.node m x l r) p f u G c)
    (idx : Index X z (.node m x l r) (older X f q) s)
    (le : Layer X z l (lower x q) f a L cl)
    (re : Layer X (some x) r (upper x q) f b R cr)
    (keep : Within (L++R) ((num X i).r :: G)) (real : y.Real X)
    (term : y.val X = (scan (image X q) (num X i).r).last)
    (bill : cost+cl+cr+bank X z p G ≤ Fast.fee h+c) :
    Changed.Valid X z (.node m x l r) q f i G c (h+1) (recombine w z u s a b y cost) := by
  have zn := zone.remove e
  have joined := pair_facts zn le re
  have ch := deletion_change zone e G
  rw [← term] at ch
  have facts := joined.update (base := s.top) (prev := u.top) (p := image X p) (G := G)
    world zone.axis.point real keep.keep
  rw [mapped_parts X x zn.order] at facts
  have base := idx.root
  rw [image_base] at base
  have paid := facts base old.here.data ch
  refine ⟨_,Layer.fork zn le re paid.good (zone.newAbove e old) keep,real,term,?_⟩
  have pay := paid.bill
  simp only [recombine,Fast.fee_step,bank] at bill ⊢
  omega

theorem revise_leaf (zone : Region X z .empty p) (e : Excise p i q)
    (old : Layer X z .empty p f u G c) :
    Changed.Valid X z .empty q f i G c h (revise w z i .empty u s) := by
  have known := zone.seen i (excise_mem e)
  have nil : q = [] := by
    have single := zone.single (excise_mem e)
    obtain ⟨a,b,rfl,rfl⟩ := e
    have := congrArg List.length single
    simp at this
    apply List.eq_nil_of_length_eq_zero
    rw [List.length_append]
    omega
  subst q
  have above := zone.newAbove e old
  refine ⟨bank X z [] ((num X i).r :: G), ⟨⟨above, ?_, ?_, .inl ⟨rfl,rfl⟩⟩, rfl⟩,
    known.real, ?_, ?_⟩
  · exact ⟨List.nil_subset _,Nat.zero_le _⟩
  · exact inherit_ok (full_empty ..) (Nat.le_refl _) (fun _ _ _ _ m => False.elim (List.not_mem_nil m))
  · exact known.coords.2.symm
  · have prior := zone.regular
    have ch := deletion_change zone e G
    have now := (zone.remove e).regular
    have cap := prior.release now ch.persist ch.room
      (y := (scan (image X []) (num X i).r).last) (fun x xb ne => (ch.steady x xb ne).1)
    rw [old.2]
    simp only [revise,bank,Fast.bank,Fast.fee]
    omega

theorem revise_ok (world : World w X) (zone : Region X z t p) (e : Excise p i q)
    (old : Layer X z t p f u G c) (idx : Index X z t (older X f q) s)
    (short : t.height ≤ h) :
    Changed.Valid X z t q f i G c h (revise w z i t u s) := by
  induction t generalizing h z p q G u c s with
  | empty => exact revise_leaf zone e old
  | node m x l r il ir =>
    rw [Tree.height] at short
    cases h with
    | zero => omega
    | succ h =>
      have zn := zone.remove e
      have a := idx.left
      have b := idx.right
      rw [older_lower] at a
      rw [older_upper] at b
      have oo := old
      obtain ⟨_, L, R, cl, cr, le, re, sub, eq⟩ := oo
      rw [revise]
      split
      next test =>
        obtain ⟨cut, same⟩ := excise_left e test
        obtain ⟨ca, valid, real, term, bill⟩ := il (h := h) zone.left cut le a (by omega)
        rw [same] at re
        have endLe := zone.ends x (num X i)
          (List.mem_map.mpr ⟨i,excise_mem cut,rfl⟩)
        have cap := scan_last_le (zn.ends x) endLe
        have see := re.here.data.index.look real.low.ok
          (by rw [term]; exact cap)
        apply recombine_ok world zone e old idx valid re (sub.add_left _) (see.asReal real)
        · rw [see.last,term]
          exact (congrArg Out.last (scan_append (image X (lower x q))
            (image X (upper x q)) (num X i).r) |>.symm).trans
              (congrArg (fun xs => (scan xs (num X i).r).last)
                (mapped_parts X x zn.order))
        · omega
      next test =>
        obtain ⟨same, cut⟩ := excise_right e test
        obtain ⟨ca, valid, real, term, bill⟩ := ir (h := h) zone.right cut re b (by omega)
        rw [same] at le
        apply recombine_ok world zone e old idx le valid (sub.add_right _) real
        · have endGe := zone.right.starts (num X i)
            (List.mem_map.mpr ⟨i,excise_mem cut,rfl⟩)
          have cap : Ends (num X i).r (image X (lower x q)) := fun j hj =>
            Nat.le_trans (zn.ends x _ hj) endGe
          have skip := scan_ghost (j := num X i) (image X (upper x q)) cap
          rw [mapped_parts X x zn.order] at skip
          exact term.trans skip.symm
        · omega

end Interval.Direct
