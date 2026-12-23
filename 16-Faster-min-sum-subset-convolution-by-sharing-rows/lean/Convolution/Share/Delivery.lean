module

public import Convolution.Share.Phase
public import Convolution.SumTables

@[expose] public section
set_option autoImplicit false

/-! Select orbit representatives and distribute pointers to their tables.
Taking the first pointer avoids counting a receiver multiple times. -/

namespace MSSC
variable {A B C I : Type} [Model A] [Model B] [Model C] {n b m p t : I → Nat} {x : I → A} {xs : I → List B}
    {c : I → Code} {r : I → Pair}

def Batch.select {f : I → B → Bool} {w : I → B → Nat} (h : Batch n x xs b)
    (hf : Work (fun p : AtList xs => n p.1) (fun p => (x p.1,p.2.val))
      (fun p => f p.1 p.2.val) (fun p => w p.1 p.2.val))
    (hw : Within n (fun i => mass (xs i) (w i)) b) :
    Batch n x (fun i => (xs i).filter (f i)) b := by
  let g i z := if f i z then [z] else []
  have hg : Batch (fun p : AtList xs => n p.1) (fun p => (x p.1,p.2.val))
      (fun p => g p.1 p.2.val) (fun p => w p.1 p.2.val) := by
    refine ⟨hf.keep.finish ?_, ((Poly.const 1).within _).mono ?_⟩
    · exact (Fast.id _).snd.choose
        ((Fast.id _).fst.snd.cons (Fast.nil _ _)) (Fast.nil _ _)
    · intro p; unfold g; split <;> simp
  apply (h.flat (f := g) (w := w) hg hw).change
  intro i
  induction xs i with
  | nil => rfl
  | cons a l ih => cases e : f i a <;> simp [g,e,← ih]

def leads_work (hc : Known n x c) (ht : Fast n x t) (pt : Poly n t)
    (hr : Known n x r) :
    Work n x (fun i => leads (c i) (t i) (r i)) (fun i => 2^t i) := by
  let l i := cube (t i)
  have hv := ShortRows.arg (ShortRows.cube pt) x
  have h := (hc.member l).move hv (hr.member l)
  have e := h.fst.ordinal.lt (hr.member l).fst.ordinal
  exact ((ht.cube pt).filter (f := fun i v =>
    decide (ordinal (move (c i) v (r i)).1 < ordinal (r i).1)) e).code.finish (.empty (.id _))

def leaders_work (hm : Fast n x m) (pm : Poly n m) (hc : Known n x c)
    (ht : Fast n x t) (pt : Poly n t) :
    Batch n x (fun i => leaders (m i) (t i) (c i)) (fun i => 3^m i * 2^t i) := by
  let l i := rows (m i)
  have h := (hm.rows pm).grow (b := fun i => 3^m i * 2^t i)
    (.by_le fun _ => Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  apply h.select (f := fun i => leads (c i) (t i)) (w := fun i _ => 2^t i)
    (leads_work (hc.member l) (ht.member l) (pt.reindex Sigma.fst) ((ShortRows.rows pm).arg x))
  exact .by_le fun _ => by simp [mass_const]

theorem ShortRows.leaders (pm : Poly n m) (t : I → Nat) (c : I → Code) :
    ShortRows n (fun i => MSSC.leaders (m i) (t i) (c i)) :=
  (ShortRows.rows pm).filter _

def Known.broad (h : Known n x p) (hr : Known n x r) :
    Fast n x (fun i => MSSC.broad (p i) (r i)) :=
  hr.snd.pop.eq h

theorem ShortRows.selected (pm : Poly n m) (p t : I → Nat) (c : I → Code) :
    ShortRows n (fun i => MSSC.selected (m i) (p i) (t i) (c i)) :=
  (ShortRows.leaders pm t c).filter _

def packets (t : Nat) (c : Code) (f : Pair → B) (r : Pair) :=
  (cube t).map fun v => (move c v r, f r)

def delivery (m p t : Nat) (c : Code) (f : Pair → B) :=
  group ((selected m p t c).flatMap (packets t c f))

omit [Model B] in
theorem delivered {m p t : Nat} {c : Code} {r : Pair} (f : Pair → B) (defaultB : B)
    (hc : c.length = m) (hr : r ∈ rows m) (hb : broad p r)
    (same : ∀ p ∈ rows m, ∀ v ∈ cube t, f (move c v p) = f p) :
    (delivery m p t c f r).headD defaultB = f r := by
  apply group_head
  · obtain ⟨v,hv,h⟩ := leader_exists c t r
    apply List.mem_flatMap.mpr
    refine ⟨move c v r, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨move_mem hc hr v,h⟩,hb⟩,
      List.mem_map.mpr ⟨v,hv,?_⟩⟩
    simp [move_twice hc hr,same r hr v hv]
  · intro w hw
    obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp hw
    obtain ⟨v,hv,e⟩ := List.mem_map.mp h
    have h₁ : move c v p = r := congrArg Prod.fst e
    have h₂ : f p = w := congrArg Prod.snd e
    rw [← h₂,← h₁,same p (List.mem_filter.mp (List.mem_filter.mp hp).1).1 _ hv]

def packets_work {f : I → Pair → B} (hc : Known n x c) (ht : Fast n x t) (pt : Poly n t)
    (hr : Known n x r) (hf : Work n x (fun i => f i (r i)) b) (hb : ∀ i, 2^t i ≤ b i) :
    Batch n x (fun i => packets (t i) (c i) (f i) (r i)) b := by
  let y i := f i (r i)
  let l i := cube (t i)
  have hv := (ShortRows.cube pt).arg (fun i => (x i,y i))
  have h := ((hc.attach y).member l).move hv ((hr.attach y).member l)
  apply Batch.bind hf.keep
  apply (((ht.attach y).cube pt).grow (.by_le hb)).map
  exact h.fast.pair (Fast.id _).fst.snd

/-- List the leaders once and evaluate only the selected ones. -/
def delivery_work {f : I → Pair → B} (hP : Known n x p) (hm : Fast n x m) (pm : Poly n m)
    (hc : Known n x c) (hlen : ∀ i, (c i).length = m i)
    (ht : Fast n x t) (pt : Poly n t)
    (hb : ∀ i, 2^t i ≤ b i)
    (hf : Work (fun p : AtList (fun i => selected (m i) (p i) (t i) (c i)) => n p.1)
      (fun p => (x p.1,p.2.val)) (fun p => f p.1 p.2.val) (fun p => b p.1)) :
    Work n x (fun i => delivery (m i) (p i) (t i) (c i) (f i))
      (fun i => 3^m i * 2^t i + (selected (m i) (p i) (t i) (c i)).length * b i) := by
  let l i := selected (m i) (p i) (t i) (c i)
  have hs := ShortRows.selected pm p t c
  have hp := packets_work (f := fun p : AtList l => f p.1) (hc.member l)
    (ht.member l) (pt.reindex Sigma.fst) (hs.arg x) hf (fun p => hb p.1)
  have h₀ := (leaders_work hm pm hc ht pt).filter (f := fun i => broad (p i))
    ((hP.member _).broad ((ShortRows.leaders pm t c).arg x))
  have h := h₀.grow
    (b := fun i => 3^m i * 2^t i + (l i).length * b i) (.by_le fun _ => Nat.le_add_right _ _)
  have hg := h.flat (f := fun i => packets (t i) (c i) (f i)) (w := fun i _ => b i)
    hp (.by_le fun _ => by rw [mass_const]; exact Nat.le_add_left _ _)
  apply hg.group
  obtain ⟨d,hd⟩ := ShortRows.rows pm
  refine ⟨d, fun ⟨i,z,hz⟩ => ?_⟩
  obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp hz
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hm
  exact hd ⟨i,_,move_mem (hlen i) (List.mem_filter.mp (List.mem_filter.mp hu).1).1 v⟩

def Fast.zeroTable [Sized B] [DecidableEq B] (x : I → A) :
    Fast n x (fun (_ : I) (_ : B) => (0:Int)) := by
  let z := fun _ : I => ([] : List (B × Int))
  have h : Fast n x z := Fast.nil _ _
  apply (h.feed ((Work.scatter z Sized.law).fast ((Poly.const 0).mono ?_))).change
  · intro i; funext u; simp [scatter_apply,z]
  · intro i; simp [z]

end MSSC
