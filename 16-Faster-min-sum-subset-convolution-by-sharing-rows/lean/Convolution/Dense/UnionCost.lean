module

public import Convolution.Dense.Union

@[expose] public section
set_option autoImplicit false

/-! Construction of all residue tables in the two-branch union recurrence. -/

namespace MSSC
variable {A B I : Type} [Model A] [Model B] {n d p m : I → Nat} {x : I → A} {f g : I → Matrix}
    {xs : I → List B} {t : I → Nat}

def area (d p : Nat) := 2^d * 2^p

theorem area_small (pd : Poly n d) (pp : Poly n p) :
    Small n (fun i => area (d i) (p i)) :=
  (Small.pow2 pd).mul (Small.pow2 pp)

theorem area_pos (d p : Nat) : 0 < area d p :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

def grid_work (hd : Fast n x d) (pd : Poly n d) (hp : Fast n x p)
    (pp : Poly n p) :
    Batch n x (fun i => grid (d i) (2^p i)) (fun i => area (d i) (p i)) :=
  hd.grid pd (Known.power2 hp pp) (fun _ => Nat.pow_pos (by decide))

def slice_work (c : Bool) (hd : Fast n x d) (pd : Poly n d)
    (hp : Fast n x p) (pp : Poly n p) (af : Fast n x f) (sf : ShortTable n f) :
    Work n x (fun i => support (grid (d i) (2^p i)) (slice c (f i)))
      (fun i => area (d i) (p i)) := by
  let l i := grid (d i) (2^p i)
  have hs := ShortRows.grid pd (Small.pow2 pp)
  apply (grid_work hd pd hp pp).support hs (area_small pd pp) (fun _ => nodup_grid ..)
  have ha := hs.arg x
  have h (e : Bool) := (af.member l).read (sf.pull Sigma.fst)
    (((Known.bit _ e).cons ha.fst).pair ha.snd)
  cases c
  · exact h false
  · exact (h false).iadd (h true)

def line_work (hp : Fast n x p) (pp : Poly n p) (af : Fast n x f) (sf : ShortTable n f) :
    Work n x (fun i => clip (2^p i) (line (f i) [])) (fun i => 2^p i) := by
  have ha := Known.power2 hp pp
  apply ha.tab
  · intro i z h; simp [clip,Nat.not_lt.mpr h]
  exact ((af.member _).read (sf.pull Sigma.fst)
    ((Known.nil _).pair ha.indices)).change fun u => by
      simp [line,clip,List.mem_range.mp u.2.property]

theorem ShortTable.line (sf : ShortTable n f) (u : I → Mask) :
    ShortTable n (fun i => MSSC.line (f i) (u i)) :=
  Small.reindex sf fun z : I × Nat => (z.1,u z.1,z.2)

theorem cyclic_short {a b : I → Nat → Int} (hm : Small n m) (sa : ShortTable n a)
    (sb : ShortTable n b) : ShortTable n (fun i => cyclic (m i) (a i) (b i)) := by
  obtain ⟨u,hu,fu⟩ := sa.cap
  obtain ⟨v,hv,gv⟩ := sb.cap
  have h := Small.pow2 (hu.add hv)
  apply ShortTable.ofBound (hm.mul (hm.mul (h.mul h)))
  intro i
  exact cyclic_bound
    (fun z => Nat.le_trans (fu i z) (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
    (fun z => Nat.le_trans (gv i z) (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)))

def zero_cost (hp : Fast n x p) (pp : Poly n p)
    (af : Fast n x f) (ag : Fast n x g) (sf : ShortTable n f) (sg : ShortTable n g) :
    Work n x (fun i => hull 0 (2^p i) (f i) (g i)) (fun i => 2^p i) := by
  let m i := 2^p i
  let a i := clip (m i) (line (f i) [])
  let b i := clip (m i) (line (g i) [])
  let v i := cyclic (m i) (a i) (b i)
  have sa := clip_short m (sf.line (fun _ => []))
  have sb := clip_short m (sg.line (fun _ => []))
  have hl : Work n x (fun i => (a i,b i)) (fun i => m i) :=
    (line_work hp pp af sf).both (line_work hp pp ag sg)
  have hv : Work n x v (fun i => 2^p i) :=
    hl.save (cyclic_work (hp.attach _) pp (Fast.id _).snd.fst (Fast.id _).snd.snd sa sb)
  apply hv.save
  have h : Fast n (fun i => (x i,v i)) v := (Fast.id _).snd
  have h0 := (Known.nat (n := n) (fun i => (x i,v i)) 0).fast
  have hs := ShortRows.grid (Poly.const 0) (Small.pow2 pp)
  have hq := (grid_work h0 (Poly.const 0) (hp.attach v) pp).grow
    (b := fun i => 2^p i) (.by_le fun _ => by simp [area])
  apply hq.table hs (Small.pow2 pp) (fun _ => nodup_grid ..)
    (fun _ _ h => hull_off (Nat.pow_pos (by decide)) _ _ h)
  have sc := cyclic_short (Small.pow2 pp) sa sb
  apply ((h.member _).read (sc.pull Sigma.fst) (hs.arg (fun i => (x i,v i))).snd).change
  intro z
  obtain ⟨i,⟨⟨u,r⟩,hu⟩⟩ := z
  have he : u = [] := List.eq_nil_of_length_eq_zero (mem_grid.mp hu).1
  subst u
  simp only [hull_zero,v]
  apply total_congr
  intro j hj
  apply total_congr
  intro t ht
  simp only [a,b,clip,List.mem_range.mp hj,List.mem_range.mp ht,↓reduceIte]
  rfl

namespace Union

def capSize (cap d : Nat) := 2^(cap+(cap-d))

theorem slice_bound {cap d : Nat} {f : Matrix} (hd : 0 < d) (le : d ≤ cap)
    (hf : ∀ z, (f z).natAbs ≤ capSize cap d) (l : List Point) (c : Bool) (u : Point) :
    (support l (slice c f) u).natAbs ≤ capSize cap (d-1) := by
  unfold support
  split
  · have he : capSize cap (d-1) = capSize cap d + capSize cap d := by
      unfold capSize
      rw [show cap + (cap-(d-1)) = cap + (cap-d) + 1 by omega,Nat.pow_succ]
      omega
    rw [he]
    cases c
    · exact Nat.le_trans (hf _) (Nat.le_add_right _ _)
    · exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add (hf _) (hf _))
  · exact Nat.zero_le _

structure Node where
  cap : Nat
  depth : Nat
  p : Nat
  f : Matrix
  g : Matrix
  depth_le : depth ≤ cap
  exp_le : p ≤ cap
  bf : ∀ z, (f z).natAbs ≤ capSize cap depth
  bg : ∀ z, (g z).natAbs ≤ capSize cap depth

namespace Node

def child (u : Node) (j : Nat) : Node :=
  if hd : 0 < u.depth then
    let l := grid (u.depth-1) (2^u.p)
    let c := decide (j = 1)
    ⟨u.cap,u.depth-1,u.p,support l (slice c u.f),support l (slice c u.g),
      Nat.le_trans (Nat.sub_le _ _) u.depth_le, u.exp_le,
      slice_bound hd u.depth_le u.bf l c, slice_bound hd u.depth_le u.bg l c⟩
  else u

def data (u : Node) := (u.depth,u.p,u.f,u.g)
def answer (u : Node) := hull u.depth (2^u.p) u.f u.g
def steps (u : Node) := area u.depth u.p

theorem depth_poly : Poly cap depth := (Poly.base _).mono fun i => i.depth_le
theorem exp_poly : Poly cap Node.p := (Poly.base _).mono fun i => i.exp_le
theorem short : Small cap (fun u => capSize u.cap u.depth) :=
  Small.pow2 ((Poly.base _).add ((Poly.base _).mono (fun _ => Nat.sub_le _ _)))
theorem short_f : ShortTable cap Node.f := ShortTable.ofBound short fun u => u.bf
theorem short_g : ShortTable cap Node.g := ShortTable.ofBound short fun u => u.bg
theorem short_out : ShortTable cap answer := hull_short depth_poly (Small.pow2 exp_poly) short_f short_g

theorem child_answer {u : Node} (hd : 0 < u.depth) (j : Nat) :
    (u.child j).answer = hull (u.depth-1) (2^u.p) (slice (decide (j=1)) u.f)
      (slice (decide (j=1)) u.g) := by
  simp only [child,hd,↓reduceDIte,answer]
  exact hull_congr (fun _ hz => support_on _ hz) (fun _ hz => support_on _ hz)

def split_cost (j : Nat) :
    Work (fun u : Positive depth => u.val.cap) (fun u => u.val.data)
      (fun u => (u.val.child j).data) (fun u => steps u.val) := by
  have h := Fast.id (n := fun u : Positive depth => u.val.cap) (fun u => u.val.data)
  have pd := depth_poly.reindex (fun u : Positive depth => u.val)
  have pp := exp_poly.reindex (fun u : Positive depth => u.val)
  have hd := ((h.fst.nat pd).sub (.nat _ 1)).fast
  have ps := pd.mono (b := fun u => u.val.depth-1) (fun _ => Nat.sub_le _ _)
  have a := slice_work (decide (j=1)) hd ps h.snd.fst pp h.snd.snd.fst (short_f.pull Subtype.val)
  have b := slice_work (decide (j=1)) hd ps h.snd.fst pp h.snd.snd.snd (short_g.pull Subtype.val)
  apply (((hd.work _).both ((h.snd.fst.work _).both (a.both b))).weaken ?_).change
  · intro u; simp [child,u.property,data]
  · exact fun _ => Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

theorem child_cap (u : Node) (j : Nat) : (u.child j).cap = u.cap := by
  unfold child; split <;> rfl

theorem child_short (j : Nat) :
    ShortTable cap (fun u => (u.child j).answer) := by
  have h := short_out.pull (fun u : Node => u.child j)
  simpa only [child_cap] using h

theorem answer_at {u : Node} (hd : 0 < u.depth) (z : Point) (len : z.1.length = u.depth) :
    u.answer z =
      let w := (z.1.tail,z.2)
      if z.1.headD false then (u.child 1).answer w - (u.child 0).answer w
      else (u.child 0).answer w := by
  rcases z with ⟨l,r⟩
  cases l with
  | nil => simp at len; omega
  | cons c a =>
    rw [child_answer hd 1,child_answer hd 0]
    unfold answer
    conv => lhs; rw [show u.depth = (u.depth-1)+1 by omega,hull_step]
    rfl

def combine_cost :
    Work (fun u : Positive depth => u.val.cap)
      (fun u => (u.val.data,(List.range 2).map (fun j => (u.val.child j).answer)))
      (fun u => u.val.answer) (fun u => steps u.val) := by
  let S := Positive depth
  let N := fun u : S => u.val.cap
  let F := fun u : S => fun j => (u.val.child j).answer
  let X := fun u : S => (u.val.data,(List.range 2).map (F u))
  let L := fun u : S => grid u.val.depth (2^u.val.p)
  have h := Fast.id (n := N) X
  have ha (j : Nat) (hj : j < 2) : Fast N X (fun u => F u j) :=
    Fast.child 2 j F hj (fun u => u.val.f) (Fast.id _).snd.snd.fst
  have pd := depth_poly.reindex (fun u : S => u.val)
  have pp := exp_poly.reindex (fun u : S => u.val)
  have hs : ShortRows N L := ShortRows.grid pd (Small.pow2 pp)
  have hx := hs.arg X
  have key := hx.fst.tail.pair hx.snd
  have hw (j : Nat) (hj : j < 2) := (ha j hj).member L |>.read
    (((child_short j).pull Subtype.val).pull Sigma.fst) key
  have val := Known.choose (hx.fst.head (.bit _ false)).fast
    ((hw 1 (by decide)).isub (hw 0 (by decide))) (hw 0 (by decide))
  apply (grid_work h.fst.fst pd h.fst.snd.fst pp).table hs (area_small pd pp)
    (fun _ => nodup_grid ..) (fun _ _ hz => hull_off (Nat.pow_pos (by decide)) _ _ hz)
  exact val.change fun z => (answer_at z.1.property _ (mem_grid.mp z.2.property).1).symm

def leaf_cost :
    Work (fun u : Bottom depth => u.val.cap) (fun u => u.val.data)
      (fun u => u.val.answer) (fun u => steps u.val) := by
  have h := Fast.id (n := fun u : Bottom depth => u.val.cap) (fun u => u.val.data)
  have pp := exp_poly.reindex (fun u : Bottom depth => u.val)
  have h0 := zero_cost h.snd.fst pp h.snd.snd.fst h.snd.snd.snd
    (short_f.pull Subtype.val) (short_g.pull Subtype.val)
  apply (h0.change ?_).weaken
  · intro u; simp [steps,area,u.property,data]
  · intro u; simp [u.property,answer,data]

def cost : Work cap data answer steps := by
  apply Work.regular 2 child depth_poly (Fast.id _).fst
  · exact fun _ => area_pos ..
  · intro u hd j _
    exact ⟨child_cap _ _,by simp [child,hd]; omega⟩
  · intro u hd
    simp only [steps,child,hd,↓reduceDIte,mass_const,List.length_range,area]
    rw [← Nat.mul_assoc, Nat.mul_comm 2,← Nat.pow_succ,
      show (u.depth-1).succ = u.depth by omega]
    exact Nat.le_refl _
  · exact fun j _ => split_cost j
  · exact combine_cost
  · exact leaf_cost

end Node
end Union

def hull_work
    (hd : Fast n x d) (pd : Poly n d) (hp : Fast n x p) (pp : Poly n p)
    (af : Fast n x f) (ag : Fast n x g) (sf : ShortTable n f) (sg : ShortTable n g) :
    Work n x (fun i => hull (d i) (2^p i) (f i) (g i)) (fun i => area (d i) (p i)) := by
  apply (hd.pair (hp.pair (af.pair ag))).before
  refine ⟨Union.Node.cost.program,?_⟩
  obtain ⟨u,hu,fu⟩ := sf.cap
  obtain ⟨v,hv,gv⟩ := sg.cap
  let c i := d i + p i + u i + v i
  let w i : Union.Node := ⟨c i,d i,p i,f i,g i,(by unfold c; omega),(by unfold c; omega),
    fun z => Nat.le_trans (fu i z) (Nat.pow_le_pow_right (by decide) (by unfold c; omega)),
    fun z => Nat.le_trans (gv i z) (Nat.pow_le_pow_right (by decide) (by unfold c; omega))⟩
  exact (Work.rebase (Union.Node.cost.pull w) (((pd.add pp).add hu).add hv)).realized

end MSSC
