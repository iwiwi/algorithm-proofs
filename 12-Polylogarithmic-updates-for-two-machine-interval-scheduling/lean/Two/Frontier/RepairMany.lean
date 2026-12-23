module
public import Two.Frontier.Damage

@[expose] public section

variable {δ : Nat}
namespace Two.Machine
open Keys Cell

variable {I : Type} {D : Context I} {p : I → Int} {d s t : I → Keys}
  {m : I → Nat} {f g : I → Int → Int}

/-- Both directions of a monotone periodic map at the same grade. -/
structure Fibre (δ : Nat) (D : Context I) (p : I → Int) (f : I → Int → Int) where
  forward : Query δ D f
  back : Query δ D (fun i => lower (p i) (f i))
  ok : ∀ i, Circle (p i) (f i)

def Fibre.upper (a : Fibre δ D p f) :
    Query δ D (fun i => adj (p i) (f i)) :=
  fun k _ w => ((a.back k (w.add (Word.int _ 1))).sub (Word.int _ 1)).eq
    (by intro i; simp [lower])

def Fibre.contains (a : Fibre δ D p f) (h : Period δ D p) (u : SetRead δ D s)
    (hs : ∀ i, Inside (p i) (s i)) (c : ∀ i, Circle (p i) (f i)) {x : I → Int}
    (w : Word δ D x) : Test δ D (fun i => x i ∈ transmit (p i) (f i) (s i)) :=
  (Fast.isNil (preEntryDirect h u hs c a.forward a.back w)).neg.iff (fun _ => Keys.nonempty ..)

def Fibre.atCtx {J : Type} {E : Context J} {e : J → I} (a : Fibre δ D p f)
    (k : Access E D e) : Fibre δ E (fun j => p (e j)) (fun j => f (e j)) :=
  ⟨fun r => a.forward (k.comp r),fun r => a.back (k.comp r),fun _ => a.ok _⟩

/-- Save a bound for all iterations of an enumeration. -/
def Word.forStream {x : I → Int} {l : I → List Int} (w : Word δ D x)
    (k : ∀ {E : Context I}, Access E D id → Word δ E x → Stream δ E m l (numbers I)) :
    Stream δ D m l (numbers I) :=
  let r := k (Access.plus D _) ⟨Fast.last _ _,w.small⟩
  ⟨(w.read.weaken r.read.pos).bind r.read,r.size⟩

def Word.forWord {x y : I → Int} (w : Word δ D x)
    (k : ∀ {E : Context I}, Access E D id → Word δ E x → Word δ E y) :
    Word δ D y :=
  w.bind (Nat.le_refl _) (fun z => k (Access.plus D _) z)

def Batch.dirty (h : Period δ D p) (u : SetRead δ D t)
    (ht : ∀ i, Inside (p i) (t i)) (hd : ∀ i, Inside (p i) (d i))
    (cf : ∀ i, Circle (p i) (f i)) (cg : ∀ i, Circle (p i) (g i))
    (q : Fibre δ D p f) (q' : Fibre δ D p g)
    (a : Batch δ D m d) (b : Batch δ D m (fun i => (t i).diff (s i)))
    (cost : Budget D m (fun i => visits (p i) (d i) (t i) (f i) (g i))) :
    Batch δ D m (fun i => Two.dirty (p i) (d i) (s i) (t i) (f i) (g i)) := by
  let body := fun i w => newly (p i) w (t i) (f i) (g i)
  let items := fun i => (d i).list.flatMap (fun w => (body i w).list)
  apply (a.union (b.transmit h q'.forward)).union
  have out : Stream δ D m items (numbers I) := by
    apply (a.list h hd).flat (fun i w => (body i w).size+1) cost
    · exact fun _ _ _ => Nat.le_succ _
    intro J E e k w mem r
    have z := (h.atCtx k).word (fun _ => hd _) (x:=w) mem r
    apply (q.back k z).forStream
    intro E₁ e₁ x
    apply ((q.upper k z).atCtx e₁).forStream
    intro E₂ e₂ y
    have u₂ := (k.comp e₁).comp e₂
    apply (q'.forward u₂ (x.atCtx e₂)).forStream
    intro E₃ e₃ lo
    apply ((lo.sub (Word.int _ 1)).max ((q'.forward u₂ y).atCtx e₃)).forStream
    intro E₄ e₄ hi
    have path := e₃.comp e₄
    have good := fun j => outputs_span (h.pos (e j)) (ht _)
      (lower_len (h.pos _) (cf _) (w j)) (cg _)
    apply enumerate (lo.atCtx e₄) hi good
    intro K F v l m wm _
    have a := path.comp l
    have p := u₂.comp a
    have t := q'.back p wm
    have y' := (Stored.atCtx u p).ceil (h.read.atCtx p) ((x.atCtx (e₂.comp a)).max t)
    apply y'.forWord
    intro G b v'
    refine ((v'.le (y.atCtx (a.comp b))).word (q'.forward (p.comp b) v')
      ((hi.atCtx (l.comp b)).add (Word.int _ 1))).eq ?_
    intro i
    exact (outputs_next (h.pos _) (ht _) (lower_len (h.pos _) (cf _) _) (cg _) _).symm
  have sm : Batch δ D m (fun i => released (p i) (d i) (t i) (f i) (g i)) := by
    refine ⟨items,out,by simp [released,items,body],?_⟩
    intro J E e k z hz
    have lo := q.back k (Word.int _ 0)
    have hi := q.upper k (h.read.atCtx k)
    have w (j : J) : g (e j) (lower (p (e j)) (f (e j)) 0) ≤ z j ∧
        z j ≤ g (e j) (adj (p (e j)) (f (e j)) (p (e j))) := by
      obtain ⟨w,m,u⟩ := List.mem_flatMap.mp ((mem_of ..).mp (hz j))
      obtain ⟨x,_,a,b⟩ := (mem_newly (h.pos _) (ht _) (cf _) _).mp u
      have y := hd _ _ m
      rw [← b]
      exact ⟨(cg _).mono ((lower_le (h.pos _) (cf _) ..).mpr (by omega)),
        (cg _).mono ((adj_le (h.pos _) (cf _) ..).mpr (by omega))⟩
    exact (q'.forward k lo).small.inside (q'.forward k hi).small (fun j => (w j).1) (fun j => (w j).2)
  exact sm.image _ (fun k _ w => w.mod (h.read.atCtx k))

def sampleMany (h : Period δ D p) (v : SetRead δ D t)
    (hs : ∀ i, Inside (p i) (s i)) (ht : ∀ i, Inside (p i) (t i))
    (cf : ∀ i, Circle (p i) (f i)) (cg : ∀ i, Circle (p i) (g i))
    (sub : ∀ i x, x ∈ s i → x ∈ t i)
    (e : ∀ i, Alters (p i) (s i) (d i) (f i) (g i))
    (old : Fast δ D (fun i => sample (p i) (s i) (f i))) (q' : Fibre δ D p g)
    (a : Batch δ D m (fun i => Two.dirty (p i) (d i) (s i) (t i) (f i) (g i))) :
    Work δ D m (fun i => sample (p i) (t i) (g i)) := by
  let entries' := fun (i : I) (k : Keys) (u : Int → Int) =>
    (transmit (p i) u k).entries (fun y => num (pre (p i) k u y))
  apply a.patchWork (old:=fun i => entries' i (s i) (f i))
    (new:=fun i => entries' i (t i) (g i)) (old.weaken a.pos)
  · intro i x a
    exact (e i).sample (h.pos i) (hs i) (ht i) (cf i) (cg i) (sub i) a
  · intro J E e k y _ wy
    exact preEntryDirect (h.atCtx k) (Stored.atCtx v k) (fun _ => ht _) (fun _ => cg _)
      (q'.atCtx k).forward (q'.atCtx k).back wy

def Batch.gain (h : Period δ D p) (u : SetRead δ D s) (v : SetRead δ D t)
    (hs : ∀ i, Inside (p i) (s i)) (ht : ∀ i, Inside (p i) (t i))
    (cf : ∀ i, Circle (p i) (f i)) (cg : ∀ i, Circle (p i) (g i))
    (sub : ∀ i x, x ∈ s i → x ∈ t i)
    (e : ∀ i, Alters (p i) (s i) (d i) (f i) (g i))
    (q : Fibre δ D p f) (q' : Fibre δ D p g)
    (a : Batch δ D m (fun i => Two.dirty (p i) (d i) (s i) (t i) (f i) (g i))) :
    Batch δ D m (fun i => Two.gain (p i) (s i) (t i) (f i) (g i)) := by
  apply a.select
  · intro i x m
    have k := (mem_diff ..).mp m
    exact Classical.byContradiction (fun n =>
      k.2 (((e i).outside (h.pos _) (hs _) (ht _) (cf _) (cg _) (sub i) n).mpr k.1))
  · intro J E b k y _ z
    have s := (q.atCtx k).contains (h.atCtx k) (Stored.atCtx u k) (fun _ => hs _)
      (fun _ => cf _) z
    have t := (q'.atCtx k).contains (h.atCtx k) (Stored.atCtx v k) (fun _ => ht _)
      (fun _ => cg _) z
    exact (t.and s.neg).iff (by simp [Two.gain])

end Two.Machine
