module

public import RangeLIS.Memory

@[expose] public section

/-!
Compiling the source language to word operations and reading the input stream.
-/

/-! Canonical integer keys implement exact structural comparisons. -/

namespace RangeLIS.RAM
open Store Trie

variable {w cap : Nat} {s t : Store} {a b h k : Handle} {x y z : V}

theorem preserve_extend (room : Room w cap s.size) (ha : Handle.Fits cap s.size a)
    (hb : Handle.Fits cap s.size b) (missing : index w s a b = none) :
    Preserves w cap s (extend w s a b) := by
  intro x r link
  induction link with
  | num e => exact .num e
  | @pair x y c d i _ _ eq l r =>
    apply Ref.pair l r
    rw [index_extend room ha hb]
    split
    · obtain ⟨rfl,rfl⟩ := ‹a = c ∧ b = d›
      rw [missing] at eq
      contradiction
    · exact eq

theorem intern_correct (v : Links w cap s) (room : Room w cap s.size)
    (p : Ref w cap s x a) (q : Ref w cap s y b) (eq : intern w s a b = (t,h)) :
    Links w cap t ∧ Preserves w cap s t ∧ t.memo = s.memo ∧ t.size ≤ s.size+1 ∧
      Ref w cap t (.pair x y) h := by
  unfold intern at eq
  cases e : index w s a b with
  | none =>
    rw [e] at eq
    cases eq
    have ha := p.fits v
    have hb := q.fits v
    have inc := preserve_extend room ha hb e
    refine ⟨v.extend room ha hb,inc,rfl,Nat.le_refl _,.pair (inc _ _ p) (inc _ _ q) ?_⟩
    rw [index_extend room ha hb,ite_eq_left ⟨rfl,rfl⟩]
  | some i =>
    rw [e] at eq
    cases eq
    exact ⟨v,.refl _,rfl,Nat.le_succ _,.pair p q e⟩

theorem Ref.eq_key (p : Ref w cap s x a) (q : Ref w cap s y b) (v : Links w cap s) :
    a.key = b.key ↔ x = y := by
  constructor
  · intro e
    obtain rfl := Handle.key_eq e
    exact p.decode v q
  · intro e
    subst y
    rw [p.unique q]

theorem Ref.num_le (p : Ref w cap s x a) : x.read ≤ cap := by
  cases p with
  | num => exact ‹_›
  | pair => exact Nat.zero_le _

theorem primitive_correct (p : Ref w cap s x a) (v : Links w cap s)
    (one : 1 ≤ cap) (o : Op) :
    Ref w cap s (o.apply cap x) (primitive w cap s o a) := by
  obtain ⟨l,r⟩ := p.deref v
  cases o with
  | id => exact p
  | lit => exact .num (Nat.min_le_right ..)
  | left => exact l
  | right => exact r
  | isPair =>
    cases p
    · exact .num (Nat.zero_le _)
    · exact .num one
  | eq =>
    simp only [primitive,Op.apply,l.eq_key r v,V.same_iff]
    exact .num (by split <;> omega)
  | add | sub | mul | div | lt | max =>
    have h := l.num_le
    have k := r.num_le
    simp only [primitive,Op.apply,l.number,r.number]
    apply Ref.num
    all_goals first | exact Nat.le_trans (Nat.div_le_self _ _) h | exact Nat.max_le.mpr ⟨h,k⟩ | omega | (split <;> omega)

end RangeLIS.RAM

/-! Exact correspondence in both directions between the completed-call
map and its implementation using the code number and input handle. -/

namespace RangeLIS.RAM
open Store Trie

structure Agrees (w cap : Nat) (L : List Code) (s : Store) (m : Cache) : Prop where
  ok : Links w cap s
  sound : ∀ g, InBook L g → ∀ a b, fetch w s (symbol L g) a = some b →
    ∃ x y, Ref w cap s x a ∧ Ref w cap s y b ∧ m (g,x) = some y
  complete : ∀ g, InBook L g → ∀ x y, m (g,x) = some y →
    ∃ a b, Ref w cap s x a ∧ Ref w cap s y b ∧ fetch w s (symbol L g) a = some b

variable {w cap i : Nat} {L : List Code} {s t : Store} {m m' : Cache}
  {x y : V} {a b : Handle} {g : Code}

theorem Agrees.init (w cap : Nat) (L : List Code) : Agrees w cap L Store.init blank := by
  exact ⟨.empty ..,by simp [fetch,Store.init],by simp [blank]⟩

theorem Agrees.extend (v : Agrees w cap L s m) (k : Links w cap t)
    (inc : Preserves w cap s t) (e : t.memo = s.memo) : Agrees w cap L t m := by
  refine ⟨k,?_,?_⟩
  · intro g h a b r
    rw [fetch,e] at r
    obtain ⟨x,y,p,q,z⟩ := v.sound g h a b r
    exact ⟨x,y,inc _ _ p,inc _ _ q,z⟩
  · intro g h x y r
    obtain ⟨a,b,p,q,z⟩ := v.complete g h x y r
    exact ⟨a,b,inc _ _ p,inc _ _ q,by rw [fetch,e]; exact z⟩

theorem Agrees.hit (v : Agrees w cap L s m) (h : InBook L g)
    (p : Ref w cap s x a) (e : m (g,x) = some y) :
    ∃ b, Ref w cap s y b ∧ fetch w s (symbol L g) a = some b := by
  obtain ⟨a',b,u,q,z⟩ := v.complete g h x y e
  rw [←p.unique u] at z
  exact ⟨b,q,z⟩

theorem Agrees.miss (v : Agrees w cap L s m) (h : InBook L g)
    (p : Ref w cap s x a) (e : m (g,x) = none) : fetch w s (symbol L g) a = none := by
  cases val : fetch w s (symbol L g) a with
  | none => rfl
  | some b =>
    obtain ⟨u,z,q,_,eq⟩ := v.sound g h _ _ val
    obtain rfl := p.decode v.ok q
    rw [e] at eq
    contradiction

theorem preserve_save (w cap : Nat) (s : Store) (i : Nat) (a b : Handle) :
    Preserves w cap s (save w s i a b) := by
  intro x c p
  induction p with
  | num le => exact .num le
  | pair _ _ e p q => exact .pair p q e

theorem Agrees.updated (v : Agrees w cap L s m) (room : Room w cap s.size)
    (names : L.length ≤ 2^w) (h : InBook L g) (p : Ref w cap s x a) (q : Ref w cap s y b)
    (up : Updated m (g,x) y m') :
    Agrees w cap L (save w s (symbol L g) a b) m' := by
  have valid : Links w cap (save w s (symbol L g) a b) :=
    ⟨v.ok.fields,v.ok.refs⟩
  have inc := preserve_save w cap s (symbol L g) a b
  have rule := read2_write2 (w := w) s.memo (symbol L g) a.key
  have l := Nat.lt_of_lt_of_le h.lt names
  have k := (p.fits v.ok).key_bound room
  refine ⟨valid,?_,?_⟩
  · intro f hf c d eq
    simp only [fetch,save,rule _ _ _ l k] at eq
    split at eq
    · rename_i hit
      obtain rfl := h.distinct hf hit.1
      obtain rfl := Handle.key_eq hit.2
      obtain rfl := Option.some.inj eq
      exact ⟨x,y,inc _ _ p,inc _ _ q,up.1⟩
    · rename_i miss
      obtain ⟨u,z,u',z',old⟩ := v.sound _ hf _ _ eq
      refine ⟨u,z,inc _ _ u',inc _ _ z',?_⟩
      have ne : (f,u) ≠ (g,x) := by
        rintro ⟨⟩
        exact miss ⟨rfl,congrArg Handle.key (p.unique u')⟩
      rwa [up.2 _ ne]
  · intro f hf u z eq
    by_cases hit : (f,u) = (g,x)
    · cases hit
      rw [up.1] at eq
      obtain rfl := Option.some.inj eq
      exact ⟨_,_,inc _ _ p,inc _ _ q,by simp only [fetch,save,rule _ _ _ l k,and_self,ite_true]⟩
    · rw [up.2 _ hit] at eq
      obtain ⟨c,d,u',z',old⟩ := v.complete _ hf _ _ eq
      refine ⟨c,d,inc _ _ u',inc _ _ z',?_⟩
      simp only [fetch,save,rule _ _ _ l k]
      rw [ite_eq_right]
      · exact old
      intro both
      exact hit (Prod.ext (h.distinct hf both.1).symm ((p.eq_key u' v.ok).mp both.2).symm)

end RangeLIS.RAM

/-!
Compile every source node to word instructions. The static body number
is a literal. A cache miss stores the result only after the entire call
returns. The only recursive control instruction is again.
-/

namespace RangeLIS.CPU
open RAM RAM.Store Expr

def queryMemo (id : Nat) := bind (val id) (probe .r1)

def storeMemo (id : Nat) :=
  bind (two .add (slot 0) (val 1)) (bind (slot 3) (bind (val id)
    (bind (record .r1) (slot 4))))

def memoized (id : Nat) (body : Expr) :=
  bind (queryMemo id) (test (slot 0) (two .sub (slot 0) (val 1))
    (bind (bind (slot 1) body) (storeMemo id)))

def combine (p q : Expr) :=
  bind p (bind (bind (slot 1) q) (bind (slot 1) pairCode))

def lower (L : List Code) : Code → Expr
  | .op o => primitiveCode o
  | .seq p q => bind (lower L p) (lower L q)
  | .fork p q => combine (lower L p) (lower L q)
  | .test p q r => test (bind (lower L p) (number 0)) (lower L q) (lower L r)
  | .fn g => scope (memoized (symbol L g) (lower L g)) .again
  | .again => .again

def bodyOf (L : List Code) (p : Code) := memoized (symbol L p) (lower L p)

def entry (L : List Code) (p : Code) := scope (bodyOf L p) (lower L p)

structure Config (w cap : Nat) (L : List Code) : Prop where
  four : 4 ≤ w
  positive : 1 ≤ cap
  prod : cap*cap < 2^w
  names : L.length ≤ 2^w
  literals : ∀ o, InBook L (.op o) → litBound w o

variable {w i j k v x y z : Nat} {R : Radix} {S T : Store} {s t : State} {a b : Handle}
  {l : List Nat} {f p : Expr} {F P G : Code} {L : List Code}

theorem query_memo (hp : 4 ≤ w) (im : Image w R S s) (hi : i < 2^w)
    (ha : a.key < 2^w) (f : Expr) (l : List Nat) :
    Pay w f (queryMemo i) (a.key::l) s (mval w S i a.key) s (tick R.depth+2) := by
  obtain ⟨_,_,_,_,memo⟩ := im.both
  have h := probe_run hp hi ha im.geom memo.tree f l
  rw [memo.read _ _ hi ha] at h
  exact ((Pay.val hi).bind h).weaken (by omega)

theorem memo_hit (hp : 4 ≤ w) (im : Image w R S s) (hi : i < 2^w)
    (ha : a.key < 2^w) (hb : b.key < 2^w) (e : fetch w S i a = some b)
    (f p : Expr) (l : List Nat) :
    Pay w f (memoized i p) (a.key::l) s b.key s (tick R.depth+8) := by
  have h := query_memo hp im hi ha f l
  rw [mval_fetch,e] at h
  have v := Pay.slot (w := w) (l := (b.key+1)::a.key::l) (s := s) (f := f) 0
  have d := v.two (Pay.val (Nat.lt_trans (by decide : 1 < 2) (words hp).1)) .sub hb
  exact h.bind (v.yes (Nat.succ_ne_zero b.key) d)

theorem store_memo (hp : 4 ≤ w) (im : Image w R T t) (hi : i < 2^w)
    (ha : a.key < 2^w) (hb : b.key+1 < 2^w) (space : t.b.size+(2*R.depth+1) < 2^w)
    (f : Expr) (l : List Nat) :
    Pay w f (storeMemo i) (b.key::0::a.key::l) t b.key
      (edited R.depth t .r1 i a.key (b.key+1)) (tick R.depth+10) := by
  let l₀ := b.key::0::a.key::l
  let l₁ := (b.key+1)::l₀
  let l₂ := a.key::l₁
  let l₃ := i::l₂
  have next := (Pay.slot (l := l₀) (f := f) (s := t) 0).two
    (.val (by omega : 1 < 2^w)) .add hb
  have a' := Pay.slot (l := l₁) (f := f) (s := t) (w := w) 3
  obtain ⟨_,_,_,_,memo⟩ := im.both
  have save := record_run hp hi ha im.geom memo.tree memo.inside space (b.key+1) f l₀
  have last := Pay.slot (w := w) (l := (edited R.depth t .r1 i a.key (b.key+1)).reg .r1::l₃)
    (s := edited R.depth t .r1 i a.key (b.key+1)) (f := f) 4
  exact (next.bind (a'.bind ((Pay.val hi).bind (save.bind last)))).weaken (by omega)

theorem memo_miss (hp : 4 ≤ w) (im : Image w R S s) (done : Image w R T t) (hi : i < 2^w)
    (ha : a.key < 2^w) (hb : b.key+1 < 2^w) (e : fetch w S i a = none)
    (space : t.b.size+(2*R.depth+1) < 2^w)
    (call : Pay w f p (a.key::0::a.key::l) s b.key t j) :
    Pay w f (memoized i p) (a.key::l) s b.key
      (edited R.depth t .r1 i a.key (b.key+1)) (j+3*tick R.depth) := by
  have h := query_memo hp im hi ha f l
  rw [mval_fetch,e] at h
  have v := Pay.slot (w := w) (l := 0::a.key::l) (s := s) (f := f)
  have fin := store_memo hp done hi ha hb space f l
  exact (h.bind ((v 0).no (((v 1).bind call).bind fin))).weaken (by unfold tick; omega)

theorem transfer (g : Calls F P G)
    (h : Pay w (bodyOf L G) (bodyOf L G) l s x t i) :
    Pay w (bodyOf L F) (lower L P) l s x t (i+2) := by
  cases g with
  | enter => exact h.again.scope
  | «repeat» => exact h.again.weaken (Nat.le_succ _)

end RangeLIS.CPU

/-! Both arrays are append-only and grow by at most one record per
instruction. This also bounds scratch space for any one independent
activation. -/

namespace RangeLIS.CPU

variable {w i j x y : Nat} {s t u : State} {f p : Expr} {l : List Nat}

def Grows (s t : State) (i : Nat) :=
  s.a.size ≤ t.a.size ∧ s.b.size ≤ t.b.size ∧
    t.a.size + t.b.size + t.out.length ≤ s.a.size + s.b.size + s.out.length + i ∧
    t.out.length ≥ s.out.length

theorem Grows.chain (a : Grows s t i) (b : Grows t u j) : Grows s u (i+j+1) := by
  unfold Grows at *; omega

theorem Grows.more (a : Grows s t i) : Grows s t (i+1) := by unfold Grows at *; omega

theorem Grows.b (a : Grows s t i) : t.b.size ≤ s.b.size+i := by unfold Grows at *; omega

theorem Grows.refl (s : State) : Grows s s i := by unfold Grows; omega

theorem unary_grows {o : Unary} (d : Grows s t i) (e : unary t x o = (u,y)) :
    Grows s u (i+1) := by
  cases o <;> cases e <;> simp only [Grows,State.set,List.length_cons] at * <;> omega

theorem binary_grows {o : Binary} {v : State} {z : Nat} (a : Grows s t i) (b : Grows t u j)
    (e : binary u x y o = (v,z)) : Grows s v (i+j+1) := by
  cases o with
  | alloc bank =>
    cases bank <;> cases e <;> simp only [Grows,Board.add,Pool.push] at * <;> omega
  | configure =>
    cases e
    simp only [Grows,Board.setup] at *
    split <;> try simp only
    all_goals omega
  | _ => cases e; exact a.chain b

theorem Runs.grows (h : Runs w f p l s x t i) : Grows s t i := by
  induction h with
  | val | slot | get | width => exact .refl _
  | take => unfold Grows; simp
  | one _ e a => exact unary_grows a e
  | two _ _ e _ a b => exact binary_grows a b e
  | bind _ _ a b | yes _ _ _ a b | no _ _ a b => exact a.chain b
  | scope _ a | again _ a => exact a.more

theorem Pay.usage (h : Pay w f p l s x t i) : t.b.size ≤ s.b.size+i := by
  obtain ⟨_,r,q⟩ := h
  have := r.grows.b
  omega

/-- A generous constant covers both paths to be read, the path to be
written, the remaining instructions and the surrounding control flow. -/
def gas (w i : Nat) := i * (8*tick w)

theorem gas_add (w i j : Nat) : gas w (i+j) = gas w i + gas w j := Nat.add_mul ..

theorem gas_step (w i : Nat) : gas w (i+1) = gas w i + 8*tick w := Nat.succ_mul ..

theorem tick_low (w : Nat) : 2*w+100 ≤ tick w := by unfold tick; omega

theorem extra_cap (e : extra t = extra s) : t.reg .r2 = s.reg .r2 := congrArg Prod.fst e

end RangeLIS.CPU

/-!
Direct simulation. The mathematical cache and the typed store only
serve as invariants. Execution takes place on words and consecutive
addresses using the instructions of WordRam.
-/

namespace RangeLIS.CPU
open RAM RAM.Store

variable {w cap i : Nat} {L : List Code} {f p : Code} {x y : V} {a : Handle}
  {R : Radix} {S : Store} {s : State} {m m' : Cache}

theorem translate (h : Run cap f p x m y m' i) (cfg : Config w cap L)
    (hf : InBook L f) (hp : InBook L p) (v : Agrees w cap L S m)
    (room : Room w cap (S.size+i)) (arg : Ref w cap S x a)
    (im : Image w R S s) (ce : s.reg .r2 = cap) (space : s.b.size+gas R.depth i < 2^w)
    (l : List Nat) :
    ∃ b T t, Agrees w cap L T m' ∧ Preserves w cap S T ∧ Ref w cap T y b ∧
      T.size ≤ S.size+i ∧ Image w R T t ∧ extra t = extra s ∧
      Pay w (bodyOf L f) (lower L p) (a.key::l) s b.key t (gas R.depth i) := by
  have price := tick_low R.depth
  induction h generalizing a S s l with
  | @op f o x m =>
    have valid := primitive_correct arg v.ok cfg.positive o
    have r := primitive_run cfg.four im v.ok (room.more (Nat.le_succ _)) (arg.fits v.ok)
      ce cfg.prod o (cfg.literals o hp) (bodyOf L f) l
    exact ⟨_,S,s,v,.refl _,valid,Nat.le_succ _,im,rfl,r.weaken (by rw [gas,Nat.one_mul]; omega)⟩
  | seq _ _ left right =>
    rw [gas_step,gas_add] at space ⊢
    obtain ⟨b,T,t,vt,it,refb,le,j,e,r⟩ := left hf hp.seq.1 v (room.more (by omega))
      arg im ce (by omega) l
    have := r.usage
    obtain ⟨c,U,u,vu,iu,refc,le',k,e',r'⟩ := right hf hp.seq.2 vt (room.more (by omega))
      refb j ((extra_cap e).trans ce) (by omega) (a.key::l)
    refine ⟨_,_,_,vu,it.trans iu,refc,by omega,k,e'.trans e,?_⟩
    rw [lower]
    exact (r.bind r').weaken (by omega)
  | @fork F _ _ _ _ _ _ _ _ _ _ _ _ left right =>
    rw [gas_step,gas_add] at space ⊢
    obtain ⟨b,T,t,vt,it,refb,le,j,e,r⟩ := left hf hp.fork.1 v (room.more (by omega))
      arg im ce (by omega) l
    have := r.usage
    obtain ⟨c,U,u,vu,iu,refc,le',k,e',r'⟩ := right hf hp.fork.2 vt (room.more (by omega))
      (it _ _ arg) j ((extra_cap e).trans ce) (by omega) (b.key::a.key::l)
    have := r'.usage
    obtain ⟨V,d,eq⟩ : ∃ V d, intern w U b c = (V,d) := ⟨_,_,rfl⟩
    have b' := iu _ _ refb
    obtain ⟨Z,img,ez,put⟩ := pair_run cfg.four k vu.ok (room.more (by omega))
      (b'.fits vu.ok) (refc.fits vu.ok) (by omega) eq (b.key::a.key::l) (bodyOf L F)
    obtain ⟨ok,more,me,lv,res⟩ := intern_correct vu.ok (room.more (by omega)) b' refc eq
    have step := (Pay.slot (l := b.key::a.key::l) 1).bind r'
    have pair := (Pay.slot (l := c.key::b.key::a.key::l) 1).bind put
    refine ⟨_,_,_,vu.extend ok more me,(it.trans iu).trans more,res,by omega,img,ez.trans (e'.trans e),?_⟩
    rw [lower]
    exact (r.bind (step.bind pair)).weaken (by omega)
  | @yes F _ _ _ _ _ _ _ _ _ _ _ _ nz _ first branch =>
    rw [gas_step,gas_add] at space ⊢
    obtain ⟨b,T,t,vt,it,refb,le,j,e,r⟩ := first hf hp.test.1 v (room.more (by omega))
      arg im ce (by omega) l
    have := r.usage
    have read := number_run (l := b.key::a.key::l) (i := 0) cfg.four
      ((refb.fits vt.ok).key_bound (room.more (by omega))) rfl t (bodyOf L F)
    obtain ⟨c,U,u,vu,iu,refc,le',k,e',r'⟩ := branch hf hp.test.2.1 vt (room.more (by omega))
      (it _ _ arg) j ((extra_cap e).trans ce) (by omega) l
    refine ⟨_,_,_,vu,it.trans iu,refc,by omega,k,e'.trans e,?_⟩
    rw [lower]
    exact ((r.bind read).yes (by rwa [refb.number]) r').weaken (by omega)
  | @no F _ _ _ _ _ _ _ _ _ _ _ _ eq _ first branch =>
    rw [gas_step,gas_add] at space ⊢
    obtain ⟨b,T,t,vt,it,refb,le,j,e,r⟩ := first hf hp.test.1 v (room.more (by omega))
      arg im ce (by omega) l
    have := r.usage
    have read := number_run (l := b.key::a.key::l) (i := 0) cfg.four
      ((refb.fits vt.ok).key_bound (room.more (by omega))) rfl t (bodyOf L F)
    obtain ⟨c,U,u,vu,iu,refc,le',k,e',r'⟩ := branch hf hp.test.2.2 vt (room.more (by omega))
      (it _ _ arg) j ((extra_cap e).trans ce) (by omega) l
    refine ⟨_,_,_,vu,it.trans iu,refc,by omega,k,e'.trans e,?_⟩
    rw [lower]
    exact ((r.bind (read.out (refb.number.trans eq))).no r').weaken (by omega)
  | @hit f p g m x y call e =>
    have hg := hp.call hf call
    obtain ⟨b,q,mem⟩ := v.hit hg arg e
    have small := room.more (Nat.le_succ _)
    have hit := memo_hit cfg.four im (Nat.lt_of_lt_of_le hg.lt cfg.names)
      ((arg.fits v.ok).key_bound small) ((q.fits v.ok).key_bound small)
      mem (bodyOf L g) (lower L g) l
    exact ⟨_,_,_,v,.refl _,q,Nat.le_succ _,im,rfl,(transfer call hit).weaken
      (by rw [gas,Nat.one_mul]; omega)⟩
  | @miss f p g x m y m' m'' i call e _ up ih =>
    rw [gas_step] at space ⊢
    have hg := hp.call hf call
    obtain ⟨b,T,t,h,inc,q,st,j,ez,r⟩ := ih hg hg v (room.more (by omega)) arg im ce
      (by omega) (0::a.key::l)
    have := r.usage
    have changed := h.updated (room.more (by omega)) cfg.names hg (inc _ _ arg) q up
    have keep := preserve_save w cap T (symbol L g) a b
    have address := (arg.fits v.ok).key_bound (room.more (by omega))
    have id := Nat.lt_of_lt_of_le hg.lt cfg.names
    have run := memo_miss cfg.four im j id address (key_fit (q.fits h.ok) (room.more (by omega)))
      (v.miss hg arg e) (by omega) r
    refine ⟨_,_,_,changed,inc.trans keep,keep _ _ q,by change T.size ≤ _; omega,
      j.save id address b (by omega),ez,?_⟩
    exact (transfer call run).weaken (by omega)

end RangeLIS.CPU

/-! Read raw words from the input. The rules account for interning
each internal node of a linked input, including the list spine. -/

namespace RangeLIS.CPU
open RAM RAM.Store

def readWord := numeric .take
def joinWords (u v : Expr) := Expr.bind u (.bind v (.bind (.slot 1) pairCode))

def Receive (w cap : Nat) (f p : Expr) (l B : List Nat) (x : V) (d : Nat) :=
  ∀ ⦃S s L m R ρ⦄, Config w cap L → Agrees w cap L S m → Image w ρ S s →
    s.tape = B++R → Room w cap (S.size+d) → s.b.size+gas ρ.depth d < 2^w →
    ∃ T t a, Agrees w cap L T m ∧ Preserves w cap S T ∧ Ref w cap T x a ∧
      T.size ≤ S.size+d ∧ Image w ρ T t ∧ extra t = extra {s with tape := R} ∧
      Pay w f p l s a.key t (gas ρ.depth d)

variable {w cap i j n : Nat} {s t : State} {f p q u : Expr} {l B C R : List Nat}
  {x y : V}

theorem extra_tape (a : extra t = extra {s with tape := R}) : t.tape = R := by
  simp [extra] at a
  exact a.2.2.2.1

theorem extra_tail {S : List Nat} (a : extra t = extra {s with tape := R}) :
    extra {t with tape := S} = extra {s with tape := S} := by
  simp [extra] at a ⊢
  exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.2⟩

theorem gas_mono (w : Nat) (h : i ≤ j) : gas w i ≤ gas w j := Nat.mul_le_mul_right _ h

theorem Receive.literal (a : n ≤ cap)
    (h : ∀ s, Pay w f p l s (Handle.num n).key s 5) : Receive w cap f p l [] (.num n) 1 := by
  intro S s L m R ρ cfg v img inp room space
  have := tick_low ρ.depth
  refine ⟨S,s,_,v,.refl _,.num a,Nat.le_succ _,img,?_,
    (h s).weaken (by rw [gas,Nat.one_mul]; omega)⟩
  rw [List.nil_append] at inp
  rw [←inp]

theorem receive_zero (w cap : Nat) (f : Expr) (l : List Nat) :
    Receive w cap f (.val 0) l [] (.num 0) 1 :=
  Receive.literal (n := 0) (Nat.zero_le _) fun _ => Pay.zero.weaken (by decide)

theorem receive_word (w : Nat) (a : n ≤ cap) (f : Expr) (l : List Nat) :
    Receive w cap f readWord l [n] (.num n) 1 := by
  intro S s L m R ρ cfg v img inp room space
  have := tick_low ρ.depth
  unfold Room at room
  have a₀ := Pay.take (s := s) (f := f) (l := l) (x := n) (xs := R) inp (by omega : n < 2^w)
  have h : Pay w f readWord l s (Handle.num n).key {s with tape := R} 3 :=
    (Pay.val (words cfg.four).1).two a₀ .mul (show 2*n < 2^w by omega)
  exact ⟨S,_,_,v,.refl _,.num a,Nat.le_succ _,img.move (t := {s with tape := R}) rfl rfl rfl rfl,rfl,
    h.weaken (by rw [gas,Nat.one_mul]; omega)⟩

theorem Receive.join (a : Receive w cap f p l B x i)
    (b : ∀ u, Receive w cap f q (u::l) C y j) :
    Receive w cap f (joinWords p q) l (B++C) (.pair x y) (i+j+1) := by
  intro S s L m R ρ cfg v img inp room space
  rw [List.append_assoc] at inp
  rw [gas_step,gas_add] at space ⊢
  have := tick_low ρ.depth
  obtain ⟨T,t,u,h,k,r,sz,z,e,left⟩ := a cfg v img inp (room.more (by omega)) (by omega)
  have := left.usage
  obtain ⟨U,o,g,c,d,j',szu,q',e',right⟩ :=
    b u.key cfg h z (extra_tape e) (room.more (by omega)) (by omega)
  have := right.usage
  obtain ⟨V,h',eq⟩ : ∃ V h', intern w U u g = (V,h') := ⟨_,_,rfl⟩
  have r' := d _ _ r
  obtain ⟨t',updated,same,step⟩ := pair_run cfg.four q' c.ok (room.more (by omega))
    (r'.fits c.ok) (j'.fits c.ok) (by omega) eq (u.key::l) f
  obtain ⟨ok,more,me,lv,res⟩ := intern_correct c.ok (room.more (by omega)) r' j' eq
  have final := (Pay.slot (l := g.key::u.key::l) 1).bind step
  exact ⟨V,t',_,c.extend ok more me,(k.trans d).trans more,res,by omega,updated,
    same.trans (e'.trans (extra_tail e)),(left.bind (right.bind final)).weaken (by omega)⟩

theorem Receive.wrap {l' : List Nat} {f' : Expr} (a : Receive w cap f p l B x i)
    (glue : ∀ {s t z k}, Pay w f p l s z t k →
      Pay w f' q l' s z t (k+20)) :
    Receive w cap f' q l' B x (i+1) := by
  intro S s L m R ρ cfg v img inp room space
  rw [gas_step] at space ⊢
  have := tick_low ρ.depth
  obtain ⟨T,t,u,ok,keep,r,sz,z,e,h⟩ := a cfg v img inp (room.more (by omega)) (by omega)
  exact ⟨T,t,u,ok,keep,r,by omega,z,e,(glue h).weaken (by omega)⟩

end RangeLIS.CPU
