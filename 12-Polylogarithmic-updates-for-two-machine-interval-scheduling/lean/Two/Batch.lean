module

public import Two.Enumerate

@[expose] public section

variable {δ : Nat}

namespace Two.Machine

open Cell

variable {I J : Type} {D : Context I} {E : Context J} {g : J → I}
  {m n : I → Nat} {s t : I → Keys} {v : I → Int → Cell} {x p : I → Int}

/-- A stream presenting a finite set, with repetitions allowed. -/
def Batch (δ : Nat) (D : Context I) (m : I → Nat) (s : I → Keys) :=
  Σ' xs : I → List Int, Stream δ D m xs (numbers I) ×'
    (∀ i z, z ∈ xs i ↔ z ∈ s i) ∧
    (∀ {J : Type} {E : Context J} {g : J → I}, Access E D g →
      ∀ {y : J → Int}, (∀ j, y j ∈ s (g j)) → Short E y)

theorem Batch.size (h : Batch δ D m s) : Budget D m (fun i => (s i).size) := by
  obtain ⟨_,r,e,_⟩ := h
  exact r.size.smaller fun i => Keys.card_cover (fun z hz => (e i z).mpr hz)

theorem Batch.pos (h : Batch δ D m s) : ∀ i, 1 ≤ m i := by
  obtain ⟨_,r,_⟩ := h
  exact r.read.pos

theorem Batch.short (h : Batch δ D m s) (k : ∀ i, x i ∈ s i) : Short D x := by
  obtain ⟨_,_,_,sh⟩ := h
  exact sh (Access.refl D) k

def Batch.atCtx (h : Batch δ D m s) (e : Access E D g) :
    Batch δ E (fun j => m (g j)) (fun j => s (g j)) := by
  obtain ⟨l,r,b,c⟩ := h
  exact ⟨_,r.atCtx e,fun _ => b _,fun a => c (e.comp a)⟩

def Batch.adjust (h : Batch δ D m s) (e : Budget D n m) : Batch δ D n s := by
  obtain ⟨l,r,b,c⟩ := h
  exact ⟨_,r.adjust e,b,c⟩

def Batch.raiseTo (h : Batch δ D m s) (j : Nat) (le : δ ≤ j := by decide) :
    Batch j D m s := by
  obtain ⟨l,r,b,c⟩ := h
  exact ⟨_,⟨r.read.raiseTo j le,r.size⟩,b,c⟩

def Batch.one (a : Word δ D x) : Batch δ D (fun _ => 1) (fun i => Keys.one (x i)) := by
  refine ⟨fun i => [x i],⟨a.read.both (Fast.nil _),Budget.self ..⟩,by simp,?_⟩
  intro J E g e y h
  have eq : y = fun j => x (g j) := funext fun j => (Keys.mem_one ..).mp (h j)
  rw [eq]
  exact a.small.atCtx e

def Batch.empty (D : Context I) : Batch δ D (fun _ => 1) (fun _ => Keys.empty) := by
  refine ⟨_,Stream.nil D (numbers I) (fun _ => by decide),by simp,?_⟩
  intro J E g e y h
  exact ⟨1,fun j => (Keys.not_mem _ (h j)).elim⟩

def Batch.bounded {l r : I → Int} (lo : Short D l) (hi : Short D r)
    (b : ∀ i, Span (s i) (l i) (r i))
    (a : Stream δ D m (fun i => (s i).list) (numbers I)) : Batch δ D m s :=
  ⟨_,a,fun _ _ => Iff.rfl,fun e _ h => (lo.atCtx e).inside (hi.atCtx e)
    (fun j => ((b _).inside _ (h j)).1) (fun j => ((b _).inside _ (h j)).2)⟩

def Stored.batch (h : Stored δ D s v) (wp : Word δ D p) (hp : ∀ i, 0 < p i)
    (sp : ∀ i, Keys.Inside (p i) (s i)) : Batch δ D (fun i => (s i).size + 1) s := by
  have e : ∀ i, Span (s i) 0 (p i-1) := fun i =>
    ⟨by have := hp i; omega,fun z h => by have := sp i z h; omega⟩
  exact Batch.bounded (Short.int D 0) (wp.sub (Word.int _ 1)).small e
    (h.scan (Word.int _ 0) (wp.sub (Word.int _ 1)) e)

theorem Short.cases {p : I → Prop} (h : ∀ i, p i ∨ ¬p i)
    (yes : Short (D.pull (@Subtype.val I p)) (fun i => x i.val))
    (no : Short (D.pull (@Subtype.val I (fun i => ¬p i))) (fun i => x i.val)) :
    Short D x := by
  obtain ⟨k,hk⟩ := yes
  obtain ⟨l,hl⟩ := no
  refine ⟨k+l,fun i => ?_⟩
  rcases h i with e|e
  · exact Nat.le_trans (hk ⟨i,e⟩) (Nat.mul_le_mul_right _ (Nat.le_add_right k l))
  · exact Nat.le_trans (hl ⟨i,e⟩) (Nat.mul_le_mul_right _ (Nat.le_add_left l k))

def Batch.union (a : Batch δ D m s) (b : Batch δ D m t) :
    Batch δ D m (fun i => (s i).union (t i)) := by
  obtain ⟨l,r,e,u⟩ := a
  obtain ⟨l',r',e',u'⟩ := b
  refine ⟨_,r.cat r',by simp [e,e'],?_⟩
  intro J E g k z hz
  apply Short.cases (p:=fun j => z j ∈ s (g j)) (fun _ => Classical.em _)
  · exact u (k.comp (Access.pull _ _)) (fun j => j.property)
  · exact u' (k.comp (Access.pull _ _)) (fun j =>
      ((Keys.mem_union ..).mp (hz j.val)).resolve_left j.property)

def Batch.image (a : Batch δ D m s) (f : I → Int → Int) (q : Query δ D f) :
    Batch δ D m (fun i => (s i).image (f i)) := by
  obtain ⟨l,r,e,u⟩ := a
  have out : Stream δ D m (fun i => (l i).map (f i)) (numbers I) := by
    apply r.map
    intro J E g k z hz w
    exact (q k ⟨w,u k (fun j => (e _ _).mp (hz j))⟩).read
  refine ⟨_,out,by simp [e],?_⟩
  intro J E g k z hz
  have ex (j : J) : ∃ y, y ∈ s (g j) ∧ f (g j) y = z j := (Keys.mem_image ..).mp (hz j)
  let y := fun j => Classical.choose (ex j)
  have mem (j : J) : y j ∈ s (g j) := (Classical.choose_spec (ex j)).1
  let data := fun j => num (y j)
  have h := k.comp (Access.plus E data)
  have w : Word δ (E.plus data) y := ⟨Fast.last _ _, u k mem⟩
  exact ((q h w).eq (fun j => (Classical.choose_spec (ex j)).2)).small

def Batch.diff (a : Batch δ D m s) (tRead : Stored δ D t v) :
    Batch δ D m (fun i => (s i).diff (t i)) := by
  obtain ⟨l,r,e,u⟩ := a
  have out : Stream δ D m (fun i => (l i).filter (fun x => decide (x ∉ t i))) (numbers I) := by
    apply r.filter (fun i x => decide (x ∉ t i))
    intro J E g k z hz w
    have x : Word δ E z := ⟨w,u k (fun j => (e _ _).mp (hz j))⟩
    exact ((tRead.atCtx k).member x).neg.iff (fun _ => by simp)
  refine ⟨_,out,by simp [e],?_⟩
  exact fun k _ h => u k fun j => ((Keys.mem_diff ..).mp (h j)).1

/-- Update a dictionary on a (possibly repeated) stream of affected keys.
The value function describes the desired final contents. -/
def patch (old new : Int → Cell) (l : List Int) (x : Int) :=
  if x ∈ l then new x else old x

theorem patch_add (old new : Int → Cell) (l : List Int) (x : Int) :
    put (patch old new l) x (new x) = patch old new (l++[x]) := by
  funext y
  by_cases e : y=x
  · simp [patch,put,e]
  · simp [patch,put,e]

def Batch.patchWork {old new : I → Int → Cell}
    (a : Batch δ D m s) (read : Work δ D m (fun i => dict (old i)))
    (outside : ∀ i x, x ∉ s i → old i x = new i x)
    (value : ∀ {J : Type} {E : Context J} {g : J → I}, Access E D g →
      ∀ {y : J → Int}, (∀ j, y j ∈ s (g j)) → Word δ E y →
        Fast δ E (fun j => new (g j) (y j))) :
    Work δ D m (fun i => dict (new i)) := by
  obtain ⟨l,r,e,u⟩ := a
  let acc := fun i xs => dict (patch (old i) (new i) xs)
  have k : Work δ D m (fun i => acc i (l i)) := by
    apply r.fold (acc:=acc)
    · exact read
    have atItem := Access.item D l (numbers I) acc
    have h : ∀ j : Item l, j.x ∈ s j.i := fun j => (e _ _).mp j.mem
    have x : Word δ (foldEnv D l (numbers I) acc) Item.x :=
      ⟨foldEnv.item ..,u atItem h⟩
    have store : Fast δ (foldEnv D l (numbers I) acc)
        (fun j => dict (patch (old j.i) (new j.i) j.l)) := foldEnv.value ..
    exact (Fast.set store x (value atItem h x)).eq fun i => by simp [acc,patch_add]
  apply k.eq
  intro i
  unfold acc
  congr 1
  funext z
  unfold patch
  split
  · rfl
  next h => exact outside i z (fun w => h ((e i z).mpr w))

def Batch.build (a : Batch δ D m s)
    (value : ∀ {J : Type} {E : Context J} {g : J → I}, Access E D g →
      ∀ {y : J → Int}, (∀ j, y j ∈ s (g j)) → Word δ E y →
        Fast δ E (fun j => v (g j) (y j))) :
    Work δ D m (fun i => (s i).table (v i)) := by
  apply a.patchWork (old:=fun _ _ => .nil) (new:=fun i => (s i).entries (v i))
    ((Fast.empty D).weaken a.pos)
  · intro i x e; simp [Keys.entries,e]
  intro J E g e y hy w
  exact ((value e hy w).both (Fast.nil _)).eq fun j => by simp [Keys.entries,hy]

def Batch.store (a : Batch δ D m s) : Work δ D m (fun i => (s i).index) :=
  a.build (v:=fun _ _ => .nil) (fun _ _ _ _ => Fast.nil _)

end Two.Machine
