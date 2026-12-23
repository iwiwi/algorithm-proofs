module
public import Two.Frontier.MirrorStep

@[expose] public section
namespace Two.Machine
open Keys Cell

variable {δ : Nat} {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {P y : I → Int} {s d t : I → Keys} {m : I → Nat} {f g : I → Int → Int}

def Work.save {a b : I → Cell} (h : Work δ D m a) (γ : Nat)
    (k : ∀ {E : Context I}, Access E D id → Fast γ E a → Work δ E m b) : Work δ D m b :=
  h.bind (k (Access.plus D a) (Fast.last D a))

/-- A finite key stream can be materialized once and shared by all
subsequent passes. Its length stays charged to the current bill. -/
def Batch.save {x : I → Keys} {f : I → Cell} (v : Batch δ D m x) (γ : Nat)
    (cont : ∀ {E : Context I}, Access E D id → Batch γ E m x → Work δ E m f) :
    Work δ D m f := by
  obtain ⟨xs,r,g,short⟩ := v
  apply r.read.save γ
  intro E e y
  exact cont e ⟨xs,⟨y.weaken r.read.pos,r.size.atCtx e⟩,g,fun k => short (e.comp k)⟩

def Word.negative (x : Word δ D y) : Word δ D (fun i => -y i) :=
  ((Word.int D 0).sub x).eq (by simp)

/-- Read the stored first preimage at an attained key, in the
fundamental period. The evaluation bound on f is used only for size. -/
def storedPre (p : Period δ D P) (h : ∀ i, Inside (P i) (s i))
    (c : ∀ i, Circle (P i) (f i)) (len : Short D (fun i => f i 0))
    (a : Fast δ D (fun i => sample (P i) (s i) (f i))) (z : Word δ D y)
    (u : ∀ i, y i ∈ Keys.transmit (P i) (f i) (s i)) :
    Word δ D (fun i => pre (P i) (s i) (f i) (y i)) := by
  have v : Stored δ D (fun i => Keys.transmit (P i) (f i) (s i))
      (fun i x => num (pre (P i) (s i) (f i) x)) := a
  have b := z.small.sub len
  refine ⟨v.value z u,(b.sub p.read.small).inside (b.add p.read.small) ?_ ?_⟩
  all_goals
    intro i
    have := (c i).range (p.pos i) (pre (P i) (s i) (f i) (y i))
    have := forward_pre (p.pos i) (h i) (c i) (u i)
    omega

def Batch.relevant (q : Batch δ D m d)
    (a : Fast δ D (fun i => sample (P i) (s i) (f i))) :
    Batch δ D m (fun i => joined (Keys.transmit (P i) (f i) (s i)) (d i)) := by
  have v : Stored δ D (fun i => Keys.transmit (P i) (f i) (s i))
      (fun i x => num (pre (P i) (s i) (f i) x)) := a
  apply q.select (fun _ _ h => ((mem_joined ..).mp h).2)
  intro J E e k y u w
  exact ((v.atCtx k).member w).iff (fun i => by simp [u i])

/-- Write each key after interchanging the coordinates. All repeated
writes of a key store the same value. The first pass only erases. -/
def Batch.swapPairs {old new : I → Int → Cell} (q : Batch δ D m d) (keep : Bool)
    (p : Period δ D P) (h : ∀ i, Inside (P i) (s i))
    (c : ∀ i, Circle (P i) (f i)) (len : Short D (fun i => f i 0))
    (a : Fast δ D (fun i => sample (P i) (s i) (f i)))
    (base : Work δ D m (fun i => dict (old i)))
    (outside : ∀ i x, x ∉ (d i).image (inversion (P i) (s i) (f i)) → old i x = new i x)
    (sub : ∀ i x, x ∈ d i → x ∈ Keys.transmit (P i) (f i) (s i))
    (yes : ∀ i x, x ∈ d i →
      let v := inversion (P i) (s i) (f i) x
      new i v = if keep then pair (num (v + pre (P i) (s i) (f i) x - x)) nil else nil) :
    Work δ D m (fun i => dict (new i)) := by
  obtain ⟨l,r,u,b⟩ := q
  let fn := fun i => inversion (P i) (s i) (f i)
  let acc := fun i (xs : List Int) => dict (patch (old i) (new i) (xs.map (fn i)))
  have k : Work δ D m (fun i => acc i (l i)) := by
    apply r.fold (acc:=acc) base
    have path := Access.item D l (numbers I) acc
    have m : ∀ j : Item l, j.x ∈ d j.i := fun j => (u _ _).mp j.mem
    have z : Word δ (foldEnv D l (numbers I) acc) Item.x :=
      ⟨foldEnv.item ..,b path m⟩
    have w := storedPre (p.atCtx path) (fun _ => h _) (fun _ => c _) (len.atCtx path)
      (a.atCtx path) z (fun j => sub _ _ (m j))
    have store : Fast δ (foldEnv D l (numbers I) acc)
        (fun j => dict (patch (old j.i) (new j.i) (j.l.map (fn j.i)))) := foldEnv.value ..
    apply Fast.freeze w.read
    intro F g t
    have x : Word δ F (fun j => pre (P j.i) (s j.i) (f j.i) j.x) :=
      ⟨t.raiseTo _ (Nat.zero_le _),w.small.atCtx g⟩
    have v := x.negative.mod (p.read.atCtx (path.comp g))
    have val : Fast δ F (fun j => new j.i (fn j.i j.x)) := by
      cases e : keep
      · exact (Fast.nil F).eq (fun i => by dsimp only [fn]; rw [yes _ _ (m i),e]; rfl)
      exact (((v.add x).sub (z.atCtx g)).read.both (Fast.nil F)).eq
        (fun i => by dsimp only [fn]; rw [yes _ _ (m i),e]; rfl)
    exact (Fast.set (store.atCtx g) v val).eq (by
      intro i; simp only [acc,List.map_append,List.map_cons,List.map_nil]
      exact congrArg dict (patch_add _ _ _ (fn i.i i.x)))
  apply k.eq
  intro i
  unfold acc
  congr 1
  funext z
  unfold patch
  split
  · rfl
  next h => exact outside i z (by simpa [fn,u] using h)

end Two.Machine
