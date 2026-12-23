module
public import Two.Frontier.Tandem

@[expose] public section

variable {δ : Nat}
namespace Two.Machine
open Keys

variable {I : Type} {D : Context I} {m n : I → Nat} {P : I → Int}
  {s : I → Change Keys} {k l : I → Keys} {f g : I → Change (Int → Int)}

/-- Two sampled images with a shared potential. The first supplies some
of the old output labels needed to repair the second. -/
structure JointRead (δ : Nat) (D : Context I) (m : I → Nat) (P : I → Int) (s : I → Change Keys)
    (f g : I → Change (Int → Int)) (k l : I → Keys) (n : I → Nat) where
  per : Period δ D P
  keys : Register δ D m P s
  base : Bidirectional δ D P f
  high : Bidirectional δ D P g
  localChange : ∀ i, (s i).Joint (P i) (f i) (g i) (k i) (l i) (n i)
  small : Batch δ D m k
  large : Batch δ D m (fun i => (s i).fresh (P i) (f i)) → Batch δ D m l

def JointRead.repair (z : JointRead δ D m P s f g k l n)
    (cost : Budget D m (fun i => (s i).ticket (P i) (f i) (g i) (n i))) :
    Batch δ D m l ×' Budget D m (fun i => (s i).price (P i) (g i) (l i)) := by
  have h (i : I) := ((z.localChange i).ticket (z.per.pos i)).1
  exact ⟨z.large (z.keys.gain z.per z.base z.small (fun _ => (z.localChange _).one)
    (cost.smaller fun i => Nat.le_trans (Nat.le_add_right ..) (h i))),
    cost.smaller fun i => Nat.le_trans (Nat.le_add_left ..) (h i)⟩

def JointRead.supply (z : JointRead δ D m P s f g k l n) :
    Supply δ D m P (fun i => Parcel.paired (P i) (f i).src (g i).src (s i).src)
      (fun i => Parcel.paired (P i) (f i).dst (g i).dst (s i).dst) n := by
  refine ⟨fun i => (z.localChange i).covers (z.per.pos i),?_⟩
  intro cost
  obtain ⟨d,e⟩ := z.repair cost
  exact ⟨_,z.keys.gain z.per z.high d (fun _ => (z.localChange _).two) e,
    fun _ _ a b => (mem_diff ..).mpr ⟨a,b⟩,fun _ _ u => ((mem_diff ..).mp u).1⟩

def JointRead.sample (z : JointRead δ D m P s f g k l n)
    (cost : Budget D m (fun i => (s i).ticket (P i) (f i) (g i) (n i)))
    (old : Fast δ D (fun i => Two.sheet (P i) (s i).src (g i).src)) :
    Work δ D m (fun i => Two.sheet (P i) (s i).dst (g i).dst) := by
  obtain ⟨d,e⟩ := z.repair cost
  exact z.keys.sample z.per z.high d (fun _ => (z.localChange _).two) e old

end Two.Machine
