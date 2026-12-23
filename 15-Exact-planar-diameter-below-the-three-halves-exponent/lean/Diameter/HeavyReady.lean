module

public import Diameter.HeavyLabels

@[expose] public section

namespace Diameter.Cuts.Frame.Heavy

open Window Envelope Names Minima Planar.Credit Planar.QCircuit

variable {X U : Type} {b m n H : Nat} {c : Cuts b m} {d : Cuts b n} {q : Heavy X U c d}
  {f : X → Fin b → Int} {w : U → Fin b → Int} {S : Shared} {r : SheetRows}

abbrev ranks (q : Heavy X U c d) (z : Fin q.P.bins) := q.P.bin q.targets.size z

structure Extremes (q : Heavy X U c d) (f : X → Fin b → Int) (js : List Nat) : Prop where
  charge : total (moved (q.vals f) (q.targets.get (Plan.endpoints js).1)
    (q.targets.get (Plan.endpoints js).2)) q.gaps.short < q.scale.barrier
  small : total (moved (q.vals f) (q.targets.get (Plan.endpoints js).1)
    (q.targets.get (Plan.endpoints js).2)) q.gaps.near < q.scale.inner
  left : ∀ i ∈ js, Ordered (q.vals f) q.I (q.targets.get (Plan.endpoints js).1) (q.targets.get i)
  right : ∀ i ∈ js, Ordered (q.vals f) q.I (q.targets.get i) (q.targets.get (Plan.endpoints js).2)

variable (g : q.Good f w)
include g

theorem Good.ends {z : Fin q.P.bins} (ne : q.ranks z ≠ []) :
    q.Extremes f (q.ranks z) := by
  obtain ⟨lo,hi,ord⟩ := Plan.extremes (List.pairwise_lt_range.sublist (q.P.bin_sub _ _)) ne
  obtain ⟨_,lh⟩ := Plan.bin_mem.mp lo
  obtain ⟨bound,uh⟩ := Plan.bin_mem.mp hi
  have b := g.order _ _ (ord _ lo).2 bound
  have loc : ∀ t ∈ q.gaps.near, Inside q.I t :=
    fun t ht => g.cut.part.inside t (g.cut.sub ht)
  have out := bin_mono (b:=q.scale.cap) (J:=q.scale.barrier) b g.cut.part.inside
  have inn := bin_mono (b:=q.scale.innerCap) (J:=q.scale.inner) b loc
  have eq := congrArg Fin.val (lh.trans uh.symm)
  rw [g.home,g.home] at eq
  refine ⟨changes_lt b g.cut.part.inside (g.smooth _) (g.smooth _) g.barrier ?_,
    changes_lt b loc (g.nested _) (g.nested _) g.inner ?_,?_,?_⟩
  · unfold ranks;omega
  · unfold ranks;omega
  · exact fun _ h => g.order _ _ (ord _ h).1 (Plan.bin_mem.mp h).1
  exact fun _ h => g.order _ _ (ord _ h).2 bound

omit g in
theorem matching {j k : Nat} (a : q.K (q.position j) = q.K (q.position k))
    (b : q.numberAt j = q.numberAt k) :
    ∃ δ, ∀ i, (q.K (q.position j)).In i →
      (q.subquery j).weight i = (q.subquery k).weight i + δ := by
  have e : q.block (q.position j) = q.block (q.position k) := by
    have hit (y) : q.block (q.K y).lo = q.block y := q.cuts.normal _ _
    rw [←hit (q.position j),a,hit]
  refine ⟨0,fun i _ => ?_⟩
  change (q.fine (q.block (q.position j))).value (q.numberAt j) (i-(q.K (q.position j)).lo) =
    (q.fine (q.block (q.position k))).value (q.numberAt k) (i-(q.K (q.position k)).lo) + 0
  rw [a,b,e,Int.add_zero]

theorem Good.shift {js : List Nat} (e : q.Extremes f js) {j k : Nat}
    (aj : q.P.Active j) (ak : q.P.Active k)
    (id : q.P.assigned js j = q.P.assigned js k) {i : Nat} (m : i ∈ js) :
    let t := (Plan.endpoints js).1
    q.P.norm j i = q.P.norm k i + (q.P.norm j t - q.P.norm k t) := by
  rw [g.mark,g.mark] at id
  exact Window.shared_shift g.cut.part (e.left _ m) (e.right _ m) e.charge
    (Nat.mod_lt j g.pos) (Nat.mod_lt k g.pos) (g.cut.tiny _) (g.cut.tiny _)
    (q.cuts.withinAt ..) (q.cuts.withinAt ..) (fun _ h => g.cut.disjoint _ (g.cut.sub h)) (q.cuts.separate ..)
    (matching (q:=q) (j:=j) (k:=k)) id ((g.cell aj).minimum _) ((g.cell aj).minimum _)
    ((g.cell ak).minimum _) ((g.cell ak).minimum _)

theorem Good.complete (a : Points c q.index f q.targets S r H) (s : Small w H) :
    q.P.Complete S r (complement c q.index f q.targets) (price q.scale) := by
  constructor
  intro z
  rw [a.size]
  constructor
  · intro _ _
    change 40+64*q.gaps.short.length+64*q.gaps.near.length+32*q.gaps.long.length ≤ price q.scale
    have := g.cut.small;have := g.cut.close;have := g.cut.few;unfold price;omega
  · intro k _ ne
    have e := g.ends ne
    rw [g.mark]
    exact Nat.lt_of_lt_of_le (number_lt e.charge e.small (Nat.mod_lt k g.pos) _ _)
      (Nat.add_le_add_right (Nat.add_le_add_left g.cut.few _) _)
  · intro k v
    apply a.usable _ (fun _ => q.cuts.strictAt q.index (q.position k)) _
      (fun i => (g.cell v).minimum (q.targets.get i))
    · rw [a.size];exact q.P.bin_sub ..
    intro x h
    exact s.pattern (g.fine.ok _) (g.live v).2 _ (q.cuts.coordinates q.index (q.position k) h).1
  intro j k u v id x mx y my
  have e := g.ends (List.ne_nil_of_mem mx)
  have := g.shift e u v id mx
  have := g.shift e u v id my
  dsimp only at *
  omega

end Diameter.Cuts.Frame.Heavy
