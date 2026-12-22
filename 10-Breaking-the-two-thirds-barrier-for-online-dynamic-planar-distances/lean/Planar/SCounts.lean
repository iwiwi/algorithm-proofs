module
public import Planar.SAllot
public import Planar.QIncidence

@[expose] public section

namespace Planar.SCPU
open Cell QCircuit QPiece Credit
open scoped Classical

def coupled (x y : Nat) := (x+y)^2 + x
theorem coupled_inj {x y v w} (e : coupled x y = coupled v w) : x = v ∧ y = w := by
  have s (a b c d) (h : a+b < c+d) : coupled a b < coupled c d := by
    have u := Nat.pow_le_pow_left h 2
    rw [Nat.pow_two (a+b+1),Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,←Nat.pow_two] at u
    unfold coupled;omega
  have t : x+y = v+w :=
    Nat.le_antisymm (Nat.le_of_not_gt fun h => Nat.ne_of_lt (s _ _ _ _ h) e.symm)
      (Nat.le_of_not_gt fun h => Nat.ne_of_lt (s _ _ _ _ h) e)
  rw [coupled,coupled,t] at e
  omega

namespace Atlas
variable {p : Piece} (a : Atlas p)
noncomputable def ports : Dict {x // p.active x} :=
  ⟨fun x => a.v x.val,fun _ _ e => Subtype.ext (a.inj _ _ e),
    a.marks.attachWith p.active (fun _ => (a.active _).mp),
    fun x => (List.mem_attachWith _ _).mpr ((a.active _).mpr x.property),by
      apply Dict.distinct_map (f:=fun x => id x.val)
      rw [List.attachWith_map_val,List.map_id]
      exact a.unique⟩

theorem ports_seq :
    seq (fun x => nat (a.ports.key x)) a.ports.xs = seq (fun x => nat (a.v x)) a.marks := by
  rw [←seq_map nat a.ports.key,←seq_map nat a.v]
  exact congrArg (seq nat) (List.attachWith_map_val (p:=p.active) (f:=a.v)
    (fun _ => (a.active _).mp))

end Atlas

namespace Deck
variable (d : Deck)
abbrev Row := d.C.Occurrence
abbrev atV (x : d.Row) := d.C.image x
def identifier (x : d.Row) := coupled (d.tag x.1) (d.b.a.v (d.atV x))

theorem id_inj : ∀ x y : d.Row, d.identifier x = d.identifier y → x = y := by
  rintro ⟨i,x⟩ ⟨j,y⟩ e
  obtain ⟨u,v⟩ := coupled_inj e
  obtain rfl : i = j := d.inj _ _ u
  exact congrArg (Sigma.mk i) (Subtype.ext ((d.C.atChild i).unique _ _ (d.b.a.inj _ _ v)))

noncomputable def strand (i : d.C.I) : List d.Row :=
  ((d.a i).ports.xs).map (Sigma.mk i)

noncomputable def stratum (i : d.C.I) :=
  (d.a i).ports.index

theorem strand_eq : d.strand = Index.portion d.stratum := by
  funext i
  simp only [Index.portion,strand,stratum,Dict.order]

noncomputable def rows : Dict d.Row :=
  ⟨d.identifier,d.id_inj,d.children.flatMap d.strand,by
    intro x
    rw [d.strand_eq]
    exact (Index.pieces d.stratum _).mpr (d.perm.mem_iff.mpr (d.C.idx.all _)),by
    rw [d.strand_eq]
    exact Index.whole _ _ (d.perm.nodup_iff.mpr d.C.idx.unique)⟩

theorem dimension : d.rows.size = d.C.dimension := d.rows.card d.C.positions

theorem costs : d.children.length+total (fun i => (d.strand i).length) d.children =
    d.C.len+d.C.dimension := by
  rw [d.perm.length_eq,d.C.idx.length,←RTrace.flatten_len,←d.dimension]
  rfl

def binary (x : d.Row) := pair (nat (d.tag x.1)) (nat (d.b.a.v (d.atV x)))

noncomputable def bundle := pair (seq (fun x => nat (d.rows.key x)) d.rows.xs)
  (d.rows.record d.binary)

theorem key_at (i : d.C.I) (x : {x // (d.C.child i).active x}) :
    d.rows.key ⟨i,x⟩ = coupled (d.tag i) ((d.a i).ports.key x) :=
  congrArg (coupled (d.tag i)) (d.names i x.val).symm

noncomputable def place (x : d.V) (v : d.plain x) : d.Row :=
  let j := d.loc x
  let y := (d.hit x).choose
  let h := (d.hit x).choose_spec
  let w := (d.C.all_visible (Division.noneShown d.b.p) j y).mp (h.symm ▸ v)
  ⟨j,y,w.resolve_right (fun t => t)⟩

theorem place_eq (x : d.V) (v : d.plain x) : d.atV (d.place x v) = x := (d.hit x).choose_spec
theorem place_key (x : d.V) (v : d.plain x) :
    d.rows.key (d.place x v) = coupled (d.tag (d.loc x)) (d.b.a.v x) :=
  congrArg (fun z => coupled (d.tag (d.loc x)) (d.b.a.v z)) (d.place_eq x v)

end Deck
end Planar.SCPU
