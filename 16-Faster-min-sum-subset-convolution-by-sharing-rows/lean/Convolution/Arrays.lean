module

public import Convolution.Compile
public import Convolution.Direct

@[expose] public section
set_option autoImplicit false
-- Keep dependent lets unchanged during elaborator cleanup.
set_option cleanup.letToHave false

/-! Convert the two flat input arrays and materialize the flat output.
No operation for indexing by an unknown table is assumed at the boundary. -/

namespace MSSC

variable {A I : Type} [Model A] {n d b : I → Nat} {x : I → A} {f : I → Table}

def Param.decode (hd : Param n x d)
    (hf : Fast n x (fun i => encode (d i) (f i))) (hs : ShortTable n f)
    (off : ∀ i a, a.length ≠ d i → f i a = 0) :
    Work n x f (fun i => 2^d i) := by
  let l i := MSSC.cube (d i)
  let v i := encode (d i) (f i)
  let entries i := (l i).map (fun a => (a,f i a))
  have hc := hd.fast.cube hd.poly
  have hz : Work n x entries (fun i => 2^d i) := by
    have w : Within n (fun i => (l i).length + 1) (fun i => 2^d i) :=
      hc.count.add ((Poly.const 1).within _)
    exact ((hc.code.both (hf.work _)).thenDo ((Work.zip l v).budget w)).change
      fun _ => zip_entries _ _
  have sq := ShortRows.cube hd.poly
  have se : ShortRows n entries :=
    ShortRows.image (xs := l) (f := fun i a => (a,f i a))
      (Small.pair sq ((hs.pull Sigma.fst).read (fun p : AtList l => p.2.val)))
  have he : Batch n x entries (fun i => 2^d i) :=
    ⟨hz,by simp only [entries,List.length_map]; exact hc.count⟩
  apply (he.scatterPair se (hd.pow2.small)).1.change
  intro i
  funext a
  dsimp only [entries, l]
  rw [tabulate (nodup_cube (d i))]
  simp only [mem_cube]
  split
  · rfl
  · exact (off _ _ ‹_›).symm

def Param.write (hd : Param n x d) (hf : Fast n x f) :
    Work n x (fun i => encode (d i) (f i)) (fun i => 2^d i) := by
  let l i := MSSC.cube (d i)
  have ha := (ShortRows.cube hd.poly).arg x
  exact ((hd.fast.cube hd.poly).map (f := f) ((hf.member l).get ha)).code

/-- All explicitly supplied, correctly sized arrays are included. -/
theorem represent_array (l : List Mask) (a : List Int) (b : Nat)
    (hl : l.Nodup) (ha : a.length = l.length) (hb : ∀ v ∈ a, Int.natAbs v < 2^b) :
    ∃ f : Table, l.map f = a ∧ (∀ k, (f k).natAbs < 2^b) ∧ (∀ k, k ∉ l → f k = 0) := by
  induction l generalizing a with
  | nil =>
    have := List.eq_nil_of_length_eq_zero ha
    subst a
    exact ⟨fun _ => 0,rfl,fun _ => Nat.pow_pos (by decide),fun _ _ => rfl⟩
  | cons s l ih =>
    cases a with
    | nil => simp at ha
    | cons v a =>
      obtain ⟨hs,hl⟩ := List.nodup_cons.mp hl
      obtain ⟨f,he,hg,hz⟩ := ih a hl (Nat.succ.inj ha) fun u hu => hb _ (List.mem_cons_of_mem v hu)
      let g := fun k => if k=s then v else f k
      refine ⟨g,?_,?_,?_⟩
      · have h : l.map g = l.map f := by
          apply List.map_congr_left
          intro k hk
          exact ite_eq_right (by intro e; exact hs (e ▸ hk))
        rw [List.map_cons,h,he]; simp [g]
      · intro k; unfold g; split
        · exact hb v (by simp)
        · exact hg _
      · intro k h
        simp only [List.mem_cons,not_or] at h
        exact (ite_eq_right h.1).trans (hz _ h.2)

namespace Input

theorem covers (n b : Nat) (a c : List Int) (ha : a.length=2^n) (hc : c.length=2^n)
    (h₁ : ∀ v ∈ a, Int.natAbs v < 2^b) (h₂ : ∀ v ∈ c, Int.natAbs v < 2^b) :
    ∃ x : Input, x.n = n ∧ x.b = b ∧ x.memory =
      .pair (.num n) (.pair (.num b) (.pair (.store (a.map Datum.signed)) (.store (c.map Datum.signed)))) := by
  obtain ⟨f,hf,sf,zf⟩ := represent_array (cube n) a b (nodup_cube _)
    (ha.trans (length_cube _).symm) h₁
  obtain ⟨g,hg,sg,zg⟩ := represent_array (cube n) c b (nodup_cube _)
    (hc.trans (length_cube _).symm) h₂
  refine ⟨⟨n,b,f,g,sf,sg,fun k e => zf k (mt mem_cube.mp e),fun k e => zg k (mt mem_cube.mp e)⟩,
    rfl,rfl,?_⟩
  rw [← hf,← hg]
  rfl


theorem stored (x : Input) : fits x.raw x.memory :=
  fits_pair (fits_nat.mpr rfl) (fits_pair (fits_nat.mpr rfl)
    (fits_pair ⟨_,rfl,Linked.map_int _⟩ ⟨_,rfl,Linked.map_int _⟩))

def read :
    Work Input.size Input.raw Input.data (fun x => 2^x.n) := by
  have h := Fast.id (n := Input.size) Input.raw
  have hn : Param Input.size Input.raw Input.n := ⟨h.fst,given.N.poly⟩
  have hf := hn.decode (f := Input.f) h.snd.snd.fst given.F.short Input.offF
  have hg := hn.decode (f := Input.g) h.snd.snd.snd given.G.short Input.offG
  exact (h.fst.work _).both ((h.snd.fst.work _).both (hf.both hg))

def refined : Work Input.size Input.data (fun x => encode x.n x.solve) (fun x => rate x.n) := by
  apply solve_work.save
  have hn : Param Input.size (fun x => (x.data,x.solve)) Input.n :=
    ⟨given.N.fast.attach _,given.N.poly⟩
  exact (hn.write (Fast.id _).snd).weaken fun _ => cube_le_rate _

/-- For small dimensions, generate and scan all submasks. -/
def arrays : Work Input.size Input.raw (fun x => encode x.n x.solve) (fun x => rate x.n) := by
  apply (read.weaken (b := fun x => rate x.n) (fun _ => cube_le_rate _)).thenDo
  apply (given.N.known.le (.nat _ 16)).branch
  · apply (direct.pull Subtype.val).budget
    apply Poly.within
    apply (Poly.const (3^16)).mono
    exact fun x => Nat.pow_le_pow_right (by decide) (of_decide_eq_true x.property)
  · exact refined.pull Subtype.val

theorem io_bound : Within Input.size Input.ioCost (fun x => rate x.n) :=
  (Within.by_le (fun x : Input => cube_le_rate x.n)).factor
    (((Poly.base _).add (.const 2)).pow 3)

end Input
end MSSC
