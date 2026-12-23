module

public import Diameter.GreedyScan

@[expose] public section

namespace Diameter.Cluster

variable {D F : Type} {P : Ports D} {xs ys zs rest : List (Row D F)}
  {x y : Row D F} {k : Nat} {d o : D} {ds : List D} {t s : Owners D F}

def alive (P : Ports D) (t : Owners D F) (x : Row D F) : Meter Bool :=
  match x.rim with
  | [] => ⟨false,1⟩
  | d::_ =>
    let r := Owners.see P t d
    ⟨r.out.isSome,r.work+1⟩

def collect (P : Ports D) (t : Owners D F) : List (Row D F) → Meter (List (Row D F))
  | [] => ⟨[],1⟩
  | x::xs =>
    let a := alive P t x
    let r := collect P t xs
    ⟨if a.out then x::r.out else r.out,a.work+r.work+1⟩

theorem collect_spec (p : Proper P k) (t : Owners D F) (xs : List (Row D F)) :
    (collect P t xs).out = xs.filter (fun x => (alive P t x).out) ∧
    (collect P t xs).work ≤ 1+xs.length*(k+3) := by
  induction xs with
  | nil => exact ⟨rfl,by simp [collect]⟩
  | cons x xs ih =>
    have cost : (alive P t x).work ≤ k+2 := by
      unfold alive
      split
      · simp
      next d _ _ =>
        have := t.key_cost (p.size d)
        simp only [Owners.see]; omega
    simp only [collect,List.filter_cons,ih.1,List.length_cons,Nat.succ_mul xs.length]
    exact ⟨trivial,by omega⟩

theorem kept (p : Proper P k) (good : Allowed P xs)
    (e : xs.Perm (ys++rest)) (stored : Stored P t rest) :
    (collect P t xs).out.Perm rest := by
  let keep x := (alive P t x).out
  have uniq := (e.flatMap_right Row.rim).nodup_iff.mp good.2.1
  have gap := (List.nodup_append.mp (show (darts ys ++ darts rest).Nodup by
    rw [←darts_append]; exact uniq)).2.2
  have drop : ys.filter keep = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x m
    unfold keep alive
    cases h : x.rim with
    | nil => simp
    | cons d ds =>
      have left : d ∈ darts ys := mem_darts.mpr ⟨x,m,by rw [h]; exact .head _⟩
      cases eq : (Owners.see P t d).out with
      | none => simp [eq]
      | some z =>
        have dz := (stored d z).mp eq
        exact (gap _ left _ (mem_darts.mpr ⟨_,dz⟩) rfl).elim
  have save : rest.filter keep = rest := by
    apply List.filter_eq_self.mpr
    intro x m
    have pos := good.2.2.1 x (e.mem_iff.mpr (List.mem_append_right _ m))
    unfold keep alive
    cases h : x.rim with
    | nil => contradiction
    | cons d ds =>
      have eq := (stored d x).mpr ⟨m,by rw [h]; exact .head _⟩
      simp [eq]
  have r := e.filter keep
  rw [List.filter_append,drop,save,List.nil_append] at r
  rw [(collect_spec p t xs).1]
  exact r

variable [DecidableEq D]

def round (P : Ports D) (xs : List (Row D F)) : Meter (List (Row D F)) :=
  let t := index P xs
  let r := scan P (proposals xs) t.out
  let y := collect P r.out.2 xs
  ⟨r.out.1++y.out,t.work+r.work+y.work+5*xs.length+(darts xs).length+r.out.1.length+1⟩

theorem round_spec (p : Proper P k) (good : Allowed P xs) :
    Pass P xs (round P xs).out ∧
      (round P xs).work ≤ 4+xs.length*(11*k+42) := by
  have it := index_stored p good.2.1
  let r := scan P (proposals xs) (index P xs).out
  obtain ⟨pair,cost⟩ := scan_ok p good it (sources good.2.1)
  obtain ⟨used,rest,e,b,h,no⟩ := pair.parts
  let ys := (collect P r.out.2 xs).out
  have q : ys.Perm rest := kept p good e h
  constructor
  · refine ⟨used,r.out.1,ys,e.trans (q.symm.append_left used),rfl,b,?_⟩
    intro d m
    obtain ⟨x,hm,e'⟩ := List.mem_filterMap.mp m
    have dx := (proposal_mem e').1
    have hr := q.mem_iff.mp hm
    have hx := e.mem_iff.mpr (List.mem_append_right _ hr)
    have no' := no d (List.mem_filterMap.mpr ⟨_,hx,e'⟩) (mem_darts.mpr ⟨_,hr,dx⟩)
    exact fun m' => no' ((q.flatMap_right _).mem_iff.mp m')
  have a := (collect_spec p r.out.2 xs).2
  have c := index_cost p good.1
  have d := darts_bound good.1
  have f := e.length_eq
  rw [List.length_append,b.len] at f
  have g := Nat.mul_le_mul_right (7*k+22)
    (show (proposals xs).length ≤ xs.length from List.length_filterMap_le _ _)
  change r.work ≤ _ at cost
  change _ = 2*r.out.1.length + _ at f
  change _ + r.work + (collect P r.out.2 xs).work + _ + _ + r.out.1.length + _ ≤ _
  rw [show 11*k+42 = (3*k+8)+(7*k+22)+(k+3)+9 by omega]
  rw [Nat.mul_add xs.length _ 9]
  rw [Nat.mul_add xs.length _ (k+3),Nat.mul_add xs.length _ (7*k+22)]
  omega

end Diameter.Cluster
