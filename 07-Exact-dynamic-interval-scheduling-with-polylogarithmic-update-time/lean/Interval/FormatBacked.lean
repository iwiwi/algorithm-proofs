module

public import Interval.FormatDispatch

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Format

variable {a d : Port}

theorem dispatch_path (q : Req τ a) : Delivers (asked q) (dispatch q) := by
  cases q with
  | first x0 x1 x2 x3 => exact op_first_path x0 x1 x2 x3
  | border x0 x1 x2 x3 => exact op_border_path x0 x1 x2 x3
  | meld x0 x1 x2 x3 x4 => exact op_meld_path x0 x1 x2 x3 x4
  | clip x0 x1 x2 x3 x4 => exact op_clip_path x0 x1 x2 x3 x4
  | merge x0 x1 x2 x3 => exact op_merge_path x0 x1 x2 x3
  | dye x0 x1 x2 x3 => exact op_dye_path x0 x1 x2 x3
  | spread x0 x1 x2 x3 x4 => exact op_spread_path x0 x1 x2 x3 x4
  | mask x0 x1 x2 x3 => exact op_mask_path x0 x1 x2 x3
  | fuse x0 x1 x2 x3 => exact op_fuse_path x0 x1 x2 x3
  | slice x0 x1 x2 x3 => exact op_slice_path x0 x1 x2 x3
  | assemble x0 x1 x2 => exact op_assemble_path x0 x1 x2
  | point x0 x1 x2 x3 => exact op_point_path x0 x1 x2 x3
  | inverse x0 x1 x2 x3 x4 x5 => exact op_inverse_path x0 x1 x2 x3 x4 x5
  | suffix x0 x1 x2 x3 x4 => exact op_suffix_path x0 x1 x2 x3 x4
  | prefixPart x0 x1 x2 x3 x4 => exact op_prefixPart_path x0 x1 x2 x3 x4
  | span x0 x1 x2 x3 x4 => exact op_span_path x0 x1 x2 x3 x4
  | locate x0 x1 x2 x3 => exact op_locate_path x0 x1 x2 x3
  | earlier x0 x1 x2 x3 x4 => exact op_earlier_path x0 x1 x2 x3 x4
  | tall x0 x1 x2 => exact op_tall_path x0 x1 x2
  | observe x0 x1 x2 x3 => exact op_observe_path x0 x1 x2 x3
  | seek x0 x1 x2 x3 => exact op_seek_path x0 x1 x2 x3
  | ask x0 x1 x2 x3 x4 x5 => exact op_ask_path x0 x1 x2 x3 x4 x5
  | probe x0 x1 x2 x3 x4 => exact op_probe_path x0 x1 x2 x3 x4
  | both x0 x1 x2 x3 x4 x5 => exact op_both_path x0 x1 x2 x3 x4 x5
  | joinTest x0 x1 x2 x3 x4 => exact op_joinTest_path x0 x1 x2 x3 x4
  | changeTest x0 x1 x2 x3 x4 x5 x6 => exact op_changeTest_path x0 x1 x2 x3 x4 x5 x6
  | emit x0 x1 x2 x3 x4 x5 => exact op_emit_path x0 x1 x2 x3 x4 x5
  | send x0 x1 x2 x3 x4 => exact op_send_path x0 x1 x2 x3 x4
  | plan x0 x1 x2 => exact op_plan_path x0 x1 x2
  | compile x0 x1 x2 x3 => exact op_compile_path x0 x1 x2 x3
  | repair x0 x1 x2 x3 x4 x5 => exact op_repair_path x0 x1 x2 x3 x4 x5
  | copy x0 x1 x2 x3 => exact op_copy_path x0 x1 x2 x3
  | append x0 x1 => exact op_append_path x0 x1
  | enumerate x0 x1 x2 => exact op_enumerate_path x0 x1 x2
  | partition x0 x1 => exact op_partition_path x0 x1
  | construct x0 x1 x2 x3 x4 x5 => exact op_construct_path x0 x1 x2 x3 x4 x5
  | rejoin x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 => exact op_rejoin_path x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
  | revise x0 x1 x2 x3 x4 x5 x6 => exact op_revise_path x0 x1 x2 x3 x4 x5 x6
  | move x0 x1 x2 x3 x4 x5 x6 => exact op_move_path x0 x1 x2 x3 x4 x5 x6
  | sweep x0 x1 x2 x3 x4 => exact op_sweep_path x0 x1 x2 x3 x4
  | owns x0 x1 x2 x3 => exact op_owns_path x0 x1 x2 x3
  | collect x0 x1 x2 => exact op_collect_path x0 x1 x2
  | reframe x0 x1 x2 x3 x4 x5 => exact op_reframe_path x0 x1 x2 x3 x4 x5
  | evacuate x0 x1 x2 x3 x4 => exact op_evacuate_path x0 x1 x2 x3 x4
  | pop x0 x1 x2 x3 x4 x5 => exact op_pop_path x0 x1 x2 x3 x4 x5
  | push x0 x1 x2 x3 x4 x5 => exact op_push_path x0 x1 x2 x3 x4 x5
  | carry x0 x1 x2 x3 x4 x5 x6 => exact op_carry_path x0 x1 x2 x3 x4 x5 x6
  | lookup x0 x1 x2 => exact op_lookup_path x0 x1 x2
  | assign x0 x1 x2 x3 => exact op_assign_path x0 x1 x2 x3
  | tabulate x0 x1 => exact op_tabulate_path x0 x1
  | bisect x0 x1 => exact op_bisect_path x0 x1
  | weave x0 x1 => exact op_weave_path x0 x1
  | sort x0 x1 => exact op_sort_path x0 x1
  | map x0 => exact op_map_path x0
  | split x0 x1 => exact op_split_path x0 x1
  | select x0 x1 => exact op_select_path x0 x1
  | flatten x0 => exact op_flatten_path x0
  | concat x0 x1 => exact op_concat_path x0 x1
  | inject x0 x1 => exact op_inject_path x0 x1
  | replace x0 x1 => exact op_replace_path x0 x1
  | insert x0 x1 => exact op_insert_path x0 x1
  | retire x0 x1 => exact op_retire_path x0 x1
  | setup x0 x1 => exact op_setup_path x0 x1
  | route x0 x1 x2 x3 => exact op_route_path x0 x1 x2 x3
  | stage x0 x1 x2 x3 => exact op_stage_path x0 x1 x2 x3
  | build x0 x1 => exact op_build_path x0 x1
  | reset x0 x1 x2 => exact op_reset_path x0 x1 x2
  | refresh x0 x1 => exact op_refresh_path x0 x1
  | width x0 x1 => exact op_width_path x0 x1
  | read x0 x1 => exact op_read_path x0 x1
  | init x0 x1 => exact op_init_path x0 x1
  | edit x0 x1 x2 => exact op_edit_path x0 x1 x2
  | query x0 => exact op_query_path x0

theorem resume_path (k : Frame τ a d) (v : Payload τ a) : Delivers (loan k) (resume k v) := by
  cases k with
  | boundary x0 => exact k_boundary_path x0 v
  | balanceL x0 x1 => exact k_balanceL_path x0 x1 v
  | balanceR x0 x1 => exact k_balanceR_path x0 x1 v
  | increase x0 => exact k_increase_path x0 v
  | clipJoin x0 x1 x2 => exact k_clipJoin_path x0 x1 x2 v
  | seam x0 x1 x2 x3 => exact k_seam_path x0 x1 x2 x3 v
  | cross x0 x1 x2 x3 => exact k_cross_path x0 x1 x2 x3 v
  | trimmed x0 x1 x2 => exact k_trimmed_path x0 x1 x2 v
  | fill x0 x1 x2 x3 => exact k_fill_path x0 x1 x2 x3 v
  | dyed x0 x1 x2 x3 => exact k_dyed_path x0 x1 x2 x3 v
  | coat x0 x1 x2 => exact k_coat_path x0 x1 x2 v
  | coated x0 x1 x2 => exact k_coated_path x0 x1 x2 v
  | sampleMask x0 x1 x2 x3 => exact k_sampleMask_path x0 x1 x2 x3 v
  | selected x0 x1 x2 x3 x4 x5 => exact k_selected_path x0 x1 x2 x3 x4 x5 v
  | fuseFull x0 x1 x2 => exact k_fuseFull_path x0 x1 x2 v
  | fuseMask x0 x1 => exact k_fuseMask_path x0 x1 v
  | sliceFull x0 x1 x2 x3 => exact k_sliceFull_path x0 x1 x2 x3 v
  | sliceMask x0 x1 x2 x3 x4 => exact k_sliceMask_path x0 x1 x2 x3 x4 v
  | sliceBase x0 x1 x2 => exact k_sliceBase_path x0 x1 x2 v
  | halfL x0 x1 x2 x3 => exact k_halfL_path x0 x1 x2 x3 v
  | halfR x0 x1 x2 x3 x4 => exact k_halfR_path x0 x1 x2 x3 x4 v
  | assembledL x0 x1 x2 x3 => exact k_assembledL_path x0 x1 x2 x3 v
  | assembledR x0 x1 x2 => exact k_assembledR_path x0 x1 x2 v
  | united x0 => exact k_united_path x0 v
  | suffix x0 x1 x2 x3 => exact k_suffix_path x0 x1 x2 x3 v
  | pick x0 => exact k_pick_path x0 v
  | firstHit x0 x1 x2 => exact k_firstHit_path x0 x1 x2 v
  | isSome => exact k_isSome_path v
  | atPoint x0 x1 x2 => exact k_atPoint_path x0 x1 x2 v
  | atJob x0 => exact k_atJob_path x0 v
  | threshold x0 x1 x2 x3 => exact k_threshold_path x0 x1 x2 x3 v
  | later x0 => exact k_later_path x0 v
  | filter x0 => exact k_filter_path x0 v
  | last => exact k_last_path v
  | probeFirst x0 x1 x2 x3 x4 => exact k_probeFirst_path x0 x1 x2 x3 x4 v
  | probeSecond x0 x1 x2 x3 x4 x5 => exact k_probeSecond_path x0 x1 x2 x3 x4 x5 v
  | probeHit x0 x1 x2 x3 => exact k_probeHit_path x0 x1 x2 x3 v
  | probeValue => exact k_probeValue_path v
  | probeL x0 x1 x2 x3 => exact k_probeL_path x0 x1 x2 x3 v
  | probeR x0 x1 x2 x3 x4 => exact k_probeR_path x0 x1 x2 x3 x4 v
  | both x0 x1 x2 => exact k_both_path x0 x1 x2 v
  | joinL x0 x1 x2 x3 x4 => exact k_joinL_path x0 x1 x2 x3 x4 v
  | joinR x0 x1 x2 x3 x4 x5 => exact k_joinR_path x0 x1 x2 x3 x4 x5 v
  | joinX x0 x1 x2 x3 x4 x5 x6 => exact k_joinX_path x0 x1 x2 x3 x4 x5 x6 v
  | joinY x0 x1 x2 x3 x4 x5 x6 x7 => exact k_joinY_path x0 x1 x2 x3 x4 x5 x6 x7 v
  | joinHit x0 x1 x2 x3 x4 x5 => exact k_joinHit_path x0 x1 x2 x3 x4 x5 v
  | splitOn => exact k_splitOn_path v
  | changeL x0 x1 x2 x3 x4 x5 x6 => exact k_changeL_path x0 x1 x2 x3 x4 x5 x6 v
  | changeR x0 x1 x2 x3 x4 x5 x6 x7 => exact k_changeR_path x0 x1 x2 x3 x4 x5 x6 x7 v
  | choice x0 x1 x2 x3 x4 x5 => exact k_choice_path x0 x1 x2 x3 x4 x5 v
  | emitR x0 x1 x2 x3 x4 => exact k_emitR_path x0 x1 x2 x3 x4 v
  | emitL x0 => exact k_emitL_path x0 v
  | sendR x0 x1 x2 x3 => exact k_sendR_path x0 x1 x2 x3 v
  | sendL x0 x1 => exact k_sendL_path x0 x1 v
  | planL x0 x1 => exact k_planL_path x0 x1 v
  | planR x0 x1 x2 => exact k_planR_path x0 x1 x2 v
  | planned x0 x1 x2 x3 => exact k_planned_path x0 x1 x2 x3 v
  | compiled x0 x1 x2 => exact k_compiled_path x0 x1 x2 v
  | compile x0 x1 x2 => exact k_compile_path x0 x1 x2 v
  | cons x0 => exact k_cons_path x0 v
  | listedL x0 x1 x2 => exact k_listedL_path x0 x1 x2 v
  | listedR x0 => exact k_listedR_path x0 v
  | partition x0 x1 => exact k_partition_path x0 x1 v
  | divide x0 x1 x2 x3 x4 x5 x6 => exact k_divide_path x0 x1 x2 x3 x4 x5 x6 v
  | madeL x0 x1 x2 x3 x4 x5 x6 => exact k_madeL_path x0 x1 x2 x3 x4 x5 x6 v
  | madeR x0 x1 x2 x3 x4 x5 => exact k_madeR_path x0 x1 x2 x3 x4 x5 v
  | height x0 x1 x2 x3 x4 x5 x6 x7 => exact k_height_path x0 x1 x2 x3 x4 x5 x6 x7 v
  | makeNode x0 x1 x2 x3 => exact k_makeNode_path x0 x1 x2 x3 v
  | newHeight x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 => exact k_newHeight_path x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 v
  | repaired x0 x1 x2 x3 x4 => exact k_repaired_path x0 x1 x2 x3 x4 v
  | editL x0 x1 x2 x3 x4 x5 x6 => exact k_editL_path x0 x1 x2 x3 x4 x5 x6 v
  | editPoint x0 x1 x2 x3 x4 x5 x6 x7 x8 => exact k_editPoint_path x0 x1 x2 x3 x4 x5 x6 x7 x8 v
  | editR x0 x1 x2 x3 x4 x5 => exact k_editR_path x0 x1 x2 x3 x4 x5 v
  | rebuild x0 x1 x2 x3 x4 => exact k_rebuild_path x0 x1 x2 x3 x4 v
  | moveL x0 x1 x2 => exact k_moveL_path x0 x1 x2 v
  | moveR x0 x1 x2 => exact k_moveR_path x0 x1 x2 v
  | sweepL x0 x1 x2 x3 x4 x5 x6 => exact k_sweepL_path x0 x1 x2 x3 x4 x5 x6 v
  | sweepR x0 x1 x2 x3 x4 x5 => exact k_sweepR_path x0 x1 x2 x3 x4 x5 v
  | collected x0 x1 x2 => exact k_collected_path x0 x1 x2 v
  | reframed x0 x1 x2 x3 x4 => exact k_reframed_path x0 x1 x2 x3 x4 v
  | saved x0 x1 x2 => exact k_saved_path x0 x1 x2 v
  | evacuated x0 x1 x2 x3 => exact k_evacuated_path x0 x1 x2 x3 v
  | found x0 x1 x2 x3 x4 x5 x6 x7 => exact k_found_path x0 x1 x2 x3 x4 x5 x6 x7 v
  | popped x0 x1 x2 x3 x4 => exact k_popped_path x0 x1 x2 x3 x4 v
  | updated x0 x1 x2 => exact k_updated_path x0 x1 x2 v
  | carryJobs x0 x1 x2 x3 x4 x5 x6 => exact k_carryJobs_path x0 x1 x2 x3 x4 x5 x6 v
  | carryNext x0 x1 x2 x3 x4 x5 => exact k_carryNext_path x0 x1 x2 x3 x4 x5 v
  | assignL x0 => exact k_assignL_path x0 v
  | assignR x0 => exact k_assignR_path x0 v
  | tabulate x0 x1 => exact k_tabulate_path x0 x1 v
  | bisect x0 => exact k_bisect_path x0 v
  | cut x0 => exact k_cut_path x0 v
  | sortL x0 x1 => exact k_sortL_path x0 x1 v
  | sortR x0 => exact k_sortR_path x0 v
  | map x0 => exact k_map_path x0 v
  | split x0 => exact k_split_path x0 v
  | select x0 => exact k_select_path x0 v
  | selectL x0 x1 x2 => exact k_selectL_path x0 x1 x2 v
  | selectR x0 x1 => exact k_selectR_path x0 x1 v
  | flatL x0 x1 => exact k_flatL_path x0 x1 v
  | flatR x0 x1 => exact k_flatR_path x0 x1 v
  | inject x0 => exact k_inject_path x0 v
  | replaced => exact k_replaced_path v
  | inserted => exact k_inserted_path v
  | insertL x0 x1 => exact k_insertL_path x0 x1 v
  | insertR x0 x1 => exact k_insertR_path x0 x1 v
  | retire x0 => exact k_retire_path x0 v
  | sorted x0 x1 => exact k_sorted_path x0 x1 v
  | keys x0 x1 => exact k_keys_path x0 x1 v
  | spatial x0 x1 => exact k_spatial_path x0 x1 v
  | dictionary x0 => exact k_dictionary_path x0 v
  | insertedAt x0 x1 x2 x3 => exact k_insertedAt_path x0 x1 x2 x3 v
  | retired x0 x1 x2 x3 x4 => exact k_retired_path x0 x1 x2 x3 x4 v
  | assigned x0 x1 => exact k_assigned_path x0 x1 v
  | routed x0 x1 x2 x3 => exact k_routed_path x0 x1 x2 x3 v
  | located x0 x1 x2 => exact k_located_path x0 x1 x2 v
  | removed x0 x1 x2 x3 x4 => exact k_removed_path x0 x1 x2 x3 x4 v
  | ready x0 x1 x2 x3 x4 => exact k_ready_path x0 x1 x2 x3 x4 v
  | final x0 x1 x2 => exact k_final_path x0 x1 x2 v
  | setup x0 x1 => exact k_setup_path x0 x1 v
  | opened x0 x1 x2 => exact k_opened_path x0 x1 x2 v
  | reset x0 => exact k_reset_path x0 v
  | refresh x0 x1 => exact k_refresh_path x0 x1 v
  | width => exact k_width_path v
  | report => exact k_report_path v
  | started x0 x1 => exact k_started_path x0 x1 v
  | staged x0 x1 x2 => exact k_staged_path x0 x1 x2 v
  | start => exact k_start_path v
  | settle x0 x1 x2 x3 => exact k_settle_path x0 x1 x2 x3 v
  | install x0 x1 x2 x3 => exact k_install_path x0 x1 x2 x3 v
  | finish x0 x1 x2 x3 x4 x5 x6 x7 => exact k_finish_path x0 x1 x2 x3 x4 x5 x6 x7 v

variable {r : Port}

def Backed : {a : Port} → Stack τ r a → Path → Prop
  | _,.empty,p => p <:+ []
  | _,.more k s,p => p <:+ owner k ∨ Backed s p

def Anchored : {a : Port} → Stack τ r a → Prop
  | _,.empty => True
  | _,.more k s => Backed s (loan k) ∧ Anchored s

def ValidTop (s : Stack τ r a) : Instr τ a → Prop
  | .go q => Backed s (asked q)
  | .push q k => Backed s (loan k) ∧ Backed (.more k s) (asked q)
  | .ret _ => True

def Secured : Config τ r → Prop
  | .halt _ => True
  | .live i s => ValidTop s i ∧ Anchored s

theorem shorter {s : Stack τ r a} {p q : Path} (h : Backed s p) (le : q <:+ p) :
    Backed s q := by
  induction s with
  | empty => exact le.trans h
  | more k s ih =>
    rcases h with x|x
    · exact Or.inl (le.trans x)
    · exact Or.inr (ih x)

theorem counted {s : Stack τ r a} {p : Path} (h : Backed s p) :
    p.length ≤ s.space := by
  induction s with
  | empty => exact List.IsSuffix.length_le h
  | more k s ih =>
    rw [Stack.space,Frame.charge]
    rcases h with x|x
    · have := x.length_le
      have := owner_bill k
      omega
    · exact Nat.le_add_left_of_le (ih x)

theorem carried {s : Stack τ r a} {i : Instr τ a} {p : Path}
    (h : Backed s p) (ok : Delivers p i) : ValidTop s i := by
  cases i with
  | ret => trivial
  | go => exact shorter h ok
  | push q k =>
    obtain ⟨le,alt⟩ := ok
    exact ⟨shorter h le,alt.elim (fun e => Or.inr (shorter h e)) Or.inl⟩

theorem preserved (x : Config τ r) (ok : Secured x) :
    Secured (next (program τ) x) := by
  cases x with
  | halt => trivial
  | live i s =>
    obtain ⟨top,held⟩ := ok
    cases i with
    | go q => exact ⟨carried top (dispatch_path q),held⟩
    | push q k => exact ⟨top.2,top.1,held⟩
    | ret v =>
      cases s with
      | empty => trivial
      | more k s => exact ⟨carried held.1 (resume_path k v),held.2⟩

/-- Every borrowed path in a reachable configuration, including each
suspended frame, is a suffix of a path owned further down the stack. -/
theorem secure (w : Params) (act : Engine.Action τ) (i : Nat) :
    Secured (Storage.after (Storage.entry w act) i) := by
  induction i with
  | zero => cases act <;> exact ⟨same,trivial⟩
  | succ i ih => exact preserved _ ih

end Format
end Engine
end Interval.Live
