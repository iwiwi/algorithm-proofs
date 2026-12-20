module

public import Interval.CensusTransaction

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Census

variable {a d : Port}

theorem dispatch_move (q : Req τ a) :
    Move (request q) (head (dispatch q)) (Host.newEntry q) := by
  cases q with
  | first x0 x1 x2 x3 => exact op_first_move x0 x1 x2 x3
  | border x0 x1 x2 x3 => exact op_border_move x0 x1 x2 x3
  | meld x0 x1 x2 x3 x4 => exact op_meld_move x0 x1 x2 x3 x4
  | clip x0 x1 x2 x3 x4 => exact op_clip_move x0 x1 x2 x3 x4
  | merge x0 x1 x2 x3 => exact op_merge_move x0 x1 x2 x3
  | dye x0 x1 x2 x3 => exact op_dye_move x0 x1 x2 x3
  | spread x0 x1 x2 x3 x4 => exact op_spread_move x0 x1 x2 x3 x4
  | mask x0 x1 x2 x3 => exact op_mask_move x0 x1 x2 x3
  | fuse x0 x1 x2 x3 => exact op_fuse_move x0 x1 x2 x3
  | slice x0 x1 x2 x3 => exact op_slice_move x0 x1 x2 x3
  | assemble x0 x1 x2 => exact op_assemble_move x0 x1 x2
  | point x0 x1 x2 x3 => exact op_point_move x0 x1 x2 x3
  | inverse x0 x1 x2 x3 x4 x5 => exact op_inverse_move x0 x1 x2 x3 x4 x5
  | suffix x0 x1 x2 x3 x4 => exact op_suffix_move x0 x1 x2 x3 x4
  | prefixPart x0 x1 x2 x3 x4 => exact op_prefixPart_move x0 x1 x2 x3 x4
  | span x0 x1 x2 x3 x4 => exact op_span_move x0 x1 x2 x3 x4
  | locate x0 x1 x2 x3 => exact op_locate_move x0 x1 x2 x3
  | earlier x0 x1 x2 x3 x4 => exact op_earlier_move x0 x1 x2 x3 x4
  | tall x0 x1 x2 => exact op_tall_move x0 x1 x2
  | observe x0 x1 x2 x3 => exact op_observe_move x0 x1 x2 x3
  | seek x0 x1 x2 x3 => exact op_seek_move x0 x1 x2 x3
  | ask x0 x1 x2 x3 x4 x5 => exact op_ask_move x0 x1 x2 x3 x4 x5
  | probe x0 x1 x2 x3 x4 => exact op_probe_move x0 x1 x2 x3 x4
  | both x0 x1 x2 x3 x4 x5 => exact op_both_move x0 x1 x2 x3 x4 x5
  | joinTest x0 x1 x2 x3 x4 => exact op_joinTest_move x0 x1 x2 x3 x4
  | changeTest x0 x1 x2 x3 x4 x5 x6 => exact op_changeTest_move x0 x1 x2 x3 x4 x5 x6
  | emit x0 x1 x2 x3 x4 x5 => exact op_emit_move x0 x1 x2 x3 x4 x5
  | send x0 x1 x2 x3 x4 => exact op_send_move x0 x1 x2 x3 x4
  | plan x0 x1 x2 => exact op_plan_move x0 x1 x2
  | compile x0 x1 x2 x3 => exact op_compile_move x0 x1 x2 x3
  | repair x0 x1 x2 x3 x4 x5 => exact op_repair_move x0 x1 x2 x3 x4 x5
  | copy x0 x1 x2 x3 => exact op_copy_move x0 x1 x2 x3
  | append x0 x1 => exact op_append_move x0 x1
  | enumerate x0 x1 x2 => exact op_enumerate_move x0 x1 x2
  | partition x0 x1 => exact op_partition_move x0 x1
  | construct x0 x1 x2 x3 x4 x5 => exact op_construct_move x0 x1 x2 x3 x4 x5
  | rejoin x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 => exact op_rejoin_move x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
  | revise x0 x1 x2 x3 x4 x5 x6 => exact op_revise_move x0 x1 x2 x3 x4 x5 x6
  | move x0 x1 x2 x3 x4 x5 x6 => exact op_move_move x0 x1 x2 x3 x4 x5 x6
  | sweep x0 x1 x2 x3 x4 => exact op_sweep_move x0 x1 x2 x3 x4
  | owns x0 x1 x2 x3 => exact op_owns_move x0 x1 x2 x3
  | collect x0 x1 x2 => exact op_collect_move x0 x1 x2
  | reframe x0 x1 x2 x3 x4 x5 => exact op_reframe_move x0 x1 x2 x3 x4 x5
  | evacuate x0 x1 x2 x3 x4 => exact op_evacuate_move x0 x1 x2 x3 x4
  | pop x0 x1 x2 x3 x4 x5 => exact op_pop_move x0 x1 x2 x3 x4 x5
  | push x0 x1 x2 x3 x4 x5 => exact op_push_move x0 x1 x2 x3 x4 x5
  | carry x0 x1 x2 x3 x4 x5 x6 => exact op_carry_move x0 x1 x2 x3 x4 x5 x6
  | lookup x0 x1 x2 => exact op_lookup_move x0 x1 x2
  | assign x0 x1 x2 x3 => exact op_assign_move x0 x1 x2 x3
  | tabulate x0 x1 => exact op_tabulate_move x0 x1
  | bisect x0 x1 => exact op_bisect_move x0 x1
  | weave x0 x1 => exact op_weave_move x0 x1
  | sort x0 x1 => exact op_sort_move x0 x1
  | map x0 => exact op_map_move x0
  | split x0 x1 => exact op_split_move x0 x1
  | select x0 x1 => exact op_select_move x0 x1
  | flatten x0 => exact op_flatten_move x0
  | concat x0 x1 => exact op_concat_move x0 x1
  | inject x0 x1 => exact op_inject_move x0 x1
  | replace x0 x1 => exact op_replace_move x0 x1
  | insert x0 x1 => exact op_insert_move x0 x1
  | retire x0 x1 => exact op_retire_move x0 x1
  | setup x0 x1 => exact op_setup_move x0 x1
  | route x0 x1 x2 x3 => exact op_route_move x0 x1 x2 x3
  | stage x0 x1 x2 x3 => exact op_stage_move x0 x1 x2 x3
  | build x0 x1 => exact op_build_move x0 x1
  | reset x0 x1 x2 => exact op_reset_move x0 x1 x2
  | refresh x0 x1 => exact op_refresh_move x0 x1
  | width x0 x1 => exact op_width_move x0 x1
  | read x0 x1 => exact op_read_move x0 x1
  | init x0 x1 => exact op_init_move x0 x1
  | edit x0 x1 x2 => exact op_edit_move x0 x1 x2
  | query x0 => exact op_query_move x0

theorem resume_move (k : Frame τ a d) (v : Payload τ a) :
    Move ((result a v).plus (frame k)) (head (resume k v)) (Host.newReturn k) := by
  cases k with
  | boundary x0 => exact k_boundary_move x0 v
  | balanceL x0 x1 => exact k_balanceL_move x0 x1 v
  | balanceR x0 x1 => exact k_balanceR_move x0 x1 v
  | increase x0 => exact k_increase_move x0 v
  | clipJoin x0 x1 x2 => exact k_clipJoin_move x0 x1 x2 v
  | seam x0 x1 x2 x3 => exact k_seam_move x0 x1 x2 x3 v
  | cross x0 x1 x2 x3 => exact k_cross_move x0 x1 x2 x3 v
  | trimmed x0 x1 x2 => exact k_trimmed_move x0 x1 x2 v
  | fill x0 x1 x2 x3 => exact k_fill_move x0 x1 x2 x3 v
  | dyed x0 x1 x2 x3 => exact k_dyed_move x0 x1 x2 x3 v
  | coat x0 x1 x2 => exact k_coat_move x0 x1 x2 v
  | coated x0 x1 x2 => exact k_coated_move x0 x1 x2 v
  | sampleMask x0 x1 x2 x3 => exact k_sampleMask_move x0 x1 x2 x3 v
  | selected x0 x1 x2 x3 x4 x5 => exact k_selected_move x0 x1 x2 x3 x4 x5 v
  | fuseFull x0 x1 x2 => exact k_fuseFull_move x0 x1 x2 v
  | fuseMask x0 x1 => exact k_fuseMask_move x0 x1 v
  | sliceFull x0 x1 x2 x3 => exact k_sliceFull_move x0 x1 x2 x3 v
  | sliceMask x0 x1 x2 x3 x4 => exact k_sliceMask_move x0 x1 x2 x3 x4 v
  | sliceBase x0 x1 x2 => exact k_sliceBase_move x0 x1 x2 v
  | halfL x0 x1 x2 x3 => exact k_halfL_move x0 x1 x2 x3 v
  | halfR x0 x1 x2 x3 x4 => exact k_halfR_move x0 x1 x2 x3 x4 v
  | assembledL x0 x1 x2 x3 => exact k_assembledL_move x0 x1 x2 x3 v
  | assembledR x0 x1 x2 => exact k_assembledR_move x0 x1 x2 v
  | united x0 => exact k_united_move x0 v
  | suffix x0 x1 x2 x3 => exact k_suffix_move x0 x1 x2 x3 v
  | pick x0 => exact k_pick_move x0 v
  | firstHit x0 x1 x2 => exact k_firstHit_move x0 x1 x2 v
  | isSome => exact k_isSome_move v
  | atPoint x0 x1 x2 => exact k_atPoint_move x0 x1 x2 v
  | atJob x0 => exact k_atJob_move x0 v
  | threshold x0 x1 x2 x3 => exact k_threshold_move x0 x1 x2 x3 v
  | later x0 => exact k_later_move x0 v
  | filter x0 => exact k_filter_move x0 v
  | last => exact k_last_move v
  | probeFirst x0 x1 x2 x3 x4 => exact k_probeFirst_move x0 x1 x2 x3 x4 v
  | probeSecond x0 x1 x2 x3 x4 x5 => exact k_probeSecond_move x0 x1 x2 x3 x4 x5 v
  | probeHit x0 x1 x2 x3 => exact k_probeHit_move x0 x1 x2 x3 v
  | probeValue => exact k_probeValue_move v
  | probeL x0 x1 x2 x3 => exact k_probeL_move x0 x1 x2 x3 v
  | probeR x0 x1 x2 x3 x4 => exact k_probeR_move x0 x1 x2 x3 x4 v
  | both x0 x1 x2 => exact k_both_move x0 x1 x2 v
  | joinL x0 x1 x2 x3 x4 => exact k_joinL_move x0 x1 x2 x3 x4 v
  | joinR x0 x1 x2 x3 x4 x5 => exact k_joinR_move x0 x1 x2 x3 x4 x5 v
  | joinX x0 x1 x2 x3 x4 x5 x6 => exact k_joinX_move x0 x1 x2 x3 x4 x5 x6 v
  | joinY x0 x1 x2 x3 x4 x5 x6 x7 => exact k_joinY_move x0 x1 x2 x3 x4 x5 x6 x7 v
  | joinHit x0 x1 x2 x3 x4 x5 => exact k_joinHit_move x0 x1 x2 x3 x4 x5 v
  | splitOn => exact k_splitOn_move v
  | changeL x0 x1 x2 x3 x4 x5 x6 => exact k_changeL_move x0 x1 x2 x3 x4 x5 x6 v
  | changeR x0 x1 x2 x3 x4 x5 x6 x7 => exact k_changeR_move x0 x1 x2 x3 x4 x5 x6 x7 v
  | choice x0 x1 x2 x3 x4 x5 => exact k_choice_move x0 x1 x2 x3 x4 x5 v
  | emitR x0 x1 x2 x3 x4 => exact k_emitR_move x0 x1 x2 x3 x4 v
  | emitL x0 => exact k_emitL_move x0 v
  | sendR x0 x1 x2 x3 => exact k_sendR_move x0 x1 x2 x3 v
  | sendL x0 x1 => exact k_sendL_move x0 x1 v
  | planL x0 x1 => exact k_planL_move x0 x1 v
  | planR x0 x1 x2 => exact k_planR_move x0 x1 x2 v
  | planned x0 x1 x2 x3 => exact k_planned_move x0 x1 x2 x3 v
  | compiled x0 x1 x2 => exact k_compiled_move x0 x1 x2 v
  | compile x0 x1 x2 => exact k_compile_move x0 x1 x2 v
  | cons x0 => exact k_cons_move x0 v
  | listedL x0 x1 x2 => exact k_listedL_move x0 x1 x2 v
  | listedR x0 => exact k_listedR_move x0 v
  | partition x0 x1 => exact k_partition_move x0 x1 v
  | divide x0 x1 x2 x3 x4 x5 x6 => exact k_divide_move x0 x1 x2 x3 x4 x5 x6 v
  | madeL x0 x1 x2 x3 x4 x5 x6 => exact k_madeL_move x0 x1 x2 x3 x4 x5 x6 v
  | madeR x0 x1 x2 x3 x4 x5 => exact k_madeR_move x0 x1 x2 x3 x4 x5 v
  | height x0 x1 x2 x3 x4 x5 x6 x7 => exact k_height_move x0 x1 x2 x3 x4 x5 x6 x7 v
  | makeNode x0 x1 x2 x3 => exact k_makeNode_move x0 x1 x2 x3 v
  | newHeight x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 => exact k_newHeight_move x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 v
  | repaired x0 x1 x2 x3 x4 => exact k_repaired_move x0 x1 x2 x3 x4 v
  | editL x0 x1 x2 x3 x4 x5 x6 => exact k_editL_move x0 x1 x2 x3 x4 x5 x6 v
  | editPoint x0 x1 x2 x3 x4 x5 x6 x7 x8 => exact k_editPoint_move x0 x1 x2 x3 x4 x5 x6 x7 x8 v
  | editR x0 x1 x2 x3 x4 x5 => exact k_editR_move x0 x1 x2 x3 x4 x5 v
  | rebuild x0 x1 x2 x3 x4 => exact k_rebuild_move x0 x1 x2 x3 x4 v
  | moveL x0 x1 x2 => exact k_moveL_move x0 x1 x2 v
  | moveR x0 x1 x2 => exact k_moveR_move x0 x1 x2 v
  | sweepL x0 x1 x2 x3 x4 x5 x6 => exact k_sweepL_move x0 x1 x2 x3 x4 x5 x6 v
  | sweepR x0 x1 x2 x3 x4 x5 => exact k_sweepR_move x0 x1 x2 x3 x4 x5 v
  | collected x0 x1 x2 => exact k_collected_move x0 x1 x2 v
  | reframed x0 x1 x2 x3 x4 => exact k_reframed_move x0 x1 x2 x3 x4 v
  | saved x0 x1 x2 => exact k_saved_move x0 x1 x2 v
  | evacuated x0 x1 x2 x3 => exact k_evacuated_move x0 x1 x2 x3 v
  | found x0 x1 x2 x3 x4 x5 x6 x7 => exact k_found_move x0 x1 x2 x3 x4 x5 x6 x7 v
  | popped x0 x1 x2 x3 x4 => exact k_popped_move x0 x1 x2 x3 x4 v
  | updated x0 x1 x2 => exact k_updated_move x0 x1 x2 v
  | carryJobs x0 x1 x2 x3 x4 x5 x6 => exact k_carryJobs_move x0 x1 x2 x3 x4 x5 x6 v
  | carryNext x0 x1 x2 x3 x4 x5 => exact k_carryNext_move x0 x1 x2 x3 x4 x5 v
  | assignL x0 => exact k_assignL_move x0 v
  | assignR x0 => exact k_assignR_move x0 v
  | tabulate x0 x1 => exact k_tabulate_move x0 x1 v
  | bisect x0 => exact k_bisect_move x0 v
  | cut x0 => exact k_cut_move x0 v
  | sortL x0 x1 => exact k_sortL_move x0 x1 v
  | sortR x0 => exact k_sortR_move x0 v
  | map x0 => exact k_map_move x0 v
  | split x0 => exact k_split_move x0 v
  | select x0 => exact k_select_move x0 v
  | selectL x0 x1 x2 => exact k_selectL_move x0 x1 x2 v
  | selectR x0 x1 => exact k_selectR_move x0 x1 v
  | flatL x0 x1 => exact k_flatL_move x0 x1 v
  | flatR x0 x1 => exact k_flatR_move x0 x1 v
  | inject x0 => exact k_inject_move x0 v
  | replaced => exact k_replaced_move v
  | inserted => exact k_inserted_move v
  | insertL x0 x1 => exact k_insertL_move x0 x1 v
  | insertR x0 x1 => exact k_insertR_move x0 x1 v
  | retire x0 => exact k_retire_move x0 v
  | sorted x0 x1 => exact k_sorted_move x0 x1 v
  | keys x0 x1 => exact k_keys_move x0 x1 v
  | spatial x0 x1 => exact k_spatial_move x0 x1 v
  | dictionary x0 => exact k_dictionary_move x0 v
  | insertedAt x0 x1 x2 x3 => exact k_insertedAt_move x0 x1 x2 x3 v
  | retired x0 x1 x2 x3 x4 => exact k_retired_move x0 x1 x2 x3 x4 v
  | assigned x0 x1 => exact k_assigned_move x0 x1 v
  | routed x0 x1 x2 x3 => exact k_routed_move x0 x1 x2 x3 v
  | located x0 x1 x2 => exact k_located_move x0 x1 x2 v
  | removed x0 x1 x2 x3 x4 => exact k_removed_move x0 x1 x2 x3 x4 v
  | ready x0 x1 x2 x3 x4 => exact k_ready_move x0 x1 x2 x3 x4 v
  | final x0 x1 x2 => exact k_final_move x0 x1 x2 v
  | setup x0 x1 => exact k_setup_move x0 x1 v
  | opened x0 x1 x2 => exact k_opened_move x0 x1 x2 v
  | reset x0 => exact k_reset_move x0 v
  | refresh x0 x1 => exact k_refresh_move x0 x1 v
  | width => exact k_width_move v
  | report => exact k_report_move v
  | started x0 x1 => exact k_started_move x0 x1 v
  | staged x0 x1 x2 => exact k_staged_move x0 x1 x2 v
  | start => exact k_start_move v
  | settle x0 x1 x2 x3 => exact k_settle_move x0 x1 x2 x3 v
  | install x0 x1 x2 x3 => exact k_install_move x0 x1 x2 x3 v
  | finish x0 x1 x2 x3 x4 x5 x6 x7 => exact k_finish_move x0 x1 x2 x3 x4 x5 x6 x7 v

theorem step (x : Config τ .finished) :
    Move (atStep x) (atStep (next (program τ) x)) (Host.fresh x) := by
  cases x with
  | halt v => exact same _
  | live i s =>
    cases i with
    | go q => exact (dispatch_move q).hold (stack s)
    | push q k =>
      simp only [atStep,head,next,stack,View.assoc]
      exact same _
    | ret v =>
      cases s with
      | empty =>
        simp only [atStep,head,next,delivered,stack,View.unit]
        exact same _
      | more k s =>
        simp only [atStep,head,next,delivered,stack,← View.assoc]
        exact (resume_move k v).hold (stack s)

theorem first (w : Params) (a : Engine.Action τ) :
    Held (atStep (Storage.entry w a)) a.prior := by
  cases a with
  | start xs => exact ⟨.nil,[],List.Subset.refl _,Nat.le_refl _⟩
  | edit s e =>
    refine ⟨.own _ .nil,spatial s.ctl.tree,?_,?_⟩
    · change rows [s.ctl.tree] ⊆ _
      simp [rows]
    · change (spatial s.ctl.tree).length+(pool [.own s.ctl.slots]).length ≤ Phys.host s.ctl
      simp [spatial_size,pool,keep,cell_size,Phys.host]

theorem charged (w : Params) (a : Engine.Action τ) (i : Nat) :
    let x := Storage.entry w a
    Held (atStep (Storage.after x i)) (a.prior+Host.made x i) := by
  induction i with
  | zero => exact first w a
  | succ i ih =>
    dsimp only
    rw [Storage.after,Host.made,← Nat.add_assoc]
    exact ih.next (step _)

end Census
end Engine
end Interval.Live
