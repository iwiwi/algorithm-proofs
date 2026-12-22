module

public import Interval.CounterTrans

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Registers

open Storage (after entry Account Banks Sees Pathway valid)

namespace Counter

variable {a d : Port}

theorem dispatch_ok (q : Req τ a) : Start q := by
  cases q with
  | first x0 x1 x2 x3 => exact op_first_ok x0 x1 x2 x3
  | border x0 x1 x2 x3 => exact op_border_ok x0 x1 x2 x3
  | meld x0 x1 x2 x3 x4 => exact op_meld_ok x0 x1 x2 x3 x4
  | clip x0 x1 x2 x3 x4 => exact op_clip_ok x0 x1 x2 x3 x4
  | merge x0 x1 x2 x3 => exact op_merge_ok x0 x1 x2 x3
  | dye x0 x1 x2 x3 => exact op_dye_ok x0 x1 x2 x3
  | spread x0 x1 x2 x3 x4 => exact op_spread_ok x0 x1 x2 x3 x4
  | mask x0 x1 x2 x3 => exact op_mask_ok x0 x1 x2 x3
  | fuse x0 x1 x2 x3 => exact op_fuse_ok x0 x1 x2 x3
  | slice x0 x1 x2 x3 => exact op_slice_ok x0 x1 x2 x3
  | assemble x0 x1 x2 => exact op_assemble_ok x0 x1 x2
  | point x0 x1 x2 x3 => exact op_point_ok x0 x1 x2 x3
  | inverse x0 x1 x2 x3 x4 x5 => exact op_inverse_ok x0 x1 x2 x3 x4 x5
  | suffix x0 x1 x2 x3 x4 => exact op_suffix_ok x0 x1 x2 x3 x4
  | prefixPart x0 x1 x2 x3 x4 => exact op_prefixPart_ok x0 x1 x2 x3 x4
  | span x0 x1 x2 x3 x4 => exact op_span_ok x0 x1 x2 x3 x4
  | locate x0 x1 x2 x3 => exact op_locate_ok x0 x1 x2 x3
  | earlier x0 x1 x2 x3 x4 => exact op_earlier_ok x0 x1 x2 x3 x4
  | tall x0 x1 x2 => exact op_tall_ok x0 x1 x2
  | observe x0 x1 x2 x3 => exact op_observe_ok x0 x1 x2 x3
  | seek x0 x1 x2 x3 => exact op_seek_ok x0 x1 x2 x3
  | ask x0 x1 x2 x3 x4 x5 => exact op_ask_ok x0 x1 x2 x3 x4 x5
  | probe x0 x1 x2 x3 x4 => exact op_probe_ok x0 x1 x2 x3 x4
  | both x0 x1 x2 x3 x4 x5 => exact op_both_ok x0 x1 x2 x3 x4 x5
  | joinTest x0 x1 x2 x3 x4 => exact op_joinTest_ok x0 x1 x2 x3 x4
  | changeTest x0 x1 x2 x3 x4 x5 x6 => exact op_changeTest_ok x0 x1 x2 x3 x4 x5 x6
  | emit x0 x1 x2 x3 x4 x5 => exact op_emit_ok x0 x1 x2 x3 x4 x5
  | send x0 x1 x2 x3 x4 => exact op_send_ok x0 x1 x2 x3 x4
  | plan x0 x1 x2 => exact op_plan_ok x0 x1 x2
  | compile x0 x1 x2 x3 => exact op_compile_ok x0 x1 x2 x3
  | repair x0 x1 x2 x3 x4 x5 => exact op_repair_ok x0 x1 x2 x3 x4 x5
  | copy x0 x1 x2 x3 => exact op_copy_ok x0 x1 x2 x3
  | append x0 x1 => exact op_append_ok x0 x1
  | enumerate x0 x1 x2 => exact op_enumerate_ok x0 x1 x2
  | partition x0 x1 => exact op_partition_ok x0 x1
  | construct x0 x1 x2 x3 x4 x5 => exact op_construct_ok x0 x1 x2 x3 x4 x5
  | rejoin x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 => exact op_rejoin_ok x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
  | revise x0 x1 x2 x3 x4 x5 x6 => exact op_revise_ok x0 x1 x2 x3 x4 x5 x6
  | move x0 x1 x2 x3 x4 x5 x6 => exact op_move_ok x0 x1 x2 x3 x4 x5 x6
  | sweep x0 x1 x2 x3 x4 => exact op_sweep_ok x0 x1 x2 x3 x4
  | owns x0 x1 x2 x3 => exact op_owns_ok x0 x1 x2 x3
  | collect x0 x1 x2 => exact op_collect_ok x0 x1 x2
  | reframe x0 x1 x2 x3 x4 x5 => exact op_reframe_ok x0 x1 x2 x3 x4 x5
  | evacuate x0 x1 x2 x3 x4 => exact op_evacuate_ok x0 x1 x2 x3 x4
  | pop x0 x1 x2 x3 x4 x5 => exact op_pop_ok x0 x1 x2 x3 x4 x5
  | push x0 x1 x2 x3 x4 x5 => exact op_push_ok x0 x1 x2 x3 x4 x5
  | carry x0 x1 x2 x3 x4 x5 x6 => exact op_carry_ok x0 x1 x2 x3 x4 x5 x6
  | lookup x0 x1 x2 => exact op_lookup_ok x0 x1 x2
  | assign x0 x1 x2 x3 => exact op_assign_ok x0 x1 x2 x3
  | tabulate x0 x1 => exact op_tabulate_ok x0 x1
  | bisect x0 x1 => exact op_bisect_ok x0 x1
  | weave x0 x1 => exact op_weave_ok x0 x1
  | sort x0 x1 => exact op_sort_ok x0 x1
  | map x0 => exact op_map_ok x0
  | split x0 x1 => exact op_split_ok x0 x1
  | select x0 x1 => exact op_select_ok x0 x1
  | flatten x0 => exact op_flatten_ok x0
  | concat x0 x1 => exact op_concat_ok x0 x1
  | inject x0 x1 => exact op_inject_ok x0 x1
  | replace x0 x1 => exact op_replace_ok x0 x1
  | insert x0 x1 => exact op_insert_ok x0 x1
  | retire x0 x1 => exact op_retire_ok x0 x1
  | setup x0 x1 => exact op_setup_ok x0 x1
  | route x0 x1 x2 x3 => exact op_route_ok x0 x1 x2 x3
  | stage x0 x1 x2 x3 => exact op_stage_ok x0 x1 x2 x3
  | build x0 x1 => exact op_build_ok x0 x1
  | reset x0 x1 x2 => exact op_reset_ok x0 x1 x2
  | refresh x0 x1 => exact op_refresh_ok x0 x1
  | width x0 x1 => exact op_width_ok x0 x1
  | read x0 x1 => exact op_read_ok x0 x1
  | init x0 x1 => exact op_init_ok x0 x1
  | edit x0 x1 x2 => exact op_edit_ok x0 x1 x2
  | query x0 => exact op_query_ok x0

theorem resume_ok (k : Frame τ a d) (v : Payload τ a) : Finish k v := by
  cases k with
  | boundary x0 => exact k_boundary_ok x0 v
  | balanceL x0 x1 => exact k_balanceL_ok x0 x1 v
  | balanceR x0 x1 => exact k_balanceR_ok x0 x1 v
  | increase x0 => exact k_increase_ok x0 v
  | clipJoin x0 x1 x2 => exact k_clipJoin_ok x0 x1 x2 v
  | seam x0 x1 x2 x3 => exact k_seam_ok x0 x1 x2 x3 v
  | cross x0 x1 x2 x3 => exact k_cross_ok x0 x1 x2 x3 v
  | trimmed x0 x1 x2 => exact k_trimmed_ok x0 x1 x2 v
  | fill x0 x1 x2 x3 => exact k_fill_ok x0 x1 x2 x3 v
  | dyed x0 x1 x2 x3 => exact k_dyed_ok x0 x1 x2 x3 v
  | coat x0 x1 x2 => exact k_coat_ok x0 x1 x2 v
  | coated x0 x1 x2 => exact k_coated_ok x0 x1 x2 v
  | sampleMask x0 x1 x2 x3 => exact k_sampleMask_ok x0 x1 x2 x3 v
  | selected x0 x1 x2 x3 x4 x5 => exact k_selected_ok x0 x1 x2 x3 x4 x5 v
  | fuseFull x0 x1 x2 => exact k_fuseFull_ok x0 x1 x2 v
  | fuseMask x0 x1 => exact k_fuseMask_ok x0 x1 v
  | sliceFull x0 x1 x2 x3 => exact k_sliceFull_ok x0 x1 x2 x3 v
  | sliceMask x0 x1 x2 x3 x4 => exact k_sliceMask_ok x0 x1 x2 x3 x4 v
  | sliceBase x0 x1 x2 => exact k_sliceBase_ok x0 x1 x2 v
  | halfL x0 x1 x2 x3 => exact k_halfL_ok x0 x1 x2 x3 v
  | halfR x0 x1 x2 x3 x4 => exact k_halfR_ok x0 x1 x2 x3 x4 v
  | assembledL x0 x1 x2 x3 => exact k_assembledL_ok x0 x1 x2 x3 v
  | assembledR x0 x1 x2 => exact k_assembledR_ok x0 x1 x2 v
  | united x0 => exact k_united_ok x0 v
  | suffix x0 x1 x2 x3 => exact k_suffix_ok x0 x1 x2 x3 v
  | pick x0 => exact k_pick_ok x0 v
  | firstHit x0 x1 x2 => exact k_firstHit_ok x0 x1 x2 v
  | isSome => exact k_isSome_ok v
  | atPoint x0 x1 x2 => exact k_atPoint_ok x0 x1 x2 v
  | atJob x0 => exact k_atJob_ok x0 v
  | threshold x0 x1 x2 x3 => exact k_threshold_ok x0 x1 x2 x3 v
  | later x0 => exact k_later_ok x0 v
  | filter x0 => exact k_filter_ok x0 v
  | last => exact k_last_ok v
  | probeFirst x0 x1 x2 x3 x4 => exact k_probeFirst_ok x0 x1 x2 x3 x4 v
  | probeSecond x0 x1 x2 x3 x4 x5 => exact k_probeSecond_ok x0 x1 x2 x3 x4 x5 v
  | probeHit x0 x1 x2 x3 => exact k_probeHit_ok x0 x1 x2 x3 v
  | probeValue => exact k_probeValue_ok v
  | probeL x0 x1 x2 x3 => exact k_probeL_ok x0 x1 x2 x3 v
  | probeR x0 x1 x2 x3 x4 => exact k_probeR_ok x0 x1 x2 x3 x4 v
  | both x0 x1 x2 => exact k_both_ok x0 x1 x2 v
  | joinL x0 x1 x2 x3 x4 => exact k_joinL_ok x0 x1 x2 x3 x4 v
  | joinR x0 x1 x2 x3 x4 x5 => exact k_joinR_ok x0 x1 x2 x3 x4 x5 v
  | joinX x0 x1 x2 x3 x4 x5 x6 => exact k_joinX_ok x0 x1 x2 x3 x4 x5 x6 v
  | joinY x0 x1 x2 x3 x4 x5 x6 x7 => exact k_joinY_ok x0 x1 x2 x3 x4 x5 x6 x7 v
  | joinHit x0 x1 x2 x3 x4 x5 => exact k_joinHit_ok x0 x1 x2 x3 x4 x5 v
  | splitOn => exact k_splitOn_ok v
  | changeL x0 x1 x2 x3 x4 x5 x6 => exact k_changeL_ok x0 x1 x2 x3 x4 x5 x6 v
  | changeR x0 x1 x2 x3 x4 x5 x6 x7 => exact k_changeR_ok x0 x1 x2 x3 x4 x5 x6 x7 v
  | choice x0 x1 x2 x3 x4 x5 => exact k_choice_ok x0 x1 x2 x3 x4 x5 v
  | emitR x0 x1 x2 x3 x4 => exact k_emitR_ok x0 x1 x2 x3 x4 v
  | emitL x0 => exact k_emitL_ok x0 v
  | sendR x0 x1 x2 x3 => exact k_sendR_ok x0 x1 x2 x3 v
  | sendL x0 x1 => exact k_sendL_ok x0 x1 v
  | planL x0 x1 => exact k_planL_ok x0 x1 v
  | planR x0 x1 x2 => exact k_planR_ok x0 x1 x2 v
  | planned x0 x1 x2 x3 => exact k_planned_ok x0 x1 x2 x3 v
  | compiled x0 x1 x2 => exact k_compiled_ok x0 x1 x2 v
  | compile x0 x1 x2 => exact k_compile_ok x0 x1 x2 v
  | cons x0 => exact k_cons_ok x0 v
  | listedL x0 x1 x2 => exact k_listedL_ok x0 x1 x2 v
  | listedR x0 => exact k_listedR_ok x0 v
  | partition x0 x1 => exact k_partition_ok x0 x1 v
  | divide x0 x1 x2 x3 x4 x5 x6 => exact k_divide_ok x0 x1 x2 x3 x4 x5 x6 v
  | madeL x0 x1 x2 x3 x4 x5 x6 => exact k_madeL_ok x0 x1 x2 x3 x4 x5 x6 v
  | madeR x0 x1 x2 x3 x4 x5 => exact k_madeR_ok x0 x1 x2 x3 x4 x5 v
  | height x0 x1 x2 x3 x4 x5 x6 x7 => exact k_height_ok x0 x1 x2 x3 x4 x5 x6 x7 v
  | makeNode x0 x1 x2 x3 => exact k_makeNode_ok x0 x1 x2 x3 v
  | newHeight x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 => exact k_newHeight_ok x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 v
  | repaired x0 x1 x2 x3 x4 => exact k_repaired_ok x0 x1 x2 x3 x4 v
  | editL x0 x1 x2 x3 x4 x5 x6 => exact k_editL_ok x0 x1 x2 x3 x4 x5 x6 v
  | editPoint x0 x1 x2 x3 x4 x5 x6 x7 x8 => exact k_editPoint_ok x0 x1 x2 x3 x4 x5 x6 x7 x8 v
  | editR x0 x1 x2 x3 x4 x5 => exact k_editR_ok x0 x1 x2 x3 x4 x5 v
  | rebuild x0 x1 x2 x3 x4 => exact k_rebuild_ok x0 x1 x2 x3 x4 v
  | moveL x0 x1 x2 => exact k_moveL_ok x0 x1 x2 v
  | moveR x0 x1 x2 => exact k_moveR_ok x0 x1 x2 v
  | sweepL x0 x1 x2 x3 x4 x5 x6 => exact k_sweepL_ok x0 x1 x2 x3 x4 x5 x6 v
  | sweepR x0 x1 x2 x3 x4 x5 => exact k_sweepR_ok x0 x1 x2 x3 x4 x5 v
  | collected x0 x1 x2 => exact k_collected_ok x0 x1 x2 v
  | reframed x0 x1 x2 x3 x4 => exact k_reframed_ok x0 x1 x2 x3 x4 v
  | saved x0 x1 x2 => exact k_saved_ok x0 x1 x2 v
  | evacuated x0 x1 x2 x3 => exact k_evacuated_ok x0 x1 x2 x3 v
  | found x0 x1 x2 x3 x4 x5 x6 x7 => exact k_found_ok x0 x1 x2 x3 x4 x5 x6 x7 v
  | popped x0 x1 x2 x3 x4 => exact k_popped_ok x0 x1 x2 x3 x4 v
  | updated x0 x1 x2 => exact k_updated_ok x0 x1 x2 v
  | carryJobs x0 x1 x2 x3 x4 x5 x6 => exact k_carryJobs_ok x0 x1 x2 x3 x4 x5 x6 v
  | carryNext x0 x1 x2 x3 x4 x5 => exact k_carryNext_ok x0 x1 x2 x3 x4 x5 v
  | assignL x0 => exact k_assignL_ok x0 v
  | assignR x0 => exact k_assignR_ok x0 v
  | tabulate x0 x1 => exact k_tabulate_ok x0 x1 v
  | bisect x0 => exact k_bisect_ok x0 v
  | cut x0 => exact k_cut_ok x0 v
  | sortL x0 x1 => exact k_sortL_ok x0 x1 v
  | sortR x0 => exact k_sortR_ok x0 v
  | map x0 => exact k_map_ok x0 v
  | split x0 => exact k_split_ok x0 v
  | select x0 => exact k_select_ok x0 v
  | selectL x0 x1 x2 => exact k_selectL_ok x0 x1 x2 v
  | selectR x0 x1 => exact k_selectR_ok x0 x1 v
  | flatL x0 x1 => exact k_flatL_ok x0 x1 v
  | flatR x0 x1 => exact k_flatR_ok x0 x1 v
  | inject x0 => exact k_inject_ok x0 v
  | replaced => exact k_replaced_ok v
  | inserted => exact k_inserted_ok v
  | insertL x0 x1 => exact k_insertL_ok x0 x1 v
  | insertR x0 x1 => exact k_insertR_ok x0 x1 v
  | retire x0 => exact k_retire_ok x0 v
  | sorted x0 x1 => exact k_sorted_ok x0 x1 v
  | keys x0 x1 => exact k_keys_ok x0 x1 v
  | spatial x0 x1 => exact k_spatial_ok x0 x1 v
  | dictionary x0 => exact k_dictionary_ok x0 v
  | insertedAt x0 x1 x2 x3 => exact k_insertedAt_ok x0 x1 x2 x3 v
  | retired x0 x1 x2 x3 x4 => exact k_retired_ok x0 x1 x2 x3 x4 v
  | assigned x0 x1 => exact k_assigned_ok x0 x1 v
  | routed x0 x1 x2 x3 => exact k_routed_ok x0 x1 x2 x3 v
  | located x0 x1 x2 => exact k_located_ok x0 x1 x2 v
  | removed x0 x1 x2 x3 x4 => exact k_removed_ok x0 x1 x2 x3 x4 v
  | ready x0 x1 x2 x3 x4 => exact k_ready_ok x0 x1 x2 x3 x4 v
  | final x0 x1 x2 => exact k_final_ok x0 x1 x2 v
  | setup x0 x1 => exact k_setup_ok x0 x1 v
  | opened x0 x1 x2 => exact k_opened_ok x0 x1 x2 v
  | reset x0 => exact k_reset_ok x0 v
  | refresh x0 x1 => exact k_refresh_ok x0 x1 v
  | width => exact k_width_ok v
  | report => exact k_report_ok v
  | started x0 x1 => exact k_started_ok x0 x1 v
  | staged x0 x1 x2 => exact k_staged_ok x0 x1 x2 v
  | start => exact k_start_ok v
  | settle x0 x1 x2 x3 => exact k_settle_ok x0 x1 x2 x3 v
  | install x0 x1 x2 x3 => exact k_install_ok x0 x1 x2 x3 v
  | finish x0 x1 x2 x3 x4 x5 x6 x7 => exact k_finish_ok x0 x1 x2 x3 x4 x5 x6 x7 v

theorem Change.keep {p q : Amount} (u : Change p q) (r : Amount) :
    Change (p.add r) (q.add r) := by
  obtain ⟨a,b⟩ := u
  constructor <;> simp only [Amount.add] <;> omega

theorem transition (x : Config τ .finished) :
    Change (total x) (total (next (program τ) x)) := by
  cases x with
  | halt v => exact ⟨Nat.le_add_right ..,Nat.le_refl _⟩
  | live i s =>
    cases i with
    | go q => exact (dispatch_ok q).keep _
    | push q k =>
      constructor <;> simp only [total,command,stack,Amount.add,next] <;> omega
    | ret v =>
      cases s with
      | empty => constructor <;> simp [total,command,stack,Amount.add,next,delivered]
      | more k s =>
        have z := (resume_ok k v).keep (stack s)
        obtain ⟨l,r⟩ := z
        constructor <;> simp only [next,delivered,fromTable,total,command,stack,Amount.add] at * <;> omega

def start (n : Nat) := 200000000000000*n

theorem initial {w : Params} {a : Action τ} (r : Ready w a) :
    (total (entry w a)).sum ≤ start w.n ∧ (total (entry w a)).shift = w.w := by
  cases a with
  | start xs => exact ⟨Nat.zero_le _,rfl⟩
  | edit s e =>
    have := r.1.volume
    have := r.1.base
    have := r.1.delta
    have := r.1.clock
    simp only [entry,Action.req,total,command,request,stack,Amount.add,Phys.outstanding,start] at *
    omega

theorem bounded {w : Params} {a : Action τ} (r : Ready w a) (i : Nat) :
    let y := total (after (entry w a) i)
    y.sum ≤ start w.n + 2*i ∧ y.shift ≤ w.w := by
  induction i with
  | zero =>
    obtain ⟨l,e⟩ := initial r
    exact ⟨l,Nat.le_of_eq e⟩
  | succ i ih =>
    obtain ⟨a,b⟩ := transition (after (entry w a) i)
    simp only [after]
    omega

end Counter
end Registers
end Engine
end Interval.Live
