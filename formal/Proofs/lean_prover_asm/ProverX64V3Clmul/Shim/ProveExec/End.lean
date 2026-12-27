module

public import ProverX64V3Clmul.Shim.ProveExec.Free

/-!
# The end of an error exit of `cpu::prove_execution`: the trace's drop and the return (`56` to `68`)

`trace_step` calls `drop_glue::<Trace>` by its walk (`Drop.Trace.walk_spec`), so the whole run needs only `free`'s
contract. `free_run` chains the steps from `25` or `28` to the return.
-/

namespace ProverX64V3Clmul.Shim.ProveExec

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverAsm.Statement.Commit
open ProverX64V3Clmul.Shim.Drop
open ProverX64V3Clmul.Shim.Drop.Hints (ups ups_succ ups_zero ups_prefix)
open ProverX64V3Clmul.Shim.Drop.Trace (sl sl_in sl_len addr_eq Runs Same tF tObj ra cpOf ncOf runAll RowsOk facts1
  code1 kept_of_same walk_spec)

public section
variable [Host] {k k2 : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {a : RunMem} {ea v : BitVec 64}
  {B : BitVec 64 → Nat} {m0 mp : MachineData}

/-! ## The frame's bytes, for any frame -/

section
variable {F : Fr} {objs all : List Blk} (V : Pre F rt S σ objs all m0)
include V

/-- A call's return slot below the frame is on the drop's stack. -/
theorem slot_in {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 F.P) {q : BitVec 64}
    (hq : InRange (rspOf d - 8#64) 8 q) : scratchRet m0 (S + F.P + 8) q := by
  have hT := V.T
  have htop := V.top
  have h1 : (rspOf d).toNat = (rspOf m0).toNat - F.P := by rw [hd]; exact KeccakGkr.toNat_sub_of_le (by omega)
  have h2 : (rspOf d - 8#64).toNat = (rspOf m0).toNat - F.P - 8 := by
    rw [KeccakGkr.toNat_sub_of_le (S := 8) (by omega), h1]
  rw [inRange_num h2 (by omega)] at hq
  rw [scratchRet_iff hT htop]
  omega

/-- The return address is above the scratch stack. -/
theorem ret_in {q : BitVec 64} (hq : InRange (rspOf m0) 8 q) :
    scratchRet m0 (S + F.P + 8) q ∧ ¬ scratch m0 (S + F.P + 8) q := by
  have hT := V.T
  have htop := V.top
  rw [Runtime.inRange_iff htop] at hq
  rw [scratchRet_iff hT htop, scratch_iff hT]
  omega

/-- The frame is on the scratch stack. -/
theorem frame_in {q : BitVec 64} (hq : InRange (rspOf m0 - BitVec.ofNat 64 F.P) F.P q) :
    scratch m0 (S + F.P + 8) q := by
  have hT := V.T
  have htop := V.top
  rw [inRange_num (KeccakGkr.toNat_sub_of_le (by omega)) (by omega)] at hq
  rw [scratch_iff hT]
  omega

/-- A byte of the frame's region above the return slot is the frame's. -/
theorem region_in {q : BitVec 64} {o n : Nat} (h8 : 8 ≤ o) (hn : o + n ≤ F.P + 8)
    (h1 : (stackBelow m0 (F.P + 8)).toNat + o ≤ q.toNat) (h2 : q.toNat < (stackBelow m0 (F.P + 8)).toNat + o + n) :
    InRange (rspOf m0 - BitVec.ofNat 64 F.P) F.P q := by
  have hT := V.T
  have htop := V.top
  rw [V.base] at h1 h2
  rw [inRange_num (KeccakGkr.toNat_sub_of_le (by omega)) (by omega)]
  omega

end

/-- **The trace's drop** as a callee of a drop's run: it frees `ds`, the trace's blocks in its order. -/
theorem traceDrop_callee (hp2 : Placed code1.code k2) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S)
    (T : BitVec 64) (ds : List Blk) (σc : RtState) :
    Spec (Kraken.label! code1.entry)
      (fun m ↦ Pre tF rt S σc [(T, 208)] ds m ∧ reg m .rdi = T ∧ RowsOk B m.dmem T ∧ runAll B m.dmem T = ds)
      (fun m m' ↦ Post tF rt S σc ds m m' ∧ HoleKept m m') := by
  rintro m ⟨V, hdi, hok, hrun⟩
  subst hdi hrun
  rw [hp2.label facts1.2.2.1]
  exact Eventually.bind (walk_spec facts1 hp2 hdk hfree hSf V hok) fun st h ↦
    .done _ ⟨h.spec.1, h.spec.2.1, h.spec.2.2, h.hole⟩

section
variable (V : Pre hF rt S σ (objsOf ea v) (a.all B m0.dmem ea) m0) (P : Pushed hF rt S σ m0 mp)
  (H : HeadRun a B ea v m0 mp) {st : MachineState}

include V P H in
/-- `56` to the return: the trace's blocks, then the end. -/
theorem trace_step (hp : Placed pe k) (hp2 : Placed code1.code k2) (hdk : DfKept) (hS : Sf + 48 ≤ S)
    (hfree : FreeSpec rt Sf) (I : HI rt S σ a B ea m0 mp (a.lane ++ ups a.pg a.np ++ a.buf ++ a.urFreed) st)
    (h14 : st.data.regs.get64 .r14 = ea) (hpc : st.pc = Host.addrOf (k + 56)) :
    Eventually (step1 Host.exe) (Done hF rt S σ (a.all B m0.dmem ea) m0) st := by
  have hl := pe_len
  -- `56`: the trace's address
  obtain ⟨S1, x1, hx1, rfl, hmem1, hs1, hdi1⟩ := xTrace
  refine I.run hp hdk hx1 (by decide) (by decide) (fun _ h ↦ by cases h) (I.o_wf V P 0)
    (I.match_o V P H 0 (r := [(.r14, .ptr 1 0)]) ⟨h14.trans (BitVec.add_zero _).symm, trivial⟩) rfl hmem1 hs1
    (by simp) (by simp) hpc fun st1 I1 hm1 _ hpc1 ↦ ?_
  have hdi : st1.data.regs.get64 .rdi = off ea 56 := hm1.regs _ _ hdi1
  -- `59`: the call
  obtain ⟨S2, x2, hx2, rfl, hret2, hdi2⟩ := xTraceDrop
  have hnwE := (V.obj _ (mem_ea (v := v))).2.1
  have hW : Within (off ea 56) 208 ea 296 := within_add hnwE (by decide) (by decide)
  have hall : a.lane ++ ups a.pg a.np ++ a.buf ++ a.urFreed ++ runAll B m0.dmem (off ea 56) ++ [] <+:
      a.all B m0.dmem ea := by rw [List.append_nil]; exact List.prefix_refl _
  -- the return slot is on the drop's stack
  have hslot : ∀ q, InRange (rspOf st1.data - 8#64) 8 q → scratchRet m0 (S + hF.P + 8) q :=
    fun q hq ↦ slot_in V I1.tail.rsp hq
  refine I1.tail.callDrop V P hdk (Fc := tF) (Sc := S - 48) (by show S - 48 + 40 + 8 ≤ S; omega)
    ⟨by decide, by decide⟩ (objsC := [(off ea 56, 208)]) (dsC := runAll B m0.dmem (off ea 56))
    (X := fun m ↦ reg m .rdi = off ea 56 ∧ RowsOk B m.dmem (off ea 56) ∧
      runAll B m.dmem (off ea 56) = runAll B m0.dmem (off ea 56))
    (fun σc ↦ traceDrop_callee hp2 hdk hfree (by omega) _ _ σc)
    (fun o ho ↦ ?_) (List.pairwise_singleton _ _) (sl_in hp (by omega) (by decide)) hx2 (I1.n_wf V P _) rfl
    (I1.match_n _) rfl rfl hret2.1 hret2.2.1 hret2.2.2 hpc1 (r := []) hall (fun m hm hso ↦ ?_)
    fun st3 T3 hpc3 _ _ ↦ ?_
  · rw [List.mem_singleton] at ho
    subst ho
    exact ⟨hW.noWrap hnwE, gotApart_within hW hnwE (V.obj _ (mem_ea (v := v))).2.2.2,
      fun i hi ↦ ⟨_, mem_ea (v := v), hW.inRange hnwE hi⟩⟩
  · -- the trace as at the start of the run
    have hobj : ∀ {p : BitVec 64} {n : Nat}, Within p n ea 296 → wordOf m.dmem p n = wordOf m0.dmem p n :=
      fun hw ↦ wordOf_eq_of fun i hi ↦
        have hin := hw.inRange hnwE hi
        (hso _ fun h ↦ (V.obj_off (mem_ea (v := v)) hin).2.1 (hslot _ h)).trans
          (I1.tail.get_obj V P (mem_ea (v := v)) hin)
    have hhead := trace_congr (B := B) (d := m0.dmem) (d' := m.dmem) (T := off ea 56)
      (fun o ho ↦ hobj ((within_add (hW.noWrap hnwE) ho (by decide)).trans hW)) fun j hj i hi o ho ↦ by
        obtain ⟨hmem, hle⟩ := headers_mem H.rows hj (by omega)
        have hb : (cpOf m0.dmem (ra (off ea 56) j), B (cpOf m0.dmem (ra (off ea 56) j))) ∈ a.all B m0.dmem ea :=
          List.mem_append_right _ hmem
        have hbd := notin_of_pfx (List.prefix_refl (a.lane ++ ups a.pg a.np ++ a.buf ++ a.urFreed ++
          runAll B m0.dmem (off ea 56))) V.nodup hmem
        have hw : Within (off (off (cpOf m0.dmem (ra (off ea 56) j)) (24 * i)) o) 8
            (cpOf m0.dmem (ra (off ea 56) j)) (B (cpOf m0.dmem (ra (off ea 56) j))) := by
          rw [off, off, add_add_ofNat]
          exact within_add (V.blk hb).2.2 (by omega) (by decide)
        exact wordOf_eq_of fun t ht ↦
          have hin := hw.inRange (V.blk hb).2.2 ht
          (hso _ fun h ↦ V.blk_off hb hin (hslot _ h)).trans (I1.tail.get_blk V P hb hbd hin)
    exact ⟨(hm.regs _ _ hdi2).trans hdi, hhead.2 H.rows, hhead.1⟩
  -- `60`: the end
  rw [sl_len (by omega), Nat.add_assoc] at hpc3
  obtain ⟨S4, x4, hx4, rfl, hmem4, hrsp4, hsv4⟩ := xEnd
  have hwf : (FE hF m0 st3.data [] 0).WF := wf0 ⟨V.frm_mapped (T3.kept P), V.frm_noWrap⟩
  have hm : Match (FE hF m0 st3.data [] 0) nS st3.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨T3.rsp.trans frm8.symm, trivial⟩ trivial trivial trivial
  have hcov : Cover hF m0 st3 S4 := Cover.of fun r hr ↦ by
    cases r <;> first
      | exact absurd hr (by decide)
      | exact .inl ⟨2896, List.mem_cons_self⟩
      | exact .inl ⟨2904, .tail _ List.mem_cons_self⟩
      | exact .inl ⟨2912, .tail _ (.tail _ List.mem_cons_self)⟩
      | exact .inl ⟨2920, .tail _ (.tail _ (.tail _ List.mem_cons_self))⟩
      | exact .inl ⟨2928, .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))⟩
      | exact .inl ⟨2936, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))⟩
  exact ret_done V P hdk T3 (rest := []) (sl_in hp (by omega) (by decide)) hx4 hwf hm hmem4 hrsp4 hsv4 hcov hpc3

include V P H in
/-- **The end that the error exits share**: from `25`, the lanes' `Vec` in RCX with some capacity, or from `28` with
none, the execution in R14 and the number of unconstrained reads in R15, the code gives `a.all` back and returns. -/
theorem free_run (hp : Placed pe k) (hp2 : Placed code1.code k2) (hdk : DfKept) (hS : Sf + 48 ≤ S)
    (hfree : FreeSpec rt Sf) (hd : st.data = mp) (hdf : mp.df = false) (h14 : mp.regs.get64 .r14 = ea)
    (h15 : mp.regs.get64 .r15 = BitVec.ofNat 64 a.urLen)
    (hpc : (a.lanesCap ≠ 0 ∧ mp.regs.get64 .rcx = v ∧ st.pc = Host.addrOf (k + 25)) ∨
      (a.lanesCap = 0 ∧ st.pc = Host.addrOf (k + 28))) :
    Eventually (step1 Host.exe) (Done hF rt S σ (a.all B m0.dmem ea) m0) st := by
  subst hd
  have hSf : Sf ≤ S := by omega
  have I0 : HI rt S σ a B ea m0 st.data [] st :=
    ⟨⟨P.rsp, hdf, ⟨σ, Frame.refl P.pre, rfl⟩, List.nil_prefix, HoleKept.refl _⟩, fun _ _ ↦ rfl, h15⟩
  have rest : ∀ st', HI rt S σ a B ea m0 st.data a.lane st' → st'.data.regs.get64 .r14 = ea →
      st'.pc = Host.addrOf (k + 28) →
      Eventually (step1 Host.exe) (Done hF rt S σ (a.all B m0.dmem ea) m0) st' := fun st' I' h14' hpc' ↦
    pages_step V P H hp hdk hSf hfree I' h14' hpc' fun st1 I1 hbx1 hpc1 ↦
      buf_step V P H hp hdk hSf hfree I1 hbx1 hpc1 fun st2 I2 h142 hpc2 ↦
        reads_step V P H hp hdk hSf hfree I2 h142 hpc2 fun st3 I3 h143 hpc3 ↦
          trace_step V P H hp hp2 hdk hS hfree I3 h143 hpc3
  rcases hpc with ⟨hc, hcx, hpc⟩ | ⟨hc, hpc⟩
  · exact lane_step V P H hp hdk hSf hfree I0 hcx h14 hc hpc rest
  · exact rest st (by rw [show a.lane = [] from ite_eq_left hc]; exact I0) h14 hpc

end

end

end ProverX64V3Clmul.Shim.ProveExec
