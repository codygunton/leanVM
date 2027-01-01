module

public import ProverAsm.Whir.X64.PcsOpen.OpenPre
public import ProverAsm.Contract.Whir.RecCut
public import ProverAsm.Contract.Prove.Cut
import ProverAsm.Contract.Commit.MerklePre
import ProverAsm.Commit.X64.Keep.RunInit
import ProverAsm.Bus.X64.LayoutTables.Kit

/-!
# `pcs::open` from its entry to the call of the opening

`opening_entry`: the run comes to `open_batch_mixed_whir_stacked` with its whole precondition, or an allocation is refused. `open_kept`: what `pcs::open` needs at its own return is in its frame and its blocks.
-/

namespace ProverAsm.Whir.X64.PcsOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Prove ProverAsm.Contract.Whir ProverAsm.Contract.Whir.PcsOpen
open LeanVM.Parameters LeanVM.Prover
open ProverX64V3Clmul.Whir.PcsOpen (code)

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : PcsOpenArgs} {m0 : MachineData} {σ : RtState} {d : MachineData}
  {g : Nat → BitVec 64} {c : Nat} {ps : List (BitVec 64 × StackPoint)} {p : BitVec 64}

omit [Host] in
theorem slice_pos : ∀ s ∈ queriesSlices, ∀ w ∈ s.2, 0 < w := by decide +kernel

omit [Host] in
/-- Each level of the opening draws a query. -/
theorem levels_queries (h : Whir.Admissible a.μ a.ρ) : ∀ level ∈ openLevels a, 0 < level.queries := fun level hl => by
  have h3 : (openLevels a).map (·.queries) = (slotOf a).2 := (zip_maps (slot_length h)).2.2
  exact slice_pos _ (slot_slices _ (slotIdx_lt h)) _ (h3 ▸ List.mem_map.mpr ⟨level, hl, rfl⟩)

/-- **What `pcs::open` keeps for its return.** -/
theorem open_kept (h0 : PcsEntry rt S σ0 T pool wp tb cell sc a m0) (hlow : Low m0.dmem) (H : OpenStart rt S σ0 a m0 g c ps p d)
    (h : Heap rt σ0 m0 (scratchRet m0 S) [a.oodBlock m0.dmem] (copyBlocks a g c (ps ++ [(p, oodPoint a)])) (copyText a g (ps ++ [(p, oodPoint a)])) σ d) (hit : WordAt d.dmem (tb + addrOf inTaskDtpoffLabel) 1 0) :
    CallKept rt S σ0 T pool wp tb cell sc pcsOpenFrame [a.oodBlock m0.dmem] a.ps m0 σ sc.lines (copyBlocks a g c (ps ++ [(p, oodPoint a)])) d := by
  have C : Ctx rt S σ0 T pool wp tb cell sc a m0 _ _ σ d := ⟨h0, h⟩
  have hE := entryOf h0.pre
  have hst := stk hE
  have ea : ∀ o, o + 48 = 352 ∨ o + 40 = 352 ∨ o + 32 = 352 ∨ o + 24 = 352 ∨ o + 16 = 352 ∨ o + 8 = 352 → arg m0 o = rspOf m0 - BitVec.ofNat 64 (352 - o) := fun o ho => by
    rw [arg, off]
    rcases ho with ho | ho | ho | ho | ho | ho
    · obtain rfl : o = 304 := by omega
      rw [show (BitVec.ofNat 64 352) = BitVec.ofNat 64 48 + BitVec.ofNat 64 304 by decide, ← BitVec.sub_sub, BitVec.sub_add_cancel]
    · obtain rfl : o = 312 := by omega
      rw [show (BitVec.ofNat 64 352) = BitVec.ofNat 64 40 + BitVec.ofNat 64 312 by decide, ← BitVec.sub_sub, BitVec.sub_add_cancel]
    · obtain rfl : o = 320 := by omega
      rw [show (BitVec.ofNat 64 352) = BitVec.ofNat 64 32 + BitVec.ofNat 64 320 by decide, ← BitVec.sub_sub, BitVec.sub_add_cancel]
    · obtain rfl : o = 328 := by omega
      rw [show (BitVec.ofNat 64 352) = BitVec.ofNat 64 24 + BitVec.ofNat 64 328 by decide, ← BitVec.sub_sub, BitVec.sub_add_cancel]
    · obtain rfl : o = 336 := by omega
      rw [show (BitVec.ofNat 64 352) = BitVec.ofNat 64 16 + BitVec.ofNat 64 336 by decide, ← BitVec.sub_sub, BitVec.sub_add_cancel]
    · obtain rfl : o = 344 := by omega
      rw [show (BitVec.ofNat 64 352) = BitVec.ofNat 64 8 + BitVec.ofNat 64 344 by decide, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := H.saved
  rw [ea _ (by decide)] at s1 s2 s3 s4 s5 s6
  refine
    { rsp := H.rsp
      df := H.heap.2.1
      saved := fun r hr => ?_
      ret := ?_
      run := ⟨_, fun _ hb => hb, C.dispatch, fun q hq hs => h.kept q (fun hq' => hq (hq'.imp .inl id)) hs⟩
      inTask := hit
      mem := fun q hq => ?_
      old := fun b hb hl => .inl (Classical.byContradiction fun hn => h.fresh b hb ⟨hl, hn⟩)
      offLines := fun b hb hl => ?_
      own := ⟨fun b hb => h.mem_live hb, H.heap.2.2, fun b hb => C.stack_new hlow (.inl ⟨(h.rtAt.2.1.2.2 b (h.mem_live hb)).2.2.2.2.1, b, hb, rfl, le_rfl⟩)⟩ }
  · simp only [pushed, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ProverAsm.Bus.X64.wordAt_of_usizeAt s1
    · exact ProverAsm.Bus.X64.wordAt_of_usizeAt s2
    · exact ProverAsm.Bus.X64.wordAt_of_usizeAt s3
    · exact ProverAsm.Bus.X64.wordAt_of_usizeAt s4
    · exact ProverAsm.Bus.X64.wordAt_of_usizeAt s5
    · exact ProverAsm.Bus.X64.wordAt_of_usizeAt s6
  · exact ProverAsm.Commit.X64.Keep.retOf_congr (show rspOf { d with regs := m0.regs } = rspOf m0 from rfl) H.ret
  · -- what changed is the heap's, or on the stack
    by_cases hr : InRange (rspOf m0) 8 q
    · obtain ⟨i, hi, rfl⟩ := exists_off (b := (rspOf m0, 8)) hr
      exact H.ret i hi
    refine h.same q fun h' => ?_
    rcases h' with (h1 | h1 | ⟨b, hb, h1⟩) | h1
    · exact hq (.inl (.inr (.inl h1)))
    · exact hq (.inl (.inr (.inr (.inl h1))))
    · exact hq (.inr (.inr ⟨b, List.mem_cons_of_mem _ hb, h1⟩))
    · refine hq (.inl (.inl ?_))
      have e1 := rsp_sub hE (n := S) le_rfl
      have h2 := (scr_iff hE).mp h1
      rw [inRange_iff (by omega)] at hr
      unfold scratch
      rw [inRange_iff (by rw [e1]; omega), e1]
      omega
  · obtain ⟨i, hi, e⟩ := List.mem_map.mp hl
    have h0' : 0 < (lineBlock (sc.lines i)).2 := by rw [e]; exact (h.rtAt.2.1.2.2 b (h.mem_live hb)).2.2.2.2.1
    have hq := C.scratch_still ⟨_, List.mem_flatMap.mpr ⟨i, hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, inRange_self h0'⟩
    exact C.not_new hq ⟨b, hb, by rw [← e]; exact inRange_self h0'⟩

/-- **The one failure of `pcs::open` before it calls the opening**: a refused allocation of its own, or of `grow_one`. Directive 277 is the call. -/
def PcsRefused (k : Nat) (s0 st : MachineState) : Prop := StageStop (ProverAsm.Contract.Prove.Cut.stageOf code k 0 277) s0 st

/-- A call of `malloc` by its name is one of the stage's. -/
theorem malloc_mem {F : List Directive} {k lo hi i : Nat} (h : (i, "malloc@GOTPCREL") ∈ (callsIn F lo hi).map fun c => (c.1, c.2.getD "")) :
    ⟨"malloc", Host.addrOf (k + (i + 1)), (· = 0), ProverAsm.Contract.Prove.Cut.RefusedExit, fun _ _ => True⟩ ∈ (ProverAsm.Contract.Prove.Cut.stageOf F k lo hi).libs :=
  List.mem_filterMap.mpr ⟨_, h, rfl⟩

/-- A callee that is no stop entry is one of the stage's. -/
theorem callee_mem {F : List Directive} {k lo hi : Nat} {l : Label} (h : l ∈ (((callsIn F lo hi).filterMap (·.2)).filter fun l => l ∉ stopEntries ∧ '@' ∉ l.toList).dedup) :
    SubSite.place l ProverX64V3Clmul.Runtime.AllocAbort ∈ (ProverAsm.Contract.Prove.Cut.stageOf F k lo hi).subs := List.mem_map_of_mem h

omit [Host] in
theorem malloc_calls : ∀ i ∈ mallocRets, i - 1 + 1 = i ∧ (i - 1, "malloc@GOTPCREL") ∈ (callsIn code 0 277).map fun c => (c.1, c.2.getD "") := by decide +kernel

omit [Host] in
theorem grow_called : growLabel ∈ (((callsIn code 0 277).filterMap (·.2)).filter fun l => l ∉ stopEntries ∧ '@' ∉ l.toList).dedup := by decide +kernel

/-- The stops of the run are named: each is `PcsRefused`, or the run does not come to it. -/
theorem names_refused {k : Nat} : Names m0 k fun st => PcsRefused k ⟨m0, Host.addrOf k⟩ st ∨ ¬ Reaches ⟨m0, Host.addrOf k⟩ st where
  lost _ h := .inr h
  null i hi d st hN hr hs := by
    obtain ⟨h1, h2⟩ := malloc_calls i hi
    have h3 := malloc_mem (k := k) h2
    rw [h1] at h3
    exact .inl (.lib h3 (Or.symm hs) (hN.answered hr))
  grow c st h1 h2 h3 h4 := .inl (.sub (callee_mem grow_called) h1 h2 ⟨h3, h4⟩)

/-- **The cut at the call of `open_batch_mixed_whir_stacked`**: the opening's whole precondition for the arguments `openArgs`, and what `pcs::open` needs at its own return. -/
def AtOpening (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : PcsOpenArgs) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = Kraken.label! openLabel ∧ ∃ σ b own, OpenPre rt (S - pcsOpenFrame) σ T pool wp tb cell sc b st.data ∧ (∃ g ps, b = openArgs a m0 g ps) ∧ (∀ level ∈ b.levels, 0 < level.queries) ∧ OpenRoom T b st.data.dmem ∧
      CallKept rt S σ0 T pool wp tb cell sc pcsOpenFrame [a.oodBlock m0.dmem] a.ps m0 σ sc.lines own st.data

/-- **`pcs::open` from its entry to the call of `open_batch_mixed_whir_stacked`**: there the opening's whole precondition holds, for the arguments `openArgs`, and what `pcs::open` needs at its own return is kept. The one other end is `Stp`, which contains the refused allocations (`Names`). -/
theorem opening_run {k Sg : Nat} {Stp : MachineState → Prop} (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sg) (hcpy : MemcpySpec rt Sg) (hfree : FreeSpec rt Sg) (hgrow : GrowOnce ProverX64V3Clmul.Runtime.AllocAbort rt Sg growLabel) (hSg : Sg + 336 ≤ S) (hS : 352 ≤ S)
    (h0 : PcsEntry rt S σ0 T pool wp tb cell sc a m0) (hlow : Low m0.dmem) (hpt : 0 < a.point.length) (hn : a.rest.length + 1 < 512) (hStp : Names m0 k Stp) :
    Eventually (step1 Host.exe) (fun st ↦ AtOpening rt S σ0 T pool wp tb cell sc a m0 st ∨ Stp st) ⟨m0, Host.addrOf k⟩ := by
  refine (open_call hp hmal hcpy hfree hgrow hSg hS h0.pre (by omega) hStp).mono fun st h => h.imp_left fun ⟨hpc, g, c, ps, p, H⟩ => ?_
  obtain ⟨σ, h, hpre⟩ := open_pre h0 hlow hpt hn hS H
  exact ⟨hpc, σ, _, _, hpre, ⟨g, _, rfl⟩, levels_queries (entryOf h0.pre).adm, ⟨h0.few, (open_taken h0 h).symm ▸ h0.takenApart⟩, open_kept h0 hlow H h hpre.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1⟩

/-- **`opening_run` with its failure named**: the run comes to the opening's call, or an allocation of `pcs::open` or of `grow_one` is refused. -/
theorem opening_entry {k Sg : Nat} (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sg) (hcpy : MemcpySpec rt Sg) (hfree : FreeSpec rt Sg) (hgrow : GrowOnce ProverX64V3Clmul.Runtime.AllocAbort rt Sg growLabel) (hSg : Sg + 336 ≤ S) (hS : 352 ≤ S)
    (h0 : PcsEntry rt S σ0 T pool wp tb cell sc a m0) (hlow : Low m0.dmem) (hpt : 0 < a.point.length) (hn : a.rest.length + 1 < 512) :
    Eventually (step1 Host.exe) (fun st ↦ AtOpening rt S σ0 T pool wp tb cell sc a m0 st ∨ PcsRefused k ⟨m0, Host.addrOf k⟩ st) ⟨m0, Host.addrOf k⟩ :=
  (eventually_reaches (opening_run hp hmal hcpy hfree hgrow hSg hS h0 hlow hpt hn names_refused)).mono fun _ ⟨h, hr⟩ => h.imp_right fun h => h.resolve_right fun h => h hr

end
end

#guard_axioms opening_entry
#guard_axioms names_refused

end ProverAsm.Whir.X64.PcsOpen
