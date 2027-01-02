module

public import ProverAsm.Bus.X64.LeaveGroups.Step1
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LeaveGroups.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.QuaternaryLayerStateLeaveGroups

/-!
# `leave_groups`: after `malloc`

`pm_step`: `malloc` failed, `handle_error` (a refused allocation); else `memset` of the block, to `ms`.
-/

namespace ProverAsm.Bus.X64.LeaveGroups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.LayoutTables
open ProverX64V3Clmul.Bus.QuaternaryLayerStateLeaveGroups
open ProverAsm.Bus.X64.LayoutTables.Tables (Safe RtOk.write safe_live)

set_option Elab.async false

@[expose] public section

sym_walk wPm := run code (jumpTable code) cuts pm.i pm.S

sym_walk wHErr := run code (jumpTable code) cuts hErr.i hErr.S

theorem pm_err : edgeOk2 [] pm hErr 6 wPm.S0 [] = true := by decide +kernel

theorem pm_call : callOk2 σMs [] [] pm ms 6 wPm.S1 [(0, 0, 256)] [] [] = true := by decide +kernel

end

public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {ly : Layer} {b : LayerBufs} {m0 d : MachineData}
  {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
variable (I : Inp rt S σ0 ly b m0)
include I

omit I in
/-- `malloc` failed: `handle_error`, a refused allocation. -/
theorem pm_fail (hp : Placed code k) (hA : AtL k S σ0 m0 pm (PPm rt σ0 m0 ly b) g st) {st' : MachineState}
    (hm : Match (pm.envAt k g st.data) wPm.S0 st'.data) (hpc : st'.pc = Host.addrOf (k + hErr.i)) (href : Host.refuses) :
    Eventually (step1 Host.exe) (fun st' ↦ Done rt S σ0 ly b m0 st') st' := by
  set E := pm.envAt k g st.data with hE
  have hE' : AtL k S σ0 m0 hErr (fun _ _ ↦ True) (gOf [] E) st' :=
    hA.next (B := hErr) hm hpc (σ := []) (p := 6) (lim := []) pm_err (fresh2_none (by decide))
      (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      (fun a h ↦ h.elim (fun h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) h)) .inr)
      trivial
  exact At2.walk hp hE' (cuts := cuts) (jt := jumpTable code) wHErr ⟨rfl, trivial⟩
    ⟨fun st'' ⟨hm', _, hpc'⟩ ↦ .done _ (.inr ⟨.inr ⟨hpc'.1, by rw [show reg st''.data .rdi = _ from hm'.regs .rdi (.lit 8) rfl]; exact (by decide : BitVec.ofNat 64 8 ≠ 0)⟩, href⟩),
      trivial⟩

/-- `memset` of the block's first `1536 n - 24` bytes, to `ms`. -/
theorem Inp.pm_set (hset : MemsetSpec rt Sr) (hSr : Sr + 256 ≤ S)
    (hA : AtL k S σ0 m0 pm (PPm rt σ0 m0 ly b) g st) {st1 : MachineState} (hm : Match (pm.envAt k g st.data) wPm.S1 st1.data)
    (hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 26) (.var 26)) (.lit 0)).eval (pm.envAt k g st.data) = false)
    (hpc : Stop.Ok (pm.envAt k g st.data) k st1 (.call "memset" 31)) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtL k S σ0 m0 ms (PMs rt σ0 m0 ly b) g' st') st1 := by
  have hS : 256 ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := I.stack
  obtain ⟨hdf, hK, h22, hgrp, σ1, hrt, hcase⟩ := hA.p
  have hstd : StdL pm = true := by decide
  set E := pm.envAt k g st.data with hE
  have hn0 : g 26 ≠ 0 := fun h0 ↦ by
    have := (zero_test (.var 26) hc).mpr h0
    cases this
  obtain ⟨-, hl, hB, hal⟩ := hcase.resolve_left fun h ↦ hn0 h.1
  obtain ⟨hpos, h23, h24, h25, h28, h29⟩ := hK
  have hsz : 1536 * nG ly < 2 ^ 63 := I.size
  have hBnw : (g 26).toNat + 1536 * nG ly ≤ 2 ^ 64 := hB.2.1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hh1 := holeKept_of_match hm hA.wf rfl
  have hs1 := hm.sameOutside_within hA.wf (callOk2_within pm_call)
  have hb0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 256, 264) := by
    rw [stdL_region_eq hA hstd (by decide)]; rfl
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 256 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show E.base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb0]
    exact BitVec.add_zero _
  have hrt1 : RtOk rt σ0 m0 σ1 st1.data :=
    RtOk.write hrt hs1 hk1 hh1 fun a h ↦ I.safe_stack hrt (I.frame_lim hS hA hstd h)
  have hrdi : reg st1.data .rdi = g 26 := hm.regs .rdi (.var 26) rfl
  have hrsi : reg st1.data .rsi = 0 := hm.regs .rsi (.lit 0) rfl
  have hrdx : (reg st1.data .rdx).toNat = 1536 * nG ly - 24 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx (.bin .add .W64 (.var 28) (.lit 18446744073709551592)) rfl]
    rw [add_eval]
    show (g 28 + BitVec.ofNat 64 18446744073709551592).toNat = _
    rw [h28, add_m24 (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- the frame's bytes are not the block's
  have hfb : ∀ {j}, j < 264 → ∀ {i}, i < 1536 * nG ly →
      rspOf m0 - BitVec.ofNat 64 256 + BitVec.ofNat 64 j ≠ g 26 + BitVec.ofNat 64 i := fun hj _ hi ↦ by
    obtain ⟨hm0, hn0, -⟩ := I.base_facts hS (x := (rspOf m0 - BitVec.ofNat 64 256, 264))
      (by simp [baseRegs]) hj
    exact old_new hB hi hm0 hn0
  have hPc : MemsetPre st1.data ∧ StackOk st1.data Sr ∧ DataRule rt (CopyMem Sr st1.data) st1.data := by
    refine ⟨⟨rtPre_callee_stackOk_rt (Sr := 0) I.rt (by omega) hrsp hk0, ?_, ?_, ?_⟩,
      rtPre_callee_stackOk_rt I.rt hSr hrsp hk0, .of_data (I.call_rule hS hrsp (hm.df.trans hdf)) (.of_inv hrt1.1.1 fun a ha ho ↦ ?_)⟩
    · show Mapped st1.data.dmem (reg st1.data .rdi) (reg st1.data .rdx).toNat
      rw [hrdi, hrdx]
      exact fun i hi ↦ hk1 _ (hB.1 i (by omega))
    · show NoWrap (reg st1.data .rdi) (reg st1.data .rdx).toNat
      rw [hrdi, hrdx]
      unfold NoWrap
      omega
    · show Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (rspOf st1.data) 8
      rw [hrdi, hrdx, hrsp]
      exact apart_of_pt (by omega) (by decide) fun i hi j hj he ↦ hfb (by omega) (by omega) he.symm
    · rcases ha with ha | ha
      · rw [hrdi, hrdx, inRange_iff (by omega)] at ha
        obtain ⟨i, hi, rfl⟩ := addr_of_range ha.1 (show a.toNat < (g 26).toNat + 1536 * nG ly by omega)
        exact (hB.2.2 i hi).2 ho
      · obtain ⟨hm0, hn0, -⟩ := I.stack_facts (rtPre_callee_stack I.rt hSr hrsp ha).1
        rcases hrt1.2 a ho with h | h
        · exact hn0 h
        · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm0; cases hm0
  have hlt : ∀ {r x n}, E.regions[r]? = some (x, n) → r < 6 := fun hr ↦ by
    have := regions_lt (B := pm.toCut) (g' := g) hr
    have : pm.rs.length = 6 := rfl
    omega
  have hpos6 : ∀ {r x n}, E.regions[r]? = some (x, n) → 0 < n := fun {r x n} hr ↦ by
    rw [stdL_region_eq hA hstd (hlt hr)] at hr
    have hm := List.mem_of_getElem? hr
    simp only [baseRegs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    omega
  have hblk : ∀ {a}, InRange (g 26) (1536 * nG ly - 24) a → ∃ i < 1536 * nG ly, a = g 26 + BitVec.ofNat 64 i :=
    fun {a} ha ↦ by
      rw [inRange_iff (by omega)] at ha
      obtain ⟨i, hi, rfl⟩ := addr_of_range ha.1 (show a.toNat < (g 26).toNat + 1536 * nG ly by omega)
      exact ⟨i, hi, rfl⟩
  refine Eventually.mono (At2.call hA hm hpc hset hPc rfl
    (σ := σMs) (res := []) (resM := []) (p := 6) (lim := [(0, 0, 256)]) (clim := []) (cp := [])
    (Rc := fun a ↦ InRange (g 26) (1536 * nG ly - 24) a ∨ scratch st1.data Sr a) pm_call ?_)
    fun st2 h ↦ ⟨_, h⟩
  rintro st2 ⟨⟨⟨dm, ⟨_, -, hso, hsav⟩, hsc⟩, hk2⟩, hdf2⟩
  simp only [hrdi, hrdx] at hso
  have hframe := hso.trans hsc
  have hh2 : HoleKept st1.data st2.data := HoleKept.of_sameOutside hframe fun a h ↦ by
    rcases h with h | h
    · obtain ⟨i, hi, rfl⟩ := hblk h
      exact hk1 _ (hB.1 i hi)
    · obtain ⟨hm0, hn0, -⟩ := I.stack_facts (rtPre_callee_scratch I.rt hSr hrsp h).2.1
      exact hk0.getRt hn0 hm0
  have hk12 : Kept st.data.dmem st2.data.dmem := hk1.trans hk2
  set g' := gC σMs [] [] E st2.data with hg'
  have h30 : g' 30 = g 26 + BitVec.ofNat 64 (1536 * nG ly - 24) := by
    show lastS.eval E = _
    rw [lastS, add_eval, add_eval]
    show g 26 + g 28 + BitVec.ofNat 64 18446744073709551592 = _
    rw [h28, BitVec.add_assoc, add_m24 (by omega)]
  have h30n : (g' 30).toNat = (g 26).toNat + (1536 * nG ly - 24) := by
    rw [h30, toNat_add_ofNat _ _ (by omega)]
  have hreg : ∀ r < 6, (ms.regions g')[r]? = E.regions[r]? := fun r hr ↦ by
    interval_cases r <;> rfl
  refine ⟨⟨hframe.mono fun a h ↦ .inr (.inl h), fun a h ↦ ?_, fun r x n hr i hi h ↦ ?_, Kept.toRel hk2, hsav.1⟩,
    (fun c hc ↦ by cases hc),
    fresh2_new (B := ms) (p := 6) rfl (by decide) (b := g' 30) (n := 24) rfl (fun i hi ↦ ?_) ?_
      (fun r2 x2 n2 hne hb2 _ ↦ ?_) (fun i hi ↦ ?_),
    (fun q hq ↦ ?_), (fun q hq ↦ by cases hq),
    fun a h ↦ h.elim (fun h ↦ .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by decide +kernel) h))
      (fun h ↦ .inr (.inl h)),
    hdf2, ⟨hpos, h23, h24, h25, h28, shl6_eval (n := .var 22) h22 (by omega)⟩, h30,
    ⟨σ1, ?_, hl, hB.kept hk12, hn0, hal 4 (by decide) (by omega)⟩, ?_⟩
  · -- the call's bytes: the block's or the stack's below the frame
    rcases h with h | h
    · obtain ⟨i, hi, rfl⟩ := hblk h
      exact (hB.2.2 i hi).1.imp_left .inl
    · exact .inl (.inr (rtPre_callee_scratch I.rt hSr hrsp h).1)
  · -- and miss `pm`'s regions
    obtain ⟨hm0, hn0', hs0⟩ := I.cut_base hS hA hstd hr (hlt hr) hi
    rcases h with h | h
    · obtain ⟨j, hj, he⟩ := hblk h
      exact old_new hB hj hm0 hn0' he
    · exact I.scratch_miss hSr hrsp hs0 h
  · -- the block's last 24 bytes: data memory
    rw [h30, addr_add]
    exact hk12 _ (hB.1 _ (by omega))
  · unfold NoWrap; rw [h30n]; omega
  · -- apart from the others
    have hr6 : r2 < 6 := by
      have := regions_lt (B := ms.toCut) (g' := g') hb2
      have : ms.rs.length = 7 := rfl
      omega
    rw [hreg r2 hr6] at hb2
    refine apart_of_pt (by decide) (hpos6 hb2) fun i hi j hj he ↦ ?_
    obtain ⟨hm0, hn0', -⟩ := I.cut_base hS hA hstd hb2 hr6 hj
    rw [h30, addr_add] at he
    exact old_new hB (show 1536 * nG ly - 24 + i < 1536 * nG ly by omega) hm0 hn0' he.symm
  · -- the runtime's or not data memory at the entry
    rw [h30, addr_add]
    rcases (hB.2.2 _ (show 1536 * nG ly - 24 + i < 1536 * nG ly by omega)).1 with h | h
    · exact .inl (.inl h)
    · exact .inr (Option.isNone_iff_eq_none.mp h)
  · -- the alias: the block's end
    rcases hq with _ | ⟨_, ⟨⟩⟩
    show (Sym.bin .add .W64 (.var 26) (.var 28)).eval (ms.envAt k g' st2.data) =
      (ms.envAt k g' st2.data).base 6 + BitVec.ofInt 64 24
    rw [Env.base_eq (b := g' 30) (n := 24) rfl, add_eval, h30]
    show g 26 + g 28 = g 26 + BitVec.ofNat 64 (1536 * nG ly - 24) + BitVec.ofInt 64 24
    rw [h28]
    rw [BitVec.add_assoc, show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add,
      Nat.sub_add_cancel (by omega)]
  · -- the runtime, across the block's and the stack's bytes
    refine RtOk.write hrt1 hframe hk2 hh2 fun a h ↦ ?_
    rcases h with h | h
    · obtain ⟨i, hi, rfl⟩ := hblk h
      exact safe_live (x := (g 26, 1536 * nG ly)) hrt1 (by rw [hl]; exact List.mem_cons_self) (LayoutTables.inRange_add hi)
    · exact I.safe_stack hrt1 (rtPre_callee_scratch I.rt hSr hrsp h).2.1
  · -- the groups' bytes
    refine I.grp_frame (I.grp_frame hgrp hs1 fun a h ↦ .inr (.inr (I.frame_lim hS hA hstd h))) hframe
      fun a h ↦ ?_
    rcases h with h | h
    · obtain ⟨i, hi, rfl⟩ := hblk h
      exact (hB.2.2 i hi).1.imp_right .inl
    · exact .inr (.inr (rtPre_callee_scratch I.rt hSr hrsp h).2.1)


/-- **From `pm`**: `malloc` failed, `handle_error`; else `memset` of the block's first `1536 n - 24` bytes. -/
theorem Inp.pm_step (hp : Placed code k) (hset : MemsetSpec rt Sr) (hSr : Sr + 256 ≤ S)
    (hA : AtL k S σ0 m0 pm (PPm rt σ0 m0 ly b) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ Done rt S σ0 ly b m0 st' ∨
      ∃ g', AtL k S σ0 m0 ms (PMs rt σ0 m0 ly b) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wPm ⟨trivial, rfl, trivial⟩ ?_
  exact ⟨fun st' ⟨hm, hc, hpc⟩ ↦ by
    obtain ⟨σ1, -, hcase⟩ := hA.p.2.2.2.2
    exact (pm_fail hp hA hm hpc (ProverAsm.Runtime.cause_of_null hcase ((zero_test (.var 26) hc.1).mp rfl))).mono fun _ h ↦ .inl h,
    fun st1 ⟨hm, hc, hpc⟩ ↦ (I.pm_set hset hSr hA hm hc.1 hpc).mono fun _ h ↦ .inr h, trivial⟩
end

end

end ProverAsm.Bus.X64.LeaveGroups
