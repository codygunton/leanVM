module

public import ProverAsm.Bus.X64.LeaveGroups.Step0

/-!
# `leave_groups`: after `malloc`

From `pm` (`pm_step`): `malloc` failed, `handle_error` (a stop entry) through `hErr`; else `memset` of the block's
first `1536 n - 24` bytes, to `ms`, the block's last 24 bytes region 6. From `ms` (`ms_step`): those 24 bytes and
the loop's words, to the first group's head `h`.

A byte of the regions every cut has is data memory at the entry and none of the runtime's (`Inp.cut_base`); a
byte of the rows' block was the runtime's or not data memory (`NewBlk`): the two are apart (`old_new`).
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

sym_walk wMs := run code (jumpTable code) cuts ms.i ms.S

/-- The block's last 24 bytes, `ms`' region 6. -/
def lastS : Sym := .bin .add .W64 (.bin .add .W64 (.var 26) (.var 28)) (.lit 18446744073709551592)

/-- The call of `memset`'s edge to `ms`: the rows' scalars, the block's last 24 bytes. -/
def σMs : List (Nat × Sym) := [(29, .bin .shl .W64 (.var 22) (.lit 6)), (30, lastS)]

/-- The first group's ghosts. -/
def σH : List (Nat × Sym) :=
  [(27, .lit 0), (31, .var 23), (32, .bin .add .W64 (.lit 1360) (.var 26)), (33, .lit 0), (34, .var 26),
    (35, .bin .add .W64 (.var 23) (.var 28))]

theorem pm_err : edgeOk2 [] pm hErr 6 wPm.S0 [] = true := by decide +kernel

theorem pm_call : callOk2 σMs [] [] pm ms 6 wPm.S1 [(0, 0, 256)] [] [] = true := by decide +kernel

theorem ms_edge : edgeOk2 σH ms h 6 wMs.S0 [(0, 0, 256), (6, 0, 24)] = true := by decide +kernel

/-- After `memset`: the ghosts, the rows' block, the groups' bytes as at the entry. -/
def PMs [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (ly : Layer) (b : LayerBufs)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ Konst ly b g ∧ g 30 = g 26 + BitVec.ofNat 64 (1536 * nG ly - 24) ∧ BlkInv rt σ0 m0 ly g d ∧
    GrpKept m0 b d

/-- At group `gi`'s head: `Base`, the group's ghosts, the rows below `64 gi` written. -/
def PH [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (ly : Layer) (b : LayerBufs)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ0 m0 ly b g d ∧ ∃ gi, gi < nG ly ∧ Loop b gi g ∧ RowsBelow ly d.dmem (g 26) (64 * gi)

end

public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {ly : Layer} {b : LayerBufs} {m0 d : MachineData}
  {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

omit [Host] in
/-- A byte of data memory at the entry, none of the runtime's, is no byte of a block it handed out. -/
theorem old_new {p : BitVec 64} {n : Nat} (h : NewBlk σ0 m0 σ d p n) {i : Nat} (hi : i < n) {a : BitVec 64}
    (hm : (m0.dmem.get? a).isSome) (ho : ¬σ0.own a) : a ≠ p + BitVec.ofNat 64 i := fun he ↦ by
  rcases (h.2.2 i hi).1 with h' | h'
  · exact ho (he ▸ h')
  · unfold Unm at h'; rw [he, Option.isNone_iff_eq_none.mp h'] at hm; cases hm

variable (I : Inp rt S σ0 ly b m0)
include I

/-- **A byte of the regions every cut has**, at a cut: data memory at the entry, not the runtime's, a frame byte or
not the stack's. -/
theorem Inp.cut_base (hS : 256 ≤ S) (hA : AtL k S σ0 m0 c P g st) (hc : StdL c = true) {d' : MachineData}
    {r : Nat} {x : BitVec 64} {n : Nat} (hr : (c.envAt k g d').regions[r]? = some (x, n)) (hr6 : r < 6)
    {i : Nat} (hi : i < n) :
    (m0.dmem.get? (x + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (x + BitVec.ofNat 64 i) ∧
      ((rspOf m0).toNat - 256 ≤ (x + BitVec.ofNat 64 i).toNat ∨ ¬scratchRet m0 S (x + BitVec.ofNat 64 i)) := by
  rw [stdL_region_eq hA hc hr6] at hr
  exact I.base_facts hS (x := (x, n)) (List.mem_of_getElem? hr) hi

/-- A byte of the frame's first 256 is the stack's. -/
theorem Inp.frame_lim (hS : 256 ≤ S) (hA : AtL k S σ0 m0 c P g st) (hc : StdL c = true) {d' : MachineData}
    {a : BitVec 64} (h : InLim (c.envAt k g d') [(0, 0, 256)] a) : scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := I.stack
  have h256 := rsp_sub (x := rspOf m0) (n := 256) (by omega)
  have hb0 : (c.envAt k g d').regions[0]? = some (rspOf m0 - BitVec.ofNat 64 256, 264) := by
    rw [stdL_region_eq hA hc (by decide)]; rfl
  have hnw : NoWrap (rspOf m0 - BitVec.ofNat 64 256) 256 := by unfold NoWrap; rw [h256]; omega
  have h' := inLim_single hb0 hnw h
  rw [inRange_iff hnw, h256] at h'
  exact I.frame_stack hS (by omega) (by omega)

/-- The groups' bytes across a change of memory only where the entry's runtime owned it, where there was no data
memory or on the stack. -/
theorem Inp.grp_frame (h : GrpKept m0 b d) {d' : MachineData} {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hR : ∀ a, R a → σ0.own a ∨ Unm m0 a ∨ scratchRet m0 S a) :
    GrpKept m0 b d' := by
  intro i hi
  have hx : (b.gp, 1536 * b.gcap) ∈ b.blocks := by
    simp only [LayerBufs.blocks, List.mem_filter]
    exact ⟨by simp, by simp only [decide_eq_true_eq]; omega⟩
  obtain ⟨hm0, hn0, hs0⟩ := I.blk_facts hx hi
  refine (hs _ fun hr ↦ ?_).trans (h i hi)
  rcases hR _ hr with h' | h' | h'
  · exact hn0 h'
  · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm0; cases hm0
  · exact hs0 h'

omit [Host] I in
/-- A byte of ranges among two is in one of them. -/
theorem inLim_two {env : Env} {L : List (Nat × Nat × Nat)} {x y : Nat × Nat × Nat}
    (hL : ∀ q ∈ L, q = x ∨ q = y) {a : BitVec 64} (h : InLim env L a) : InLim env [x] a ∨ InLim env [y] a := by
  obtain ⟨q, hq, rest⟩ := h
  rcases hL q hq with rfl | rfl
  · exact .inl ⟨q, List.mem_singleton_self _, rest⟩
  · exact .inr ⟨q, List.mem_singleton_self _, rest⟩

/-- A callee entered at the frame's base does not take a frame byte or a byte off the stack. -/
theorem Inp.scratch_miss (hSr : Sr + 256 ≤ S) (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 256) {a : BitVec 64}
    (hs : (rspOf m0).toNat - 256 ≤ a.toNat ∨ ¬scratchRet m0 S a) : ¬scratch d Sr a := fun h ↦ by
  obtain ⟨-, h2, h3⟩ := rtPre_callee_scratch I.rt hSr hd h
  rcases hs with hs | hs
  · omega
  · exact hs h2

/-- **From `pm`**: `malloc` failed, `handle_error`; else `memset` of the block's first `1536 n - 24` bytes. -/
theorem Inp.pm_step (hp : Placed code k) (hset : MemsetSpec Sr) (hSr : Sr + 256 ≤ S)
    (hA : AtL k S σ0 m0 pm (PPm rt σ0 m0 ly b) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ Done rt S σ0 ly b m0 st' ∨
      ∃ g', AtL k S σ0 m0 ms (PMs rt σ0 m0 ly b) g' st') st := by
  have hS : 256 ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := I.stack
  obtain ⟨hdf, hK, h22, hgrp, σ1, hrt, hcase⟩ := hA.p
  have hstd : StdL pm = true := by decide
  set E := pm.envAt k g st.data with hE
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wPm ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `malloc` failed: `handle_error`
    have hE' : AtL k S σ0 m0 hErr (fun _ _ ↦ True) (gOf [] E) st' :=
      hA.next (B := hErr) hm hpc (σ := []) (p := 6) (lim := []) pm_err (fresh2_none (by decide))
        (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
        (fun a h ↦ h.elim (fun h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) h)) .inr)
        trivial
    exact At2.walk hp hE' (cuts := cuts) (jt := jumpTable code) wHErr ⟨rfl, trivial⟩
      ⟨fun st'' ⟨_, _, hpc'⟩ ↦ .done _ (.inl (.inr (hpc'.call_stop fun st h ↦ ⟨_, by simp [stopEntries], h⟩))),
        trivial⟩
  · -- `memset`
    have hn0 : g 26 ≠ 0 := fun h0 ↦ by
      have := (zero_test (.var 26) hc.1).mpr h0
      cases this
    obtain ⟨-, hl, hB, hal⟩ := hcase.resolve_left fun h ↦ hn0 h.1
    obtain ⟨hpos, h23, h24, h25, h28, h29⟩ := hK
    have hsz : 1536 * nG ly < 2 ^ 63 := I.size
    have hBnw : (g 26).toNat + 1536 * nG ly ≤ 2 ^ 64 := hB.2.1
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
    have hs1 := hm.sameOutside_within hA.wf (callOk2_within pm_call)
    have hb0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 256, 264) := by
      rw [stdL_region_eq hA hstd (by decide)]; rfl
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 256 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show E.base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hb0]
      exact BitVec.add_zero _
    have hrt1 : RtOk rt σ0 m0 σ1 st1.data :=
      RtOk.write hrt hs1 hk1 fun a h ↦ I.safe_stack hrt (I.frame_lim hS hA hstd h)
    have hrdi : reg st1.data .rdi = g 26 := hm.regs .rdi (.var 26) rfl
    have hrsi : reg st1.data .rsi = 0 := hm.regs .rsi (.lit 0) rfl
    have hrdx : (reg st1.data .rdx).toNat = 1536 * nG ly - 24 := by
      rw [show reg st1.data .rdx = _ from hm.regs .rdx (.bin .add .W64 (.var 28) (.lit 18446744073709551592)) rfl]
      show (g 28 + BitVec.ofNat 64 18446744073709551592).toNat = _
      have h1 : 1536 * nG ly < 2 ^ 64 := by omega
      have h2 : 24 ≤ 1536 * nG ly := by omega
      rw [h28, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
      omega
    -- the frame's bytes are not the block's
    have hfb : ∀ {j}, j < 264 → ∀ {i}, i < 1536 * nG ly →
        rspOf m0 - BitVec.ofNat 64 256 + BitVec.ofNat 64 j ≠ g 26 + BitVec.ofNat 64 i := fun hj _ hi ↦ by
      obtain ⟨hm0, hn0, -⟩ := I.base_facts hS (x := (rspOf m0 - BitVec.ofNat 64 256, 264))
        (by simp [baseRegs]) hj
      exact old_new hB hi hm0 hn0
    have hPc : MemsetPre st1.data ∧ StackOk st1.data Sr ∧ st1.data.df = false := by
      refine ⟨⟨rtPre_callee_stackOk (Sr := 0) I.rt (by omega) hrsp hk0, ?_, ?_, ?_⟩,
        rtPre_callee_stackOk I.rt hSr hrsp hk0, hm.df.trans hdf⟩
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
      fun st2 h ↦ .inr ⟨_, h⟩
    rintro st2 ⟨⟨⟨dm, ⟨_, -, hso, hsav⟩, hsc⟩, hk2⟩, hdf2⟩
    simp only [hrdi, hrdx] at hso
    have hframe := hso.trans hsc
    have hk12 : Kept st.data.dmem st2.data.dmem := hk1.trans hk2
    set g' := gC σMs [] [] E st2.data with hg'
    have h30 : g' 30 = g 26 + BitVec.ofNat 64 (1536 * nG ly - 24) := by
      have e : BitVec.ofNat 64 (1536 * nG ly) + BitVec.ofNat 64 18446744073709551592 =
          BitVec.ofNat 64 (1536 * nG ly - 24) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      show g 26 + g 28 + BitVec.ofNat 64 18446744073709551592 = _
      rw [h28, BitVec.add_assoc, e]
    have h30n : (g' 30).toNat = (g 26).toNat + (1536 * nG ly - 24) := by
      rw [h30, toNat_add_ofNat _ _ (by omega)]
    have hreg : ∀ r < 6, (ms.regions g')[r]? = E.regions[r]? := fun r hr ↦ by
      interval_cases r <;> rfl
    refine ⟨⟨hframe.mono fun a h ↦ .inr (.inl h), fun a h ↦ ?_, fun r x n hr i hi h ↦ ?_, hk2, hsav.1⟩,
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
      show g 26 + g 28 = (ms.envAt k g' st2.data).base 6 + BitVec.ofInt 64 24
      rw [Env.base_eq (b := g' 30) (n := 24) rfl]
      show g 26 + g 28 = g 26 + g 28 + BitVec.ofNat 64 18446744073709551592 + BitVec.ofInt 64 24
      rw [BitVec.add_assoc, show BitVec.ofNat 64 18446744073709551592 + BitVec.ofInt 64 24 = 0#64 from rfl,
        BitVec.add_zero]
    · -- the runtime, across the block's and the stack's bytes
      refine RtOk.write hrt1 hframe hk2 fun a h ↦ ?_
      rcases h with h | h
      · obtain ⟨i, hi, rfl⟩ := hblk h
        exact safe_live (x := (g 26, 1536 * nG ly)) hrt1 (by rw [hl]; exact List.mem_cons_self) (inRange_add hi)
      · exact I.safe_stack hrt1 (rtPre_callee_scratch I.rt hSr hrsp h).2.1
    · -- the groups' bytes
      refine I.grp_frame (I.grp_frame hgrp hs1 fun a h ↦ .inr (.inr (I.frame_lim hS hA hstd h))) hframe
        fun a h ↦ ?_
      rcases h with h | h
      · obtain ⟨i, hi, rfl⟩ := hblk h
        exact (hB.2.2 i hi).1.imp_right .inl
      · exact .inr (.inr (rtPre_callee_scratch I.rt hSr hrsp h).2.1)

/-- **From `ms`**: the block's last 24 bytes and the loop's words, to the first group's head. -/
theorem Inp.ms_step (hp : Placed code k) (hS : 256 ≤ S) (hA : AtL k S σ0 m0 ms (PMs rt σ0 m0 ly b) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtL k S σ0 m0 h (PH rt σ0 m0 ly b) g' st') st := by
  obtain ⟨hdf, ⟨hpos, h23, h24, h25, h28, h29⟩, h30, ⟨σ1, hrt, hl, hB, hn0, hal⟩, hgrp⟩ := hA.p
  have hsz : 1536 * nG ly < 2 ^ 63 := I.size
  have hBnw : (g 26).toNat + 1536 * nG ly ≤ 2 ^ 64 := hB.2.1
  have hstd : StdL ms = true := by decide
  set E := ms.envAt k g st.data with hE
  have hb6 : E.regions[6]? = some (g 30, 24) := rfl
  -- a byte of region 6 is the block's
  have h6 : ∀ a, InLim E [(6, 0, 24)] a → ∃ i < 1536 * nG ly, a = g 26 + BitVec.ofNat 64 i := fun a ha ↦ by
    have hnw : NoWrap (g 30) 24 := by unfold NoWrap; rw [h30, toNat_add_ofNat _ _ (by omega)]; omega
    have h' := inLim_single hb6 hnw ha
    rw [inRange_iff hnw] at h'
    obtain ⟨i, hi, rfl⟩ := addr_of_range h'.1 h'.2
    exact ⟨1536 * nG ly - 24 + i, by omega, by rw [h30, addr_add]⟩
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wMs ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hs := hm.sameOutside_within hA.wf (edgeOk2_within ms_edge)
  have hL : ∀ q ∈ ms.dirty ++ [(0, 0, 256), (6, 0, 24)], q = (0, 0, 256) ∨ q = (6, 0, 24) := by decide
  have hL' : ∀ q ∈ [(0, 0, 256), (6, 0, 24)], q = ((0, 0, 256) : Nat × Nat × Nat) ∨ q = (6, 0, 24) := by decide
  refine .done _ ⟨_, hA.next_out (B := h) hm hpc (σ := σH) (p := 6) (lim := [(0, 0, 256), (6, 0, 24)]) ms_edge
    (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) (fun a ha ↦ ?_)
    ⟨⟨hm.df.trans hdf, ⟨hpos, h23, h24, h25, h28, h29⟩, ?_, ⟨σ1, ?_, hl, hB.kept hk, hn0, hal⟩, ?_⟩,
      0, hpos, ⟨rfl, ?_, ?_, rfl, ?_⟩, fun i hi ↦ absurd hi (by omega)⟩⟩
  · -- the frame's bytes stay dirty; the block's are the heap's
    rcases ha with ha | ha
    · rcases inLim_two hL ha with ha | ha
      · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) (l := [(0, 0, 256)]) (by decide +kernel) ha)
      · obtain ⟨i, hi, rfl⟩ := h6 _ ha
        exact .inr (.inl (hB.2.2 i hi).1)
    · exact .inr (.inl ha)
  · show g 23 + g 28 = _
    rw [h23, h28]
  · -- the runtime, across the frame's and the block's bytes
    refine RtOk.write hrt hs hk fun a ha ↦ ?_
    rcases inLim_two hL' ha with ha | ha
    · exact I.safe_stack hrt (I.frame_lim hS hA hstd ha)
    · obtain ⟨i, hi, rfl⟩ := h6 _ ha
      exact safe_live (x := (g 26, 1536 * nG ly)) hrt (by rw [hl]; exact List.mem_cons_self) (inRange_add hi)
  · refine I.grp_frame hgrp hs fun a ha ↦ ?_
    rcases inLim_two hL' ha with ha | ha
    · exact .inr (.inr (I.frame_lim hS hA hstd ha))
    · obtain ⟨i, hi, rfl⟩ := h6 _ ha
      exact (hB.2.2 i hi).1.imp_right .inl
  · show g 23 = _
    rw [h23, Nat.mul_zero, BitVec.add_zero]
  · show BitVec.ofNat 64 1360 + g 26 = g 26 + BitVec.ofNat 64 (1360 + 1536 * 0)
    rw [BitVec.add_comm]
  · show g 26 = g 26 + BitVec.ofNat 64 (1536 * 0)
    rw [Nat.mul_zero, BitVec.add_zero]

end

end

end ProverAsm.Bus.X64.LeaveGroups
