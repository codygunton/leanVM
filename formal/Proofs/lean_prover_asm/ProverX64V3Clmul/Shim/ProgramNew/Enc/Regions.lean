module

public import ProverX64V3Clmul.Shim.ProgramNew.Enc.Facts
public import ProverX64V3Clmul.Shim.ProgramNew.Enc.Dispatch

/-!
# The regions of the encode loop's cuts

Every byte of a region of a cut of the loop is the frame's, one the function only reads (`Mine`),
or a live block's (`RegOk`): the base regions (`base_regOk`), the instruction (region `11`, in the
compiled program's `prog` buffer, `instr_mine`). Such a byte is none of the runtime's
(`regOk_not_own`) and not on a callee's stack (`regOk_not_scratch`). `ProgramNewPre`'s parts by
name (`pre_tables`, `pre_consts`, `pre_compiled`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Enc

open ProverAsm.Commit.X64 (toNat_sub_ofNat)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Shim.DecodeOp (byteAt u32At u64At derefIdx OpAt)
open ProverAsm.Model.Execute (Op RHint)
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {cbs : List UInt8} {prog : List Op}
  {hints : List (Nat × List RHint)} {cbl : List HeapBlock} {m0 : MachineData}

/-! ## `ProgramNewPre`'s parts -/

/-- The objects the precondition places. -/
abbrev objsOf (m0 : MachineData) (cbl : List HeapBlock) : List (BitVec 64 × Nat) :=
  [(reg m0 .rdi, 216), (reg m0 .rsi, 128)] ++ cbl

theorem pre_compiled (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) :
    cbl = compiledBlocks cbs (restrict m0.dmem cbl) ∧
      CompiledAt (restrict m0.dmem cbl) cbs prog hints :=
  ⟨hpre.2.2.2.2.2.2.1, hpre.2.2.2.2.2.2.2.1⟩

theorem pre_tables (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) :
    TablesOk σ0 m0 S (objsOf m0 cbl) :=
  hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem pre_consts (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) :
    ConstsOk σ0 m0 S (tablesRegion :: objsOf m0 cbl) :=
  hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end

/-! ## A region's bytes -/

/-- A byte of a cut's region: the frame's, one the function only reads, or a live block's. -/
def RegOk (σ0 : RtState) (S : Nat) (m0 : MachineData) (σ : RtState) (a : BitVec 64) : Prop :=
  FrameB m0 a ∨ Mine σ0 S m0 a ∨ ∃ b ∈ σ.live, ∃ i < b.2, a = b.1 + BitVec.ofNat 64 i

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {cbs : List UInt8} {prog : List Op}
  {hints : List (Nat × List RHint)} {cbl : List HeapBlock} {m0 : MachineData}

/-- A region's byte is none of the runtime's. -/
theorem regOk_not_own (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    {σ : RtState} {d : MachineData} (hrt : ProverAsm.Bus.X64.RtAt rt σ0 m0 σ d) {a : BitVec 64}
    (h : RegOk σ0 S m0 σ a) : ¬σ.own a := fun ho => by
  rcases h with hf | hm | ⟨b, hb, i, hi, rfl⟩
  · obtain ⟨hmap, hno, -⟩ := frame_ok hpre hS hf.1 hf.2
    rcases hrt.2.2 _ ho with h | h
    · exact hno h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hmap; cases hmap
  · exact (hrt.2.2 _ ho).elim hm.2.1 hm.not_unm
  · exact hrt.2.1.1.1 b hb i hi ho

/-- A region's byte is not on a callee's scratch stack, the callee entered `fsz` below the entry's
RSP. -/
theorem regOk_not_scratch (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {Sc : Nat}
    (hS : Sc + fsz ≤ S) {σ : RtState} (hnf : NewFrom σ0 m0 σ) {d : MachineData}
    (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {a : BitVec 64} (h : RegOk σ0 S m0 σ a) :
    ¬scratch d Sc a := fun hs => by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h1 : (rspOf d).toNat = (rspOf m0).toNat - fsz := by rw [hrsp, toNat_sub_ofNat (by omega)]
  have h2 : (rspOf d - BitVec.ofNat 64 Sc).toNat = (rspOf m0).toNat - fsz - Sc := by
    rw [toNat_sub_ofNat (by omega), h1]
  unfold scratch at hs
  rw [inRange_iff (by rw [h2]; omega), h2] at hs
  have hr : scratchRet d Sc a := by
    unfold scratchRet
    rw [inRange_iff (by rw [h2]; omega), h2]
    omega
  rcases h with hf | hm | ⟨b, hb, i, hi, rfl⟩
  · obtain ⟨hf1, hf2⟩ := hf
    omega
  · exact hm.2.2 (scratch_call hpre hS hrsp hr)
  · exact live_off_stack hpre hnf hb hi (scratch_call hpre hS hrsp hr)

end


/-! ## The instruction -/

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **`prog`'s buffer is a block of `cbl`**, its elements in it, below `2^63` bytes. -/
theorem prog_block (hr : r.Ok rt S) (hn : 0 < r.prog.length) :
    (BitVec.ofNat 64 (bsWord r.cbs 8 8), 48 * bsWord r.cbs 0 8) ∈ r.cbl ∧ r.prog.length ≤ bsWord r.cbs 0 8 ∧
      48 * bsWord r.cbs 0 8 < 2 ^ 63 ∧
      VecBody (restrict r.m0.dmem r.cbl) 48 8 (OpAt (restrict r.m0.dmem r.cbl)) (bsWord r.cbs 0 8)
        (bsWord r.cbs 8 8) r.prog := by
  have hpre := hr.2
  obtain ⟨hcbl, hcomp⟩ := pre_compiled hpre
  have hvb := hcomp.2.1
  have hcap : bsWord r.cbs 0 8 ≠ 0 := by have := hvb.1; omega
  have hmem : (BitVec.ofNat 64 (bsWord r.cbs 8 8), 48 * bsWord r.cbs 0 8) ∈ r.cbl := by
    rw [hcbl]
    simp [compiledBlocks, vecBlock, hcap]
  have hlive := hpre.2.2.2.2.2.2.2.2.2.1 _ hmem
  exact ⟨hmem, hvb.1, Nat.lt_trans ((pre_rt hpre).2.2.1.2.2 _ hlive).2.2.2.1 (by decide), hvb⟩

/-- **Instruction `pc`'s 48 bytes** are those of `prog`'s buffer from `48 pc`. -/
theorem instr_byte (hr : r.Ok rt S) {pc : Nat} (hpc : pc < r.prog.length) {g : Nat → BitVec 64}
    (h33 : g 33 = BitVec.ofNat 64 (bsWord r.cbs 8 8)) (h35 : g 35 = g 33 + BitVec.ofNat 64 (48 * pc))
    {o : Nat} (ho : o < 48) :
    g 35 + BitVec.ofNat 64 o = BitVec.ofNat 64 (bsWord r.cbs 8 8) + BitVec.ofNat 64 (48 * pc + o) ∧
      48 * pc + o < 48 * bsWord r.cbs 0 8 := by
  obtain ⟨-, hle, -, -⟩ := prog_block hr (by omega)
  rw [h35, h33, Repr.addr_add]
  exact ⟨rfl, by omega⟩

/-- **Instruction `pc`'s bytes are the function's to read**, none of `TABLES`'. -/
theorem instr_mine (hr : r.Ok rt S) {pc : Nat} (hpc : pc < r.prog.length) {g : Nat → BitVec 64}
    (h33 : g 33 = BitVec.ofNat 64 (bsWord r.cbs 8 8)) (h35 : g 35 = g 33 + BitVec.ofNat 64 (48 * pc))
    {o : Nat} (ho : o < 48) :
    Mine r.σ0 S r.m0 (g 35 + BitVec.ofNat 64 o) ∧
      ¬InRange (addrOf gPowTablesLabel) 56 (g 35 + BitVec.ofNat 64 o) := by
  have hpre := hr.2
  obtain ⟨hmem, -, -, -⟩ := prog_block hr (by omega)
  obtain ⟨he, hlt⟩ := instr_byte hr hpc h33 h35 ho
  rw [he]
  refine ⟨cbl_mine hpre hmem hlt, fun hin => ?_⟩
  have hnw := (tables_safe hpre (i := 0) (by omega)).1
  have hnwT : NoWrap (addrOf gPowTablesLabel) 56 := (pre_tables hpre).2.1.1
  unfold NoWrap at hnwT
  rw [inRange_iff hnwT] at hin
  obtain ⟨i, hi, hx⟩ := addr_of_range (b := addrOf gPowTablesLabel) hin.1 hin.2
  refine (tables_safe hpre hi).2 ⟨_, hmem, ?_⟩
  rw [← hx]
  have hnwb := ((pre_rt hpre).2.2.1.2.2 _ (hpre.2.2.2.2.2.2.2.2.2.1 _ hmem)).2.1
  unfold NoWrap at hnwb
  dsimp only at hnwb
  exact (inRange_iff hnwb).mpr (by rw [toNat_add_ofNat _ _ (by omega)]; omega)

end

/-! ## The base regions -/

/-- The base regions and the instruction's, regions `0` to `11` of a loop's cut. -/
abbrev rs12 : List (Nat × Nat) := baseRs ++ [(35, 48)]

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **A byte of a base region or of the instruction** (regions `0` to `11` of a loop's cut): the
frame's or one the function only reads. -/
theorem base_regOk (hr : r.Ok rt S) (hS : fsz ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 r.k r.m0 fsz (Out r.σ0 S r.m0) (Hp r.σ0 r.m0) c P g st (rtRel r.σ0.own))
    (hrs : ∀ i < 12, c.rs[i]? = rs12[i]?) (hl : c.labels = labsIdx) {pc : Nat}
    (hpc : pc < r.prog.length) (h33 : g 33 = BitVec.ofNat 64 (bsWord r.cbs 8 8))
    (h35 : g 35 = g 33 + BitVec.ofNat 64 (48 * pc)) {i : Nat} (hi : i < 12) {b : BitVec 64}
    {n : Nat} (hb : (c.regions g)[i]? = some (b, n)) {o : Nat} (ho : o < n) :
    FrameB r.m0 (b + BitVec.ofNat 64 o) ∨ Mine r.σ0 S r.m0 (b + BitVec.ofNat 64 o) := by
  have hpre := hr.2
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  rw [Cut.regions_get, hrs i hi] at hb
  have hg : ∀ {l : Label} {q q' sz : Nat}, q < 12 → rs12[q]? = some (q', sz) →
      labsIdx.lookup l = some q → g q' = (Kraken.label! l).toBitVec := fun hq hq' hlq =>
    base_ghost hA (by rw [hrs _ hq]; exact hq') (by rw [hl]; exact hlq)
  interval_cases i <;>
    simp only [rs12, baseRs, List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb <;>
    obtain ⟨rfl, rfl⟩ := hb
  · refine .inl ?_
    have h17 := base17 hA
    unfold FrameB
    rw [h17, toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega),
      toNat_sub_ofNat (by omega)]
    exact ⟨by omega, by omega⟩
  · rw [hA.fixed.regs .rdi]; exact .inr (res_mine hpre ho)
  · rw [hA.fixed.regs .rsi]; exact .inr (cp_mine hpre ho)
  · rw [hg (l := gotLabel "calloc") (q := 3) (by omega) rfl (by decide)]
    exact .inr (got_mine (l := "calloc") hpre (by decide) ho)
  · rw [hg (l := gotLabel "malloc") (q := 4) (by omega) rfl (by decide)]
    exact .inr (got_mine (l := "malloc") hpre (by decide) ho)
  · rw [hg (l := gotLabel "free") (q := 5) (by omega) rfl (by decide)]
    exact .inr (got_mine (l := "free") hpre (by decide) ho)
  · rw [hg (l := gotLabel "memcpy") (q := 6) (by omega) rfl (by decide)]
    exact .inr (got_mine (l := "memcpy") hpre (by decide) ho)
  · rw [hg (l := gotLabel "memmove") (q := 7) (by omega) rfl (by decide)]
    exact .inr (got_mine (l := "memmove") hpre (by decide) ho)
  · rw [hg (l := gPowTablesLabel) (q := 8) (by omega) rfl (by decide)]; exact .inr (tables_safe hpre ho).1
  · rw [hg (l := ".LJTI188_0") (q := 9) (by omega) rfl (by decide)]
    exact .inr (jt_safe hpre (t := jumpTables[0]) (List.getElem_mem (by decide))
      (by show o < 4 * 6; omega)).1
  · rw [hg (l := ".LJTI188_1") (q := 10) (by omega) rfl (by decide)]
    exact .inr (jt_safe hpre (t := jumpTables[1]) (List.getElem_mem (by decide))
      (by show o < 4 * 6; omega)).1
  · exact .inr (instr_mine hr hpc h33 h35 ho).1

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Enc
