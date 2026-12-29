module

public import ProverAsm.Layout.FillJob.Block.Ends
public import ProverAsm.Layout.FillJob.Lookups
public import ProverAsm.Commit.X64.LeafHash.Basic

/-!
# The fills' block closures: `TABLES`' buffers

A block changes memory only on its stack and in its frame region (`BlockMem`), so what `FillInv32` says of `TABLES` at
its start holds throughout:

- `stack_byte`: a byte of the stack or the frame region is none of the job's;
- `built_of`: `TABLES`' `Once` word is `0`;
- `tables_buf`: its table `k`'s `2^16` words: their buffer in `TABLES`' word `24 k + 8`, mapped, not wrapping, apart
  from the frame region, its bytes among the buffers `tb`.
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)
open ProverAsm.Model.Witness.Tables (TableKind)
open LeanVM.Protocol.KeccakHash (wordBytes)

@[expose] public section

/-- **The block's memory**: the start's, but on the stack below RSP and in the frame region. -/
def BlockMem (S frameSize : Nat) (m0 : MachineData) (d : DataMem) : Prop :=
  SameOutside m0.dmem d (fun q => scratch m0 S q ∨ InFrameB m0 frameSize q)

section
variable [Kraken.Labels] {S frameSize bufOff : Nat} {kind : TableKind}
  {FrameAt : FillEnv → FillArgs → Nat → MachineData → Prop} {y : FillEnv} {a : FillArgs}
  {tb : List (BitVec 64 × Nat)} {t : Nat} {m0 : MachineData}

/-- **A byte of the stack below RSP or of the frame region is none of the job's.** -/
theorem stack_byte (h : FillBlockPre S frameSize bufOff kind FrameAt y a tb t m0) (hS8 : 8 ≤ S) {p : BitVec 64}
    (hp : scratch m0 S p ∨ InFrameB m0 frameSize p) : ¬ FillBytes kind y a tb p := by
  rcases hp with hp | hp
  · exact h.2.2.2.2.2.2.1 p (.inl (scratchRet_of_scratch hp))
  · exact not_bytes_of_frame h hS8 hp

/-- **A byte the claims read** is the start's. -/
theorem BlockMem.reads (h : FillBlockPre S frameSize bufOff kind FrameAt y a tb t m0) (hS8 : 8 ≤ S) {d : DataMem}
    (hd : BlockMem S frameSize m0 d) {p : BitVec 64} (hp : FillReads kind y a p ∨ InRegions tb p) :
    d.get? p = m0.dmem.get? p :=
  hd p fun hs => stack_byte h hS8 hs (hp.imp_left fillJ_of_reads)

/-- **`TABLES`' `Once` word is `0`.** -/
theorem built_of (h : FillBlockPre S frameSize bufOff kind FrameAt y a tb t m0) (hS8 : 8 ≤ S) {d : DataMem}
    (hd : BlockMem S frameSize m0 d) : WordAt d (addrOf gPowTablesLabel + 48#64) 4 0 := by
  obtain ⟨hmem, hb, -⟩ : FillTables kind y a tb m0.dmem := h.2.1.2.2.2.2.2.2.2.2.1
  have h0 : WordAt m0.dmem (addrOf gPowTablesLabel + 48#64) 4 0 :=
    hmem.2.2.2.elim (fun h3 => absurd (h3.2.symm.trans hb) (by decide)) (·.1)
  refine wordAt_agree h0 fun i hi => hd.reads h hS8 (.inl (fillReads_of_T56 ?_))
  rw [show addrOf gPowTablesLabel + 48#64 + BitVec.ofNat 64 i = addrOf gPowTablesLabel + BitVec.ofNat 64 (48 + i) by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
  exact inRange_off _ (by omega)

/-- **`TABLES`' table `k`**: its buffer, `2^16` words, mapped, not wrapping, apart from the frame region, its bytes
among `TABLES`' buffers. -/
theorem tables_buf (h : FillBlockPre S frameSize bufOff kind FrameAt y a tb t m0) (hS8 : 8 ≤ S) {d : DataMem}
    (hd : BlockMem S frameSize m0 d) {k : Nat} (hk : k < 2) :
    ∃ buf : BitVec 64, UsizeAt d (off (addrOf gPowTablesLabel) (24 * k + 8)) buf.toNat ∧
      Mapped d buf (8 * 2 ^ 16) ∧ NoWrap buf (8 * 2 ^ 16) ∧
      (∀ i < 2 ^ 16, BytesAt d (off buf (8 * i)) (wordBytes (LeanVM.Parameters.g ^ (2 ^ (16 * k) * i)).lane)) ∧
      Apart buf (8 * 2 ^ 16) (Fragment.fragBase m0) (frameSize + 8) ∧
      ∀ i < 8 * 2 ^ 16, InRegions tb (buf + BitVec.ofNat 64 i) := by
  obtain ⟨hmem, hb, rfl⟩ : FillTables kind y a tb m0.dmem := h.2.1.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, h3 | ⟨h0, hbs⟩⟩ := hmem
  · exact absurd (h3.2.symm.trans hb) (by decide)
  obtain ⟨buf, cap, hc, hp, -, hcap, -, hks⟩ := hbs k hk
  have hlen : ((List.range (2 ^ 16)).map fun i ↦ LeanVM.Parameters.g ^ (2 ^ (16 * k) * i)).length = 2 ^ 16 := by
    simp
  have hnw : NoWrap buf (8 * 2 ^ 16) := by have := hks.1; rwa [hlen] at this
  have hbytes := hks.2
  have hin : ∀ i < 8 * 2 ^ 16, InRegions (gPowBlocks m0.dmem) (buf + BitVec.ofNat 64 i) := fun i hi =>
    ⟨_, vec_mem_gPowBlocks h0 hk hc hp, Nat.lt_of_lt_of_le (inRange_off buf hi) (by omega)⟩
  have hsame : ∀ i < 8 * 2 ^ 16, d.get? (buf + BitVec.ofNat 64 i) = m0.dmem.get? (buf + BitVec.ofNat 64 i) :=
    fun i hi => hd.reads h hS8 (.inr (hin i hi))
  have hap := frame_apart_bytes h hS8 (by decide : 0 < 8 * 2 ^ 16) hnw fun i hi => .inr (hin i hi)
  have hbytes' : BytesAt d buf
      (((List.range (2 ^ 16)).map fun i ↦ LeanVM.Parameters.g ^ (2 ^ (16 * k) * i)).flatMap
        LeanVM.Parameters.K.toBytes) :=
    bytesAt_agree hbytes fun i hi => hsame i (by rwa [length_ksBytes, hlen] at hi)
  refine ⟨buf, usizeAt_agree hp fun i hi => hd.reads h hS8 (.inl (fillReads_of_T56 ?_)), fun i hi => ?_, hnw,
    fun i hi => ?_, hap.symm, hin⟩
  · rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_off _ (by omega)
  · have := hbytes' i (by rw [length_ksBytes, hlen]; omega)
    rw [this]; rfl
  · have := bytesAt_ks_word (i := i) hbytes' (by rw [hlen]; exact hi)
    simpa using this

end

/-- **The `Once` word's test** (`testl`, `je`) on a built `TABLES`: it is `0`. -/
theorem once_eval [Kraken.Labels] {env : Env} {r o : Nat}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) 4 0) :
    (SBool.cmp .eq .W32 (.bin .and .W32 (.load r o 4) (.load r o 4)) (.lit 0)).eval env = true := by
  simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply,
    ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) h]
  decide

end

end ProverAsm.Layout.FillJob.Block
