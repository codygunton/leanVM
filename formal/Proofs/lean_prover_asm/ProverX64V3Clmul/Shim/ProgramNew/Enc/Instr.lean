module

public import ProverX64V3Clmul.Shim.ProgramNew.Enc.Regions

/-!
# The instruction's bytes at the encode loop's cuts

At a cut of the loop with region `11` the instruction `pc` (base ghost `35`), a load of region `11`
reads the instruction's bytes in the compiled program's restriction to its blocks (`instrMem`), at
`instrAddr` (`instr_load`), where `prog[pc]` is (`instr_opAt`, `CompiledAt`'s `VecBody`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Enc

open ProverAsm.Commit.X64 (toNat_sub_ofNat)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Shim.DecodeOp (byteAt u32At u64At derefIdx OpAt)
open ProverAsm.Model.Execute (Op RHint)
open ProverX64V3Clmul.Shim.ProgramNew

set_option Elab.async false

@[expose] public section

/-- A load is the word `wordOf` reads at the region's base. -/
theorem env_load [Kraken.Labels] (env : Env) (r off n : Nat) :
    env.load r off n = BitVec.ofNat 64 (wordOf env.mem0 (env.base r + BitVec.ofNat 64 off) n) := by
  rw [Env.load, ofBytes_natCast, BitVec.ofInt_natCast, ProverAsm.Runtime.LibcWitness.wordOf_eq_ofBytes]
  congr 3
  funext i
  rw [ProverAsm.Model.End.Repr.addr_add]

/-- A one-byte word is the byte. -/
theorem wordOf_one (d : DataMem) (a : BitVec 64) : wordOf d a 1 = ((d.get? a).getD 0).toNat := by
  simp [wordOf, BitVec.add_zero]

/-- A word read through bytes that agree, at two addresses. -/
theorem wordOf_congr {d d' : DataMem} {a a' : BitVec 64} {n : Nat}
    (he : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    wordOf d' a' n = wordOf d a n := by
  unfold wordOf
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [he i (List.mem_range.mp hi)]

/-- The compiled program's memory: the entry's, restricted to its blocks. -/
abbrev instrMem (r : Run) : DataMem := restrict r.m0.dmem r.cbl

/-- Instruction `pc`'s address in `prog`'s buffer. -/
abbrev instrAddr (r : Run) (pc : Nat) : BitVec 64 := elemAddr (bsWord r.cbs 8 8) 48 pc

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **Instruction `pc` is `prog[pc]`** in the compiled program's memory. -/
theorem instr_opAt (hr : r.Ok rt S) {pc : Nat} (hpc : pc < r.prog.length) :
    OpAt (instrMem r) (instrAddr r pc) r.prog[pc] :=
  ((prog_block hr (by omega)).2.2.2.2.2.2.2 pc hpc).2

/-- **The instruction's bytes** in memory `d` that holds the bytes the function only reads (off
`TABLES`) as at the entry: the compiled program's. -/
theorem instr_word (hr : r.Ok rt S) {d : DataMem}
    (hkeep : ∀ a, Mine r.σ0 S r.m0 a → ¬InRange (addrOf gPowTablesLabel) 56 a →
      d.get? a = r.m0.dmem.get? a) {pc : Nat}
    (hpc : pc < r.prog.length) {g : Nat → BitVec 64}
    (h33 : g 33 = BitVec.ofNat 64 (bsWord r.cbs 8 8))
    (h35 : g 35 = g 33 + BitVec.ofNat 64 (48 * pc)) {o n : Nat} (hon : o + n ≤ 48) :
    wordOf d (g 35 + BitVec.ofNat 64 o) n =
      wordOf (instrMem r) (instrAddr r pc + BitVec.ofNat 64 o) n := by
  refine wordOf_congr fun i hi => ?_
  obtain ⟨hmem, -, hcap, -⟩ := prog_block hr (by omega)
  obtain ⟨he, hlt⟩ := instr_byte hr hpc h33 h35 (o := o + i) (by omega)
  obtain ⟨hmine, hnt⟩ := instr_mine hr hpc h33 h35 (o := o + i) (by omega)
  have hia : instrAddr r pc + BitVec.ofNat 64 o + BitVec.ofNat 64 i =
      BitVec.ofNat 64 (bsWord r.cbs 8 8) + BitVec.ofNat 64 (48 * pc + o + i) := by
    simp only [instrAddr, elemAddr, Repr.addr_add, Nat.add_assoc]
  show (d.get? (g 35 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) =
    (instrMem r).get? (instrAddr r pc + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
  rw [Repr.addr_add, hkeep _ hmine hnt, he, hia, instrMem, ← Nat.add_assoc,
    restrict_of_mem hmem (i := 48 * pc + o + i) (by dsimp only; omega) (by omega)]

/-- **A load of the instruction's bytes** (region `11`, base ghost `35`) at a cut of the loop reads
the compiled program's memory. -/
theorem instr_load (hr : r.Ok rt S) (hS : fsz ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S c P g st) (hc : DirtyOk c = true) (hl : c.labels = labsIdx)
    (h11 : c.rs[11]? = some (35, 48)) {pc : Nat}
    (hpc : pc < r.prog.length) (h33 : g 33 = BitVec.ofNat 64 (bsWord r.cbs 8 8))
    (h35 : g 35 = g 33 + BitVec.ofNat 64 (48 * pc)) {o n : Nat} (hon : o + n ≤ 48) :
    (c.envAt r.k g st.data).load 11 o n =
      BitVec.ofNat 64 (wordOf (instrMem r) (instrAddr r pc + BitVec.ofNat 64 o) n) := by
  have hpre := hr.2
  have h23 : g 23 = addrOf gPowTablesLabel := base_ghost hA (r := 8) (by
    simp only [DirtyOk, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.2) (by rw [hl]; rfl)
  have hb : (c.envAt r.k g st.data).base 11 = g 35 := by
    refine Env.base_eq (n := 48) ?_
    show (c.regions g)[11]? = _
    rw [Cut.regions_get, h11]
    rfl
  rw [env_load, hb]
  exact congrArg _ (instr_word hr (d := st.data.dmem)
    (fun a hm ht => mine_kept hpre hS hA hc hm (by rw [h23]; exact ht)) hpc h33 h35 hon)

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Enc
