module

public import ProverX64V3Clmul.Shim.ProgramNew.Kit
public import ProverAsm.Runtime.LibcWitness.Bcmp

/-!
# `Program::new`'s jumps through its tables

`jt_entry`: at a cut whose dirty ranges are the frame's, `TABLES`' or born regions' (`DirtyOk`), the
`i32` entry `j` of a jump table of `jumpTables` reads as at the entry, and the table's address plus
its sign extension is target `j`'s (`JumpTablesOk`). `load32`: a 4-byte load is that word. The
argument is `Shim/Dispatch.jump_target`'s, over `ProgramNewPre`'s tables: the encode loop's jump
through `.LJTI188_0` and the check's through `.LJTI188_1` both use it.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64

set_option Elab.async false

@[expose] public section

/-- A 4-byte load is the word `wordOf` reads. -/
theorem load32 [Kraken.Labels] (env : Env) (r off : Nat) :
    env.load r off 4 = BitVec.ofNat 64 (wordOf env.mem0 (env.base r + BitVec.ofNat 64 off) 4) := by
  rw [Env.load, ofBytes_natCast, BitVec.ofInt_natCast, LibcWitness.wordOf_eq_ofBytes]
  congr 3
  funext i
  rw [addr_add]

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **A jump table's entry**: at a cut whose dirty ranges are `DirtyOk`, entry `j` of the table `t`
is the `i32` `v` it was at the entry, the table's address plus `v` target `j`'s. -/
theorem jt_entry (hr : r.Ok rt S) (hS : fsz ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S c P g st) (hc : DirtyOk c = true) (h23 : g 23 = addrOf gPowTablesLabel)
    {t : Label × List Label} (ht : t ∈ jumpTables) {j : Nat} (hj : j < t.2.length) :
    ∃ v : BitVec 32,
      wordOf st.data.dmem ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 (4 * j)) 4 = v.toNat ∧
      (Kraken.label! t.1).toBitVec + v.signExtend 64 = (Kraken.label! t.2[j]).toBitVec := by
  have hpre := hr.2
  obtain ⟨-, -, hap, -, hjt⟩ := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht
  obtain ⟨v, hbytes, hv⟩ := hjt j hj
  refine ⟨v, ?_, hv⟩
  have hw := wordAt_of_digits (d := r.m0.dmem)
    (a := (Kraken.label! t.1).toBitVec + BitVec.ofNat 64 (4 * j)) (n := 4) (v := v.toNat)
    (by simpa using v.isLt) fun i hi ↦
      (hbytes i (by simpa using hi)).trans (by
        simp only [List.getElem_map, List.getElem_range, Option.some.injEq]
        apply UInt8.toNat.inj
        simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
        omega)
  rw [← hw.2]
  refine wordOf_eq fun i hi ↦ ?_
  rw [addr_add]
  have hi' : 4 * j + i < 4 * t.2.length := by omega
  refine mine_kept hpre hS hA hc (jt_safe hpre ht hi').1 fun h ↦ ?_
  refine not_inRegions_of hap hi' ⟨tablesRegion, List.mem_cons_self, ?_⟩
  rw [h23] at h
  exact h

end

end

end ProverX64V3Clmul.Shim.ProgramNew
