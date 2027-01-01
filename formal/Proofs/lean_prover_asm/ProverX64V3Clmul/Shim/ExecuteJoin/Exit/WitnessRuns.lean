import ProverX64V3Clmul.Shim.ExecuteJoin.Exit.Areas
import ProverAsm.Heavy

/-!
# The entry's own code after `cpu::execute::execute`: the blocks that free the witness (x86-64)

Each `wN` is the block of the code from directive `N` of the first copy, run by the symbolic executor. `Loop` has the two copies of the loop, one after a run and one after a fault; the blocks from 73 on are of both. Region 0 is the frame; region 1 is `free`'s GOT slot, the element of the witness, or the column.
-/

namespace ProverX64V3Clmul.Shim.ExecuteExit

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Shim.ProveExec.Sites (callOk gotS regS)
open ProverX64V3Clmul.Shim.Drop.Trace (sl Runs)

/-- The start of a block of the frame alone. -/
abbrev s0 : SState := init [976] [(.rsp, .ptr 0 0)]

/-- The start of a block that reads `free`'s GOT slot. -/
abbrev sG : SState := init [976, 8] [(.rsp, .ptr 0 0)] [] [] [(.label "free@GOTPCREL", 1, 0)]

/-- **The two copies of the loop that frees the witness**: after a return of `execute` with a run (68 to 120), and after one with a fault (177 to 237). -/
inductive Loop
  | run
  | fault

/-- The directive of this copy that stands where `j` stands in the first. -/
def Loop.i : Loop → Nat → Nat
  | .run, j => j
  | .fault, 73 => 189 | .fault, 77 => 193 | .fault, 83 => 199 | .fault, 85 => 201 | .fault, 86 => 203 | .fault, 87 => 204 | .fault, 92 => 209 | .fault, 95 => 212 | .fault, 99 => 216
  | .fault, 102 => 219 | .fault, 103 => 221 | .fault, 104 => 222 | .fault, 106 => 224 | .fault, 109 => 227 | .fault, 110 => 229 | .fault, 111 => 230 | .fault, 115 => 231 | .fault, 118 => 234
  | .fault, 119 => 236 | .fault, 120 => 237 | .fault, _ => 0

/-- The label of this copy that stands where the first has the label `j`. -/
def Loop.lab : Loop → Nat → Label
  | .run, 9 => ".LLeanvmProverExecute_9" | .run, 10 => ".LLeanvmProverExecute_10" | .run, 12 => ".LLeanvmProverExecute_12" | .run, 14 => ".LLeanvmProverExecute_14"
  | .run, 15 => ".LLeanvmProverExecute_15" | .run, 17 => ".LLeanvmProverExecute_17" | .run, 20 => ".LLeanvmProverExecute_20" | .run, _ => ".LLeanvmProverExecute_22"
  | .fault, 9 => ".LLeanvmProverExecute_39" | .fault, 10 => ".LLeanvmProverExecute_40" | .fault, 12 => ".LLeanvmProverExecute_42" | .fault, 14 => ".LLeanvmProverExecute_44"
  | .fault, 15 => ".LLeanvmProverExecute_45" | .fault, 17 => ".LLeanvmProverExecute_47" | .fault, 20 => ".LLeanvmProverExecute_49" | .fault, _ => ".LLeanvmProverExecute_51"

/-- The directives of the block before a call of `free`: the second copy has a `vzeroupper` there. -/
def Loop.z : Loop → Nat
  | .run => 1
  | .fault => 2

/-- The register of the element. -/
def Loop.e : Loop → Reg64
  | .run => .r12
  | .fault => .rbx

/-- The register of the number of columns left. -/
def Loop.n : Loop → Reg64
  | .run => .r14
  | .fault => .r12

/-- The register of the column. -/
def Loop.v : Loop → Reg64
  | .run => .rbx
  | .fault => .r14

/-- The place in the frame of the witness's length. -/
def Loop.oLen : Loop → Nat
  | .run => 8
  | .fault => 24

/-- The place in the frame of the witness's address. -/
def Loop.oPtr : Loop → Nat
  | .run => 24
  | .fault => 8

/-- The start of a block that reads the element of the witness. -/
abbrev sE (L : Loop) : SState := init [976, 48] [(.rsp, .ptr 0 0), (L.e, .ptr 1 0)]

/-- The start of a block that reads the column 8 bytes before its register. -/
abbrev sC (L : Loop) : SState := init [976, 24] [(.rsp, .ptr 0 0), (L.v, .ptr 1 8)]

/-- The test of the word at `o` of region `r`. -/
abbrev zr (r o : Nat) : SBool := .cmp .eq .W64 (.load r o 8) (.lit 0)

/-- The element's address, as the code computes it. -/
abbrev elemOff : Sym := .bin .shl .W64 (.bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .r13) (.lit 2))) (.lit 4)

theorem w68 : Runs (sl ec 68 2) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧ x = .cond (zr 0 8) (Loop.run.lab 20) ∧ S'.mem = [] := by
  decide +kernel

theorem w70 : Runs (sl ec 70 3) sG fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .jump (Loop.run.lab 10) ∧ S'.mem = [] ∧ S'.reg .r13 = some (.lit 0) ∧ S'.reg .rbp = some (.load 1 0 8) := by
  decide +kernel

theorem w73 (L : Loop) : Runs (sl ec (L.i 73) 4) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .cond (.cmp .eq .W64 (.bin .add .W64 (.reg .r13) (.lit 1)) (.load 0 L.oLen 8)) (L.lab 20) ∧ S'.mem = [] ∧ S'.reg .r13 = some (.bin .add .W64 (.reg .r13) (.lit 1)) ∧ keepB s0 [.rbp] S' = true := by
  cases L <;> decide +kernel

theorem w77 (L : Loop) : Runs (sl ec (L.i 77) 6) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .fall ∧ S'.mem = [] ∧ S'.reg .rax = some elemOff ∧ S'.reg .rcx = some (.load 0 L.oPtr 8) ∧ S'.reg L.e = some (.bin .add .W64 (.load 0 L.oPtr 8) elemOff) ∧ keepB s0 [.rbp, .r13] S' = true := by
  cases L <;> decide +kernel

/-- The start of the test of the name's capacity. -/
abbrev sN (L : Loop) : SState := init [976, 48] [(.rsp, .ptr 0 0), (L.e, .ptr 1 0)] [] [] [(.bin .add .W64 (.reg .rcx) (.reg .rax), 1, 0)]

theorem w83 (L : Loop) : Runs (sl ec (L.i 83) 2) (sN L) fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .cond (zr 1 0) (L.lab 12) ∧ S'.mem = [] ∧ keepB (sN L) [.rbp, .r13, L.e] S' = true := by
  cases L <;> decide +kernel

theorem w85 (L : Loop) : Runs (sl ec (L.i 85) L.z) (sE L) fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .fall ∧ S'.mem = [] ∧ S'.reg .rdi = some (.load 1 8 8) ∧ keepB (sE L) [.rbp, .r13, L.e] S' = true := by
  cases L <;> decide +kernel

theorem w87 (L : Loop) : Runs (sl ec (L.i 87) 5) (sE L) fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .cond (.cmp .eq .W64 (.bin .and .W64 (.load 1 40 8) (.load 1 40 8)) (.lit 0)) (L.lab 17) ∧ S'.mem = [] ∧ S'.reg .r15 = some (.load 1 32 8) ∧ S'.reg L.n = some (.load 1 40 8) ∧
    keepB (sE L) [.rbp, .r13, L.e] S' = true := by
  cases L <;> decide +kernel

theorem w92 (L : Loop) : Runs (sl ec (L.i 92) 2) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .jump (L.lab 15) ∧ S'.mem = [] ∧ S'.reg L.v = some (.bin .add .W64 (.reg .r15) (.lit 8)) ∧ keepB s0 [.rbp, .r13, L.e, .r15, L.n] S' = true := by
  cases L <;> decide +kernel

theorem w95 (L : Loop) : Runs (sl ec (L.i 95) 4) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .cond (.cmp .eq .W64 (.bin .sub .W64 (.reg L.n) (.lit 1)) (.lit 0)) (L.lab 17) ∧ S'.mem = [] ∧ S'.reg L.v = some (.bin .add .W64 (.lit 24) (.reg L.v)) ∧
    S'.reg L.n = some (.bin .sub .W64 (.reg L.n) (.lit 1)) ∧ keepB s0 [.rbp, .r13, L.e, .r15] S' = true := by
  cases L <;> decide +kernel

theorem w99 (L : Loop) : Runs (sl ec (L.i 99) 3) (sC L) fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .cond (zr 1 0) (L.lab 14) ∧ S'.mem = [] ∧ keepB (sC L) [.rbp, .r13, L.e, .r15, L.n, L.v] S' = true := by
  cases L <;> decide +kernel

theorem w102 (L : Loop) : Runs (sl ec (L.i 102) L.z) (sC L) fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .fall ∧ S'.mem = [] ∧ S'.reg .rdi = some (.load 1 8 8) ∧ keepB (sC L) [.rbp, .r13, L.e, .r15, L.n, L.v] S' = true := by
  cases L <;> decide +kernel

theorem w104 (L : Loop) : Runs (sl ec (L.i 104) 1) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .jump (L.lab 14) ∧ S'.mem = [] ∧ keepB s0 [.rbp, .r13, L.e, .r15, L.n, L.v] S' = true := by
  cases L <;> decide +kernel

theorem w106 (L : Loop) : Runs (sl ec (L.i 106) 3) (sE L) fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .cond (zr 1 24) (L.lab 9) ∧ S'.mem = [] ∧ keepB (sE L) [.rbp, .r13, .r15] S' = true := by
  cases L <;> decide +kernel

theorem w109 (L : Loop) : Runs (sl ec (L.i 109) L.z) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .fall ∧ S'.mem = [] ∧ S'.reg .rdi = some (.reg .r15) ∧ keepB s0 [.rbp, .r13] S' = true := by
  cases L <;> decide +kernel

theorem w111 (L : Loop) : Runs (sl ec (L.i 111) 1) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .jump (L.lab 9) ∧ S'.mem = [] ∧ keepB s0 [.rbp, .r13] S' = true := by
  cases L <;> decide +kernel

theorem w115 (L : Loop) : Runs (sl ec (L.i 115) 3) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧ x = .cond (zr 0 32) (L.lab 22) ∧ S'.mem = [] := by
  cases L <;> decide +kernel

theorem w118 (L : Loop) : Runs (sl ec (L.i 118) L.z) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧ x = .fall ∧ S'.mem = [] ∧ S'.reg .rdi = some (.load 0 L.oPtr 8) := by
  cases L <;> decide +kernel

/-- The calls of `free`. -/
theorem wCalls (L : Loop) : (∀ i ∈ [86, 103, 110], callOk ec (L.i i) (regS .rbp "free") "free" = true) ∧ callOk ec (L.i 119) (gotS "free@GOTPCREL" "free") "free" = true := by
  cases L <;> decide +kernel

/-- The labels: each with its directive. -/
theorem wLabels (L : Loop) : ∀ p ∈ [(73, 9), (77, 10), (87, 12), (95, 14), (99, 15), (106, 17), (115, 20), (120, 22)], ec[L.i p.1]? = some (.label (L.lab p.2)) := by
  cases L <;> decide +kernel

/-- The directive after each call of `free`. -/
theorem Loop.after [Host] {k : Nat} (L : Loop) : ∀ i ∈ [86, 103, 110, 119], Host.addrOf (k + L.i i + 1) = Host.addrOf (k + L.i (i + 1)) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  cases L <;> exact ⟨rfl, rfl, rfl, rfl⟩

end ProverX64V3Clmul.Shim.ExecuteExit
