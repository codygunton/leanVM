module

public import ProverAsm.Contract.Prove.PlacedMore
import ProverAsm.Heavy

/-!
# The six further functions are what a second reader finds in the assembly

Written by `more-gen.py` with the parser of the inventory's second reader, from the pinned assembly. `moreParsed`: the
six functions of `proverFunctionsMore`, 1820 directives. `more_eq`: the ingested list is the same, by the kernel. The
two readers share the names of the functions and the rule that names local labels, as the inventory's do.
-/

namespace ProverAsm.Contract.Prove.PlacedMore

open NativeRustcX64

@[expose] public section

def mapBTreeMap_0 : List Directive := [
  (.label
    "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtNtNtCsgFX3jaOk65H_5alloc11collections5btree3map8BTreeMapjyEECs2L9M1WNSt1a_8verifier"),
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.regOrMem (.mem (.mk (some (.reg .rdi)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W64 (.test (.reg (.low .rbx .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LMapBTreeMap_28"))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r12 .W64)) (.regOrMem (.mem (.mk (some (.reg .rdi)) none (.int64
    8))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r14 .W64)) (.regOrMem (.mem (.mk (some (.reg .rdi)) none (.int64
    16))))))),
  (.instr (.regular .W64 .W64 (.test (.reg (.low .r14 .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LMapBTreeMap_29"))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .rdi .W32)) (.regOrMem (.reg (.low .rdi .W32)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r15 .W64)) (.regOrMem (.mem (.mk (some .rip) none (.sub (.label
    "free@GOTPCREL") .after_current_instruction))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r13 .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LMapBTreeMap_5") .after_current_instruction))))),
  (.align 16 (some 0x90)),
  (.label ".LMapBTreeMap_3"),
  (.instr (.regular .W64 .W64 (.inc (.reg (.low .r12 .W64))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .r13 .W32)) (.imm (.int64 0))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.dec (.reg (.low .r14 .W64))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LMapBTreeMap_35"))),
  (.label ".LMapBTreeMap_5"),
  (.instr (.regular .W64 .W64 (.test (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .rdi .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LMapBTreeMap_8"))),
  (.instr (.regular .W64 .W32 (.movzx (w' := .W16) (.reg (.low .rax .W32)) (.mem (.mk (some (.reg .rdi)) none (.int64
    186)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r12 .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .nc ".LMapBTreeMap_17"))),
  (.label ".LMapBTreeMap_7"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.regOrMem (.reg (.low .rdi .W64)))))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LMapBTreeMap_19") .after_current_instruction))))),
  (.align 16 (some 0x90)),
  (.label ".LMapBTreeMap_8"),
  (.instr (.regular .W64 .W64 (.test (.reg (.low .r12 .W64)) (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LMapBTreeMap_13"))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.and (.reg (.low .rax .W64)) (.imm (.int64 7))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LMapBTreeMap_14"))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .rcx .W32)) (.regOrMem (.reg (.low .rcx .W32)))))),
  (.align 16 (some 0x90)),
  (.label ".LMapBTreeMap_11"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.mem (.mk (some (.reg .rdi)) none (.int64
    192))))))),
  (.instr (.regular .W64 .W64 (.inc (.reg (.low .rcx .W64))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rcx .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .nz ".LMapBTreeMap_11"))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W64 (.sub (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rcx .W64)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r12 .W64)) (.imm (.int64 8))))),
  (.instr (.regular .W64 .W64 (.jcc .nc ".LMapBTreeMap_15"))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LMapBTreeMap_16") .after_current_instruction))))),
  (.label ".LMapBTreeMap_13"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LMapBTreeMap_16") .after_current_instruction))))),
  (.label ".LMapBTreeMap_14"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r12 .W64)) (.imm (.int64 8))))),
  (.instr (.regular .W64 .W64 (.jcc .c ".LMapBTreeMap_16"))),
  (.align 16 (some 0x90)),
  (.label ".LMapBTreeMap_15"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.mem (.mk (some (.reg .rdi)) none (.int64
    192))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.mem (.mk (some (.reg .rcx)) none (.int64
    192))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.mem (.mk (some (.reg .rcx)) none (.int64
    192))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.mem (.mk (some (.reg .rcx)) none (.int64
    192))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.mem (.mk (some (.reg .rcx)) none (.int64
    192))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.mem (.mk (some (.reg .rcx)) none (.int64
    192))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.mem (.mk (some (.reg .rcx)) none (.int64
    192))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.mem (.mk (some (.reg .rcx)) none (.int64
    192))))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.imm (.int64 (-8)))))),
  (.instr (.regular .W64 .W64 (.jcc .nz ".LMapBTreeMap_15"))),
  (.label ".LMapBTreeMap_16"),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r12 .W32)) (.regOrMem (.reg (.low .r12 .W32)))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r13 .W32)) (.regOrMem (.reg (.low .r13 .W32)))))),
  (.instr (.regular .W64 .W32 (.movzx (w' := .W16) (.reg (.low .rax .W32)) (.mem (.mk (some (.reg .rdi)) none (.int64
    186)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r12 .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .c ".LMapBTreeMap_7"))),
  (.align 16 (some 0x90)),
  (.label ".LMapBTreeMap_17"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.regOrMem (.mem (.mk (some (.reg .rdi)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W64 (.test (.reg (.low .rbx .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LMapBTreeMap_41"))),
  (.instr (.regular .W64 .W64 (.inc (.reg (.low .r13 .W64))))),
  (.instr (.regular .W64 .W32 (.movzx (w' := .W16) (.reg (.low .r12 .W32)) (.mem (.mk (some (.reg .rdi)) none (.int64
    184)))))),
  (.instr (.regular .W64 .W64 (.call (.reg (.low .r15 .W64))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W16 (.cmp (.reg (.low .r12 .W16)) (.regOrMem (.mem (.mk (some (.reg .rbx)) none (.int64
    186))))))),
  (.instr (.regular .W64 .W64 (.jcc .nc ".LMapBTreeMap_17"))),
  (.label ".LMapBTreeMap_19"),
  (.instr (.regular .W64 .W64 (.test (.reg (.low .r13 .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LMapBTreeMap_3"))),
  (.instr (.regular .W64 .W64 (.lea (.low .rax .W64) (.mk (some (.reg .rbx)) (some (.mk .r12 .W64)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.imm (.int64 200))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.and (.reg (.low .rcx .W64)) (.imm (.int64 7))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LMapBTreeMap_24"))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .rdx .W32)) (.regOrMem (.reg (.low .rdx .W32)))))),
  (.align 16 (some 0x90)),
  (.label ".LMapBTreeMap_22")]

def mapBTreeMap_1 : List Directive := [
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.regOrMem (.mem (.mk (some (.reg .rax)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rax .W64) (.mk (some (.reg .rbx)) none (.int64 192))))),
  (.instr (.regular .W64 .W64 (.inc (.reg (.low .rdx .W64))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .rdx .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .nz ".LMapBTreeMap_22"))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.sub (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .rdx .W64)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r13 .W64)) (.imm (.int64 8))))),
  (.instr (.regular .W64 .W64 (.jcc .c ".LMapBTreeMap_25"))),
  (.align 16 (some 0x90)),
  (.label ".LMapBTreeMap_26"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (.mk (some (.reg .rax)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (.mk (some (.reg .rax)) none (.int64
    192))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (.mk (some (.reg .rax)) none (.int64
    192))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (.mk (some (.reg .rax)) none (.int64
    192))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (.mk (some (.reg .rax)) none (.int64
    192))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (.mk (some (.reg .rax)) none (.int64
    192))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (.mk (some (.reg .rax)) none (.int64
    192))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.regOrMem (.mem (.mk (some (.reg .rax)) none (.int64
    192))))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rax .W64) (.mk (some (.reg .rbx)) none (.int64 192))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rcx .W64)) (.imm (.int64 (-8)))))),
  (.instr (.regular .W64 .W64 (.jcc .nz ".LMapBTreeMap_26"))),
  (.label ".LMapBTreeMap_25"),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r12 .W32)) (.regOrMem (.reg (.low .r12 .W32)))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .r13 .W32)) (.imm (.int64 0))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.dec (.reg (.low .r14 .W64))))),
  (.instr (.regular .W64 .W64 (.jcc .nz ".LMapBTreeMap_5"))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LMapBTreeMap_35") .after_current_instruction))))),
  (.align 16 (some 0x90)),
  (.label ".LMapBTreeMap_24"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r13 .W64)) (.imm (.int64 8))))),
  (.instr (.regular .W64 .W64 (.jcc .nc ".LMapBTreeMap_26"))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LMapBTreeMap_25") .after_current_instruction))))),
  (.label ".LMapBTreeMap_28"),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .rbx .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .r12 .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .r13 .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .r14 .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .r15 .W64))))),
  (.instr (.regular .W64 .W64 .ret)),
  (.label ".LMapBTreeMap_29"),
  (.instr (.regular .W64 .W64 (.test (.reg (.low .r12 .W64)) (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LMapBTreeMap_35"))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W64 (.and (.reg (.low .rax .W64)) (.imm (.int64 7))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LMapBTreeMap_40"))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .rcx .W32)) (.regOrMem (.reg (.low .rcx .W32)))))),
  (.align 16 (some 0x90)),
  (.label ".LMapBTreeMap_32"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.regOrMem (.mem (.mk (some (.reg .rbx)) none (.int64
    192))))))),
  (.instr (.regular .W64 .W64 (.inc (.reg (.low .rcx .W64))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rcx .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .nz ".LMapBTreeMap_32"))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W64 (.sub (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rcx .W64)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r12 .W64)) (.imm (.int64 8))))),
  (.instr (.regular .W64 .W64 (.jcc .c ".LMapBTreeMap_35"))),
  (.align 16 (some 0x90)),
  (.label ".LMapBTreeMap_34"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.mem (.mk (some (.reg .rbx)) none (.int64
    192))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.mem (.mk (some (.reg .rcx)) none (.int64
    192))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.mem (.mk (some (.reg .rcx)) none (.int64
    192))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.mem (.mk (some (.reg .rcx)) none (.int64
    192))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.mem (.mk (some (.reg .rcx)) none (.int64
    192))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.mem (.mk (some (.reg .rcx)) none (.int64
    192))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.mem (.mk (some (.reg .rcx)) none (.int64
    192))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.regOrMem (.mem (.mk (some (.reg .rcx)) none (.int64
    192))))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.imm (.int64 (-8)))))),
  (.instr (.regular .W64 .W64 (.jcc .nz ".LMapBTreeMap_34"))),
  (.label ".LMapBTreeMap_35"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (.mk (some (.reg .rbx)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W64 (.test (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LMapBTreeMap_38"))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r15 .W64)) (.regOrMem (.mem (.mk (some .rip) none (.sub (.label
    "free@GOTPCREL") .after_current_instruction))))))),
  (.align 16 (some 0x90)),
  (.label ".LMapBTreeMap_37"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r14 .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.call (.reg (.low .r15 .W64))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (.mk (some (.reg .r14)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.test (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .nz ".LMapBTreeMap_37"))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LMapBTreeMap_39") .after_current_instruction))))),
  (.label ".LMapBTreeMap_38"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r14 .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.label ".LMapBTreeMap_39"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .rbx .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .r12 .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .r13 .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .r14 .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .r15 .W64))))),
  (.instr (.regular .W64 .W64 (.jmp (.mem (.mk (some .rip) none (.sub (.label "free@GOTPCREL")
    .after_current_instruction)))))),
  (.label ".LMapBTreeMap_40"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r12 .W64)) (.imm (.int64 8))))),
  (.instr (.regular .W64 .W64 (.jcc .nc ".LMapBTreeMap_34")))]

def mapBTreeMap_2 : List Directive := [
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LMapBTreeMap_35") .after_current_instruction))))),
  (.label ".LMapBTreeMap_41"),
  (.instr (.regular .W64 .W64 (.call (.mem (.mk (some .rip) none (.sub (.label "free@GOTPCREL")
    .after_current_instruction)))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rdi .W64) (.mk (some .rip) none (.sub (.label
    ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.28") .after_current_instruction))))),
  (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label "_RNvNtCskADBYZwJmSU_4core6option13unwrap_failed")
    .after_current_instruction))))),
  (.instr (.regular .W64 .W64 .ud2)),
  (.label ".LMapBTreeMap_43"),
  (.instr (.regular .W64 .W64 .ud2))]

/-- `MapBTreeMap` as the second reader has it. -/
def mapBTreeMap : Program := List.flatten [mapBTreeMap_0, mapBTreeMap_1, mapBTreeMap_2]

def pairDriftsortMain_0 : List Directive := [
  (.label
    "_RINvNtNtNtCskADBYZwJmSU_4core5slice4sort6stable14driftsort_mainTjyENCINvMNtCsgFX3jaOk65H_5alloc5sliceSBZ_7sort_byNCINvXs1o_NtNtNtB1b_11collections5btree3mapINtB1X_8BTreeMapjyEINtNtNtNtB8_4iter6traits7collect12FromIteratorBZ_E9from_iterINtNtNtB2U_8adapters3zip3ZipINtNtNtB1b_3vec9into_iter8IntoIterjEIB4e_yEEE0E0INtB4i_3VecBZ_EECs2L9M1WNSt1a_8verifier"),
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.sub (.reg (.low .rsp .W64)) (.imm (.int64 4096))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rsi .W64)))))),
  (.instr (.regular .W64 .W64 (.shr (.reg (.low .rax .W64)) (.imm8 (.int64 1))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .rsi .W64)))))),
  (.instr (.regular .W64 .W64 (.sub (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rsi .W64)) (.imm (.int64 500000))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .r15 .W32)) (.imm (.int64 500000))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .r15 .W64) (.reg (.low .rsi .W64))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r15 .W64)) (.regOrMem (.reg (.low .rcx .W64)))))),
  (.instr (.regular .W64 .W64 (.cmovcc .be (.low .r15 .W64) (.reg (.low .rcx .W64))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r15 .W64)) (.imm (.int64 49))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rax .W32)) (.imm (.int64 48))))),
  (.instr (.regular .W64 .W64 (.cmovcc .nc (.low .rax .W64) (.reg (.low .r15 .W64))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r15 .W64)) (.imm (.int64 257))))),
  (.instr (.regular .W64 .W64 (.jcc .c ".LPairDriftsortMain_1"))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r14 .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .r14 .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.shr (.reg (.low .rcx .W64)) (.imm8 (.int64 60))))),
  (.instr (.regular .W64 .W8 (.setcc .z (.reg (.low .rcx .W8))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.imm (.int64 9223372036854775801))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r14 .W64)) (.regOrMem (.reg (.low .rdx .W64)))))),
  (.instr (.regular .W64 .W8 (.setcc .c (.reg (.low .rdx .W8))))),
  (.instr (.regular .W64 .W8 (.test (.reg (.low .rcx .W8)) (.regOrMem (.reg (.low .rdx .W8)))))),
  (.instr (.regular .W64 .W64 (.jcc .nz ".LPairDriftsortMain_6"))),
  (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec17capacity_overflow")
    .after_current_instruction))))),
  (.label ".LPairDriftsortMain_1"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.regOrMem (.reg (.low .rsp .W64)))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rcx .W32)) (.imm (.int64 256))))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LPairDriftsortMain_2") .after_current_instruction))))),
  (.label ".LPairDriftsortMain_6"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.regOrMem (.reg (.low .rdi .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r12 .W64)) (.regOrMem (.reg (.low .rsi .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r13 .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.call (.mem (.mk (some .rip) none (.sub (.label "malloc@GOTPCREL")
    .after_current_instruction)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.test (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LPairDriftsortMain_7"))),
  (.label ".LPairDriftsortMain_2"),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r8 .W32)) (.regOrMem (.reg (.low .r8 .W32)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rsi .W64)) (.imm (.int64 65))))),
  (.instr (.regular .W64 .W8 (.setcc .c (.reg (.low .r8 .W8))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label
    "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6stable5drift4sortTjyENCINvMNtCsgFX3jaOk65H_5alloc5sliceSBW_7sort_byNCINvXs1o_NtNtNtB18_11collections5btree3mapINtB1U_8BTreeMapjyEINtNtNtNtBa_4iter6traits7collect12FromIteratorBW_E9from_iterINtNtNtB2R_8adapters3zip3ZipINtNtNtB18_3vec9into_iter8IntoIterjEIB4b_yEEE0E0ECs2L9M1WNSt1a_8verifier")
    .after_current_instruction))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r15 .W64)) (.imm (.int64 256))))),
  (.instr (.regular .W64 .W64 (.jcc .be ".LPairDriftsortMain_4"))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.call (.mem (.mk (some .rip) none (.sub (.label "free@GOTPCREL")
    .after_current_instruction)))))),
  (.label ".LPairDriftsortMain_4"),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 4096))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .rbx .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .r12 .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .r13 .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .r14 .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .r15 .W64))))),
  (.instr (.regular .W64 .W64 .ret)),
  (.label ".LPairDriftsortMain_7"),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rdi .W32)) (.imm (.int64 8))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error")
    .after_current_instruction))))),
  (.label ".LPairDriftsortMain_9"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r14 .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r15 .W64)) (.imm (.int64 256))))),
  (.instr (.regular .W64 .W64 (.jcc .be ".LPairDriftsortMain_11"))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.call (.mem (.mk (some .rip) none (.sub (.label "free@GOTPCREL")
    .after_current_instruction)))))),
  (.label ".LPairDriftsortMain_11"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label "_Unwind_Resume@PLT") .after_current_instruction)))))]

/-- `PairDriftsortMain` as the second reader has it. -/
def pairDriftsortMain : Program := List.flatten [pairDriftsortMain_0]

def sortByClosure0_0 : List Directive := [
  (.label
    "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6shared5pivot11median3_recTjyENCINvMNtCsgFX3jaOk65H_5alloc5sliceSB14_7sort_byNCINvXs1o_NtNtNtB1g_11collections5btree3mapINtB23_8BTreeMapjyEINtNtNtNtBa_4iter6traits7collect12FromIteratorB14_E9from_iterINtNtNtB30_8adapters3zip3ZipINtNtNtB1g_3vec9into_iter8IntoIterjEIB4l_yEEE0E0ECs2L9M1WNSt1a_8verifier"),
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .rbp .W64)))))),
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r14 .W64)) (.regOrMem (.reg (.low .rdx .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.regOrMem (.reg (.low .rsi .W64)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rcx .W64)) (.imm (.int64 8))))),
  (.instr (.regular .W64 .W64 (.jcc .c ".LSortByClosure0_2"))),
  (.instr (.regular .W64 .W64 (.shr (.reg (.low .rcx .W64)) (.imm8 (.int64 3))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r15 .W64)) (.regOrMem (.reg (.low .rcx .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .r15 .W64)) (.imm8 (.int64 6))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rsi .W64) (.mk (some (.reg .rdi)) (some (.mk .r15 .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.imul (some (.reg (.low .r12 .W64))) (.reg (.low .rcx .W64)) (.imm (.int64 112))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rdx .W64) (.mk (some (.reg .rdi)) (some (.mk .r12 .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r13 .W64)) (.regOrMem (.reg (.low .rcx .W64)))))),
  (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label
    "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6shared5pivot11median3_recTjyENCINvMNtCsgFX3jaOk65H_5alloc5sliceSB14_7sort_byNCINvXs1o_NtNtNtB1g_11collections5btree3mapINtB23_8BTreeMapjyEINtNtNtNtBa_4iter6traits7collect12FromIteratorB14_E9from_iterINtNtNtB30_8adapters3zip3ZipINtNtNtB1g_3vec9into_iter8IntoIterjEIB4l_yEEE0E0ECs2L9M1WNSt1a_8verifier")
    .after_current_instruction))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rbp .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rsi .W64) (.mk (some (.reg .rbx)) (some (.mk .r15 .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rdx .W64) (.mk (some (.reg .rbx)) (some (.mk .r12 .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label
    "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6shared5pivot11median3_recTjyENCINvMNtCsgFX3jaOk65H_5alloc5sliceSB14_7sort_byNCINvXs1o_NtNtNtB1g_11collections5btree3mapINtB23_8BTreeMapjyEINtNtNtNtBa_4iter6traits7collect12FromIteratorB14_E9from_iterINtNtNtB30_8adapters3zip3ZipINtNtNtB1g_3vec9into_iter8IntoIterjEIB4l_yEEE0E0ECs2L9M1WNSt1a_8verifier")
    .after_current_instruction))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .r15 .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .r12 .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label
    "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6shared5pivot11median3_recTjyENCINvMNtCsgFX3jaOk65H_5alloc5sliceSB14_7sort_byNCINvXs1o_NtNtNtB1g_11collections5btree3mapINtB23_8BTreeMapjyEINtNtNtNtBa_4iter6traits7collect12FromIteratorB14_E9from_iterINtNtNtB30_8adapters3zip3ZipINtNtNtB1g_3vec9into_iter8IntoIterjEIB4l_yEEE0E0ECs2L9M1WNSt1a_8verifier")
    .after_current_instruction))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .rbp .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r14 .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.label ".LSortByClosure0_2"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (.mk (some (.reg .rdi)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.mem (.mk (some (.reg .rbx)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rcx .W64)))))),
  (.instr (.regular .W64 .W8 (.setcc .c (.reg (.low .rdx .W8))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.mem (.mk (some (.reg .r14)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rsi .W64)))))),
  (.instr (.regular .W64 .W8 (.setcc .c (.reg (.low .rax .W8))))),
  (.instr (.regular .W64 .W8 (.xor (.reg (.low .rax .W8)) (.regOrMem (.reg (.low .rdx .W8)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .rsi .W64)))))),
  (.instr (.regular .W64 .W8 (.setcc .c (.reg (.low .rcx .W8))))),
  (.instr (.regular .W64 .W8 (.xor (.reg (.low .rcx .W8)) (.regOrMem (.reg (.low .rdx .W8)))))),
  (.instr (.regular .W64 .W64 (.cmovcc .nz (.low .rbx .W64) (.reg (.low .r14 .W64))))),
  (.instr (.regular .W64 .W8 (.test (.reg (.low .rax .W8)) (.regOrMem (.reg (.low .rax .W8)))))),
  (.instr (.regular .W64 .W64 (.cmovcc .nz (.low .rbx .W64) (.reg (.low .rdi .W64))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 8))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .rbx .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .r12 .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .r13 .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .r14 .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .r15 .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .rbp .W64))))),
  (.instr (.regular .W64 .W64 .ret))]

/-- `SortByClosure0` as the second reader has it. -/
def sortByClosure0 : Program := List.flatten [sortByClosure0_0]

def sortByClosure02_0 : List Directive := [
  (.label
    "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6shared9smallsort12sort8_stableTjyENCINvMNtCsgFX3jaOk65H_5alloc5sliceSB19_7sort_byNCINvXs1o_NtNtNtB1l_11collections5btree3mapINtB28_8BTreeMapjyEINtNtNtNtBa_4iter6traits7collect12FromIteratorB19_E9from_iterINtNtNtB35_8adapters3zip3ZipINtNtNtB1l_3vec9into_iter8IntoIterjEIB4q_yEEE0E0ECs2L9M1WNSt1a_8verifier"),
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (.mk (some (.reg .rdi)) none (.int64
    16))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.mem (.mk (some (.reg .rdi)) none (.int64
    48))))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r11 .W32)) (.regOrMem (.reg (.low .r11 .W32)))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r9 .W32)) (.regOrMem (.reg (.low .r9 .W32)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rax .W64)) (.regOrMem (.mem (.mk (some (.reg .rdi)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W8 (.setcc .nc (.reg (.low .r11 .W8))))),
  (.instr (.regular .W64 .W8 (.setcc .c (.reg (.low .r9 .W8))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r8 .W32)) (.regOrMem (.reg (.low .r8 .W32)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rcx .W64)) (.regOrMem (.mem (.mk (some (.reg .rdi)) none (.int64
    32))))))),
  (.instr (.regular .W64 .W8 (.setcc .c (.reg (.low .r8 .W8))))),
  (.instr (.regular .W64 .W32 (.shl (.reg (.low .r9 .W32)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rax .W64) (.mk (some (.reg .rdi)) (some (.mk .r9 .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W32 (.shl (.reg (.low .r11 .W32)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rcx .W64) (.mk (some (.reg .rdi)) (some (.mk .r11 .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rbx .W32)) (.regOrMem (.reg (.low .r8 .W32)))))),
  (.instr (.regular .W64 .W32 (.shl (.reg (.low .rbx .W32)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.lea (.low .r10 .W64) (.mk (some (.reg .rdi)) (some (.mk .rbx .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .r10 .W64)) (.imm (.int64 32))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r8 .W32)) (.imm (.int64 3))))),
  (.instr (.regular .W64 .W32 (.shl (.reg (.low .r8 .W32)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.regOrMem (.mem (.mk (some (.reg .rdi)) (some (.mk .rbx
    .W8)) (.int64 32))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r14 .W64)) (.regOrMem (.mem (.mk (some (.reg .rdi)) (some (.mk .r8
    .W8)) (.int64 0))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r11 .W64)) (.regOrMem (.mem (.mk (some (.reg .rdi)) (some (.mk .r11
    .W8)) (.int64 0))))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r14 .W64)) (.regOrMem (.reg (.low .r11 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r15 .W64)) (.regOrMem (.reg (.low .rcx .W64)))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .r15 .W64) (.reg (.low .r10 .W64))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rbx .W64)) (.regOrMem (.mem (.mk (some (.reg .rdi)) (some (.mk .r9
    .W8)) (.int64 0))))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .r15 .W64) (.reg (.low .rax .W64))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .rax .W64) (.reg (.low .r10 .W64))))),
  (.instr (.regular .W64 .W64 (.lea (.low .r8 .W64) (.mk (some (.reg .rdi)) (some (.mk .r8 .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .r10 .W64) (.reg (.low .rcx .W64))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r14 .W64)) (.regOrMem (.reg (.low .r11 .W64)))))),
  (.instr (.regular .W64 .W64 (.cmovcc .nc (.low .rcx .W64) (.reg (.low .r8 .W64))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .r10 .W64) (.reg (.low .r8 .W64))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r8 .W64)) (.regOrMem (.mem (.mk (some (.reg .r10)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r8 .W64)) (.regOrMem (.mem (.mk (some (.reg .r15)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r8 .W64)) (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .r8 .W64) (.reg (.low .r10 .W64))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .r10 .W64) (.reg (.low .r15 .W64))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rax)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rdx)) none (.int64 0))) (.avx (.xmm .mm0))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .r8)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rdx)) none (.int64 16))) (.avx (.xmm .mm0))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .r10)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rdx)) none (.int64 32))) (.avx (.xmm .mm0))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rcx)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rdx)) none (.int64 48))) (.avx (.xmm .mm0))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (.mk (some (.reg .rdi)) none (.int64
    80))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.mem (.mk (some (.reg .rdi)) none (.int64
    112))))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r11 .W32)) (.regOrMem (.reg (.low .r11 .W32)))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r10 .W32)) (.regOrMem (.reg (.low .r10 .W32)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rax .W64)) (.regOrMem (.mem (.mk (some (.reg .rdi)) none (.int64
    64))))))),
  (.instr (.regular .W64 .W8 (.setcc .nc (.reg (.low .r11 .W8))))),
  (.instr (.regular .W64 .W8 (.setcc .c (.reg (.low .r10 .W8))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r8 .W32)) (.regOrMem (.reg (.low .r8 .W32)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rcx .W64)) (.regOrMem (.mem (.mk (some (.reg .rdi)) none (.int64
    96))))))),
  (.instr (.regular .W64 .W8 (.setcc .c (.reg (.low .r8 .W8))))),
  (.instr (.regular .W64 .W32 (.shl (.reg (.low .r10 .W32)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rax .W64) (.mk (some (.reg .rdi)) (some (.mk .r10 .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.imm (.int64 64))))),
  (.instr (.regular .W64 .W32 (.shl (.reg (.low .r11 .W32)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rcx .W64) (.mk (some (.reg .rdi)) (some (.mk .r11 .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rcx .W64)) (.imm (.int64 64))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rbx .W32)) (.regOrMem (.reg (.low .r8 .W32)))))),
  (.instr (.regular .W64 .W32 (.shl (.reg (.low .rbx .W32)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.lea (.low .r9 .W64) (.mk (some (.reg .rdi)) (some (.mk .rbx .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .r9 .W64)) (.imm (.int64 96))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r8 .W32)) (.imm (.int64 3))))),
  (.instr (.regular .W64 .W32 (.shl (.reg (.low .r8 .W32)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.regOrMem (.mem (.mk (some (.reg .rdi)) (some (.mk .rbx
    .W8)) (.int64 96))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r14 .W64)) (.regOrMem (.mem (.mk (some (.reg .rdi)) (some (.mk .r8
    .W8)) (.int64 64))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r11 .W64)) (.regOrMem (.mem (.mk (some (.reg .rdi)) (some (.mk .r11
    .W8)) (.int64 64))))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r14 .W64)) (.regOrMem (.reg (.low .r11 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r15 .W64)) (.regOrMem (.reg (.low .rcx .W64)))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .r15 .W64) (.reg (.low .r9 .W64))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rbx .W64)) (.regOrMem (.mem (.mk (some (.reg .rdi)) (some (.mk .r10
    .W8)) (.int64 64))))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .r15 .W64) (.reg (.low .rax .W64))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .rax .W64) (.reg (.low .r9 .W64))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .r9 .W64) (.reg (.low .rcx .W64))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r14 .W64)) (.regOrMem (.reg (.low .r11 .W64)))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rdi .W64) (.mk (some (.reg .rdi)) (some (.mk .r8 .W8)) (.int64 64))))),
  (.instr (.regular .W64 .W64 (.cmovcc .nc (.low .rcx .W64) (.reg (.low .rdi .W64))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .r9 .W64) (.reg (.low .rdi .W64))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.mem (.mk (some (.reg .r9)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rdi .W64)) (.regOrMem (.mem (.mk (some (.reg .r15)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rdi .W64) (.mk (some (.reg .rdx)) none (.int64 64))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r8 .W64)) (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .r8 .W64) (.reg (.low .r9 .W64))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .r9 .W64) (.reg (.low .r15 .W64))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rax)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rdx)) none (.int64 64))) (.avx (.xmm .mm0))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .r8)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rdx)) none (.int64 80))) (.avx (.xmm .mm0))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .r9)) none (.int64 0))))))]

def sortByClosure02_1 : List Directive := [
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rdx)) none (.int64 96))) (.avx (.xmm .mm0))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rcx)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rdx)) none (.int64 112))) (.avx (.xmm .mm0))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (.mk (some (.reg .rdx)) none (.int64
    64))))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .rcx .W32)) (.regOrMem (.reg (.low .rcx .W32)))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r11 .W32)) (.regOrMem (.reg (.low .r11 .W32)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rax .W64)) (.regOrMem (.mem (.mk (some (.reg .rdx)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W8 (.setcc .nc (.reg (.low .rcx .W8))))),
  (.instr (.regular .W64 .W8 (.setcc .c (.reg (.low .r11 .W8))))),
  (.instr (.regular .W64 .W64 (.cmovcc .nc (.low .rdi .W64) (.reg (.low .rdx .W64))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rdi)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rsi)) none (.int64 0))) (.avx (.xmm .mm0))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.mem (.mk (some (.reg .rdx)) none (.int64
    112))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r8 .W64)) (.regOrMem (.mem (.mk (some (.reg .rdx)) none (.int64
    48))))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .rax .W32)) (.regOrMem (.reg (.low .rax .W32)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .r8 .W64)))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .r9 .W32)) (.imm (.int64 0))))),
  (.instr (.regular .W64 .W64 (.adc (.reg (.low .r9 .W64)) (.imm (.int64 (-1)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .r8 .W64)))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .r10 .W32)) (.imm (.int64 0))))),
  (.instr (.regular .W64 .W64 (.sbb (.reg (.low .r10 .W64)) (.regOrMem (.reg (.low .r10 .W64)))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rbx .W64) (.mk (some (.reg .rdx)) none (.int64 48))))),
  (.instr (.regular .W64 .W64 (.lea (.low .r14 .W64) (.mk (some (.reg .rdx)) none (.int64 112))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .r8 .W64)))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .r14 .W64) (.reg (.low .rbx .W64))))),
  (.instr (.regular .W64 .W32 (.shl (.reg (.low .r11 .W32)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rdi .W64) (.mk (some (.reg .rdx)) (some (.mk .r11 .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rdi .W64)) (.imm (.int64 64))))),
  (.instr (.regular .W64 .W32 (.shl (.reg (.low .rcx .W32)) (.imm8 (.int64 4))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .r14)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rsi)) none (.int64 112))) (.avx (.xmm .mm0))))),
  (.instr (.regular .W64 .W64 (.lea (.low .r8 .W64) (.mk (some (.reg .rdx)) (some (.mk .rcx .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .r9 .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .r10 .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.regOrMem (.mem (.mk (some (.reg .rdx)) (some (.mk .r11
    .W8)) (.int64 64))))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r15 .W32)) (.regOrMem (.reg (.low .r15 .W32)))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r11 .W32)) (.regOrMem (.reg (.low .r11 .W32)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rbx .W64)) (.regOrMem (.mem (.mk (some (.reg .rdx)) (some (.mk .rcx
    .W8)) (.int64 0))))))),
  (.instr (.regular .W64 .W8 (.setcc .nc (.reg (.low .r15 .W8))))),
  (.instr (.regular .W64 .W8 (.setcc .c (.reg (.low .r11 .W8))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .r8 .W64)))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .rcx .W64) (.reg (.low .rdi .W64))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rcx)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rsi)) none (.int64 16))) (.avx (.xmm .mm0))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.regOrMem (.mem (.mk (some (.reg .rdx)) (some (.mk .r9
    .W8)) (.int64 112))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r14 .W64)) (.regOrMem (.mem (.mk (some (.reg .rdx)) (some (.mk .r10
    .W8)) (.int64 48))))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rbx .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rcx .W32)) (.imm (.int64 0))))),
  (.instr (.regular .W64 .W64 (.adc (.reg (.low .rcx .W64)) (.imm (.int64 (-1)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rbx .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.lea (.low .r14 .W64) (.mk (some (.reg .rdx)) (some (.mk .r9 .W8)) (.int64 112))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rbx .W64) (.mk (some (.reg .rdx)) (some (.mk .r10 .W8)) (.int64 48))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r10 .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .r10 .W64) (.reg (.low .rbx .W64))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rdx .W32)) (.imm (.int64 0))))),
  (.instr (.regular .W64 .W64 (.sbb (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .rdx .W64)))))),
  (.instr (.regular .W64 .W32 (.shl (.reg (.low .r11 .W32)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.lea (.low .r9 .W64) (.mk (some (.reg .rdi)) (some (.mk .r11 .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W32 (.shl (.reg (.low .r15 .W32)) (.imm8 (.int64 4))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .r10)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rsi)) none (.int64 96))) (.avx (.xmm .mm0))))),
  (.instr (.regular .W64 .W64 (.lea (.low .r10 .W64) (.mk (some (.reg .r8)) (some (.mk .r15 .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rcx .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rdx .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.mem (.mk (some (.reg .r11)) (some (.mk .rdi
    .W8)) (.int64 0))))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r11 .W32)) (.regOrMem (.reg (.low .r11 .W32)))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r12 .W32)) (.regOrMem (.reg (.low .r12 .W32)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rdi .W64)) (.regOrMem (.mem (.mk (some (.reg .r15)) (some (.mk .r8
    .W8)) (.int64 0))))))),
  (.instr (.regular .W64 .W8 (.setcc .nc (.reg (.low .r11 .W8))))),
  (.instr (.regular .W64 .W8 (.setcc .c (.reg (.low .r12 .W8))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .r10 .W64)))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .rdi .W64) (.reg (.low .r9 .W64))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rdi)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rsi)) none (.int64 32))) (.avx (.xmm .mm0))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r15 .W64)) (.regOrMem (.mem (.mk (some (.reg .rcx)) (some (.mk .r14
    .W8)) (.int64 0))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r13 .W64)) (.regOrMem (.mem (.mk (some (.reg .rdx)) (some (.mk .rbx
    .W8)) (.int64 0))))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r15 .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rdi .W32)) (.imm (.int64 0))))),
  (.instr (.regular .W64 .W64 (.adc (.reg (.low .rdi .W64)) (.imm (.int64 (-1)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r15 .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .r8 .W32)) (.imm (.int64 0))))),
  (.instr (.regular .W64 .W64 (.sbb (.reg (.low .r8 .W64)) (.regOrMem (.reg (.low .r8 .W64)))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r15 .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.regOrMem (.reg (.low .rcx .W64)))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .rbx .W64) (.reg (.low .rdx .W64))))),
  (.instr (.regular .W64 .W32 (.shl (.reg (.low .r12 .W32)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.lea (.low .r15 .W64) (.mk (some (.reg .r9)) (some (.mk .r12 .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W32 (.shl (.reg (.low .r11 .W32)) (.imm8 (.int64 4))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rbx)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rsi)) none (.int64 80))) (.avx (.xmm .mm0))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rbx .W64) (.mk (some (.reg .r10)) (some (.mk .r11 .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rdi .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .r8 .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r12 .W64)) (.regOrMem (.mem (.mk (some (.reg .r12)) (some (.mk .r9
    .W8)) (.int64 0))))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r9 .W32)) (.regOrMem (.reg (.low .r9 .W32)))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r14 .W32)) (.regOrMem (.reg (.low .r14 .W32)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r12 .W64)) (.regOrMem (.mem (.mk (some (.reg .r11)) (some (.mk .r10
    .W8)) (.int64 0))))))),
  (.instr (.regular .W64 .W8 (.setcc .nc (.reg (.low .r9 .W8)))))]

def sortByClosure02_2 : List Directive := [
  (.instr (.regular .W64 .W8 (.setcc .c (.reg (.low .r14 .W8))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r10 .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .r10 .W64) (.reg (.low .r15 .W64))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .r10)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rsi)) none (.int64 48))) (.avx (.xmm .mm0))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r11 .W64)) (.regOrMem (.mem (.mk (some (.reg .rdi)) (some (.mk .rcx
    .W8)) (.int64 0))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r12 .W64)) (.regOrMem (.mem (.mk (some (.reg .r8)) (some (.mk .rdx
    .W8)) (.int64 0))))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r11 .W64)) (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .r10 .W32)) (.imm (.int64 0))))),
  (.instr (.regular .W64 .W64 (.adc (.reg (.low .r10 .W64)) (.imm (.int64 (-1)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r11 .W64)) (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W64 (.sbb (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .rcx .W64)))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .r8 .W64)) (.regOrMem (.reg (.low .rdx .W64)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r11 .W64)) (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .rdi .W64)))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .rcx .W64) (.reg (.low .r8 .W64))))),
  (.instr (.regular .W64 .W32 (.shl (.reg (.low .r14 .W32)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .r14 .W64)) (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W32 (.shl (.reg (.low .r9 .W32)) (.imm8 (.int64 4))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rcx)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rsi)) none (.int64 64))) (.avx (.xmm .mm0))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .r9 .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .r10 .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rax .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rcx .W64) (.mk (some (.reg .rax)) (some (.mk .r8 .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rcx .W64)) (.imm (.int64 16))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rax .W64) (.mk (some (.reg .r10)) (some (.mk .rdi .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.imm (.int64 16))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r14 .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W8 (.setcc .nz (.reg (.low .rax .W8))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r9 .W64)) (.regOrMem (.reg (.low .rcx .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .nz ".LSortByClosure02_1"))),
  (.instr (.regular .W64 .W8 (.test (.reg (.low .rax .W8)) (.regOrMem (.reg (.low .rax .W8)))))),
  (.instr (.regular .W64 .W64 (.jcc .nz ".LSortByClosure02_4"))),
  (.label ".LSortByClosure02_3"),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .rbx .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .r12 .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .r13 .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .r14 .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .r15 .W64))))),
  (.instr (.regular .W64 .W64 .ret)),
  (.label ".LSortByClosure02_1"),
  (.instr (.regular .W64 .W8 (.mov (.reg (.low .rax .W8)) (.imm (.int64 1))))),
  (.instr (.regular .W64 .W8 (.test (.reg (.low .rax .W8)) (.regOrMem (.reg (.low .rax .W8)))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LSortByClosure02_3"))),
  (.label ".LSortByClosure02_4"),
  (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label
    "_RNvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6shared9smallsort22panic_on_ord_violation")
    .after_current_instruction)))))]

/-- `SortByClosure02` as the second reader has it. -/
def sortByClosure02 : Program := List.flatten [sortByClosure02_0, sortByClosure02_1, sortByClosure02_2]

def sortByClosure03_0 : List Directive := [
  (.label
    "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6stable5drift4sortTjyENCINvMNtCsgFX3jaOk65H_5alloc5sliceSBW_7sort_byNCINvXs1o_NtNtNtB18_11collections5btree3mapINtB1U_8BTreeMapjyEINtNtNtNtBa_4iter6traits7collect12FromIteratorBW_E9from_iterINtNtNtB2R_8adapters3zip3ZipINtNtNtB18_3vec9into_iter8IntoIterjEIB4b_yEEE0E0ECs2L9M1WNSt1a_8verifier"),
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .rbp .W64)))))),
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.sub (.reg (.low .rsp .W64)) (.imm (.int64 728))))),
  (.instr (.regular .W64 .W32 (.mov (.mem (.mk (some (.reg .rsp)) none (.int64 60))) (.regOrMem (.reg (.low .r8
    .W32)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r12 .W64)) (.regOrMem (.reg (.low .rcx .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r8 .W64)) (.regOrMem (.reg (.low .rdx .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.mem (.mk (some (.reg .rsp)) none (.int64 8))) (.regOrMem (.reg (.low .rdi
    .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.imm (.int64 4611686018427387903))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rsi .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.or (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .rsi .W64)))))),
  (.instr (.regular .W64 .W64 (.shr (.reg (.low .rcx .W64)) (.imm8 (.int64 32))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LSortByClosure03_2"))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .rdx .W32)) (.regOrMem (.reg (.low .rdx .W32)))))),
  (.instr (.regular .W64 .W64 (.div (.reg (.low .rsi .W64))))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LSortByClosure03_3") .after_current_instruction))))),
  (.label ".LSortByClosure03_2"),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .rdx .W32)) (.regOrMem (.reg (.low .rdx .W32)))))),
  (.instr (.regular .W64 .W32 (.div (.reg (.low .rsi .W32))))),
  (.label ".LSortByClosure03_3"),
  (.instr (.regular .W64 .W64 (.mov (.mem (.mk (some (.reg .rsp)) none (.int64 72))) (.regOrMem (.reg (.low .rax
    .W64)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rsi .W64)) (.imm (.int64 4097))))),
  (.instr (.regular .W64 .W64 (.mov (.mem (.mk (some (.reg .rsp)) none (.int64 24))) (.regOrMem (.reg (.low .rsi
    .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rsi .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .nc ".LSortByClosure03_5"))),
  (.instr (.regular .W64 .W64 (.shr (.reg (.low .rax .W64)) (.imm8 (.int64 1))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .rsi .W64)))))),
  (.instr (.regular .W64 .W64 (.sub (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rcx .W64)) (.imm (.int64 64))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rax .W32)) (.imm (.int64 64))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .rax .W64) (.reg (.low .rcx .W64))))),
  (.instr (.regular .W64 .W64 (.mov (.mem (.mk (some (.reg .rsp)) none (.int64 16))) (.regOrMem (.reg (.low .rax
    .W64)))))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LSortByClosure03_6") .after_current_instruction))))),
  (.label ".LSortByClosure03_5"),
  (.instr (.regular .W64 .W64 (.or (.reg (.low .rax .W64)) (.imm (.int64 1))))),
  (.instr (.regular .W64 .W64 (.bsr (.low .rcx .W64) (.reg (.low .rax .W64))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rax .W32)) (.regOrMem (.reg (.low .rcx .W32)))))),
  (.instr (.regular .W64 .W32 (.shr (.reg (.low .rax .W32)) (.imm8 (.int64 1))))),
  (.instr (.regular .W64 .W32 (.sub (.reg (.low .rcx .W32)) (.regOrMem (.reg (.low .rax .W32)))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rax .W32)) (.imm (.int64 1))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rax .W64)) .cl))),
  (.instr (.regular .W64 .W64 (.shr (.reg (.low .rsi .W64)) .cl))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.shr (.reg (.low .rsi .W64)) (.imm8 (.int64 1))))),
  (.instr (.regular .W64 .W64 (.mov (.mem (.mk (some (.reg .rsp)) none (.int64 16))) (.regOrMem (.reg (.low .rsi
    .W64)))))),
  (.label ".LSortByClosure03_6"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .r8 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    8))))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rcx .W64) (.mk (some (.reg .rax)) none (.int64 32))))),
  (.instr (.regular .W64 .W64 (.mov (.mem (.mk (some (.reg .rsp)) none (.int64 64))) (.regOrMem (.reg (.low .rcx
    .W64)))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rcx .W64) (.mk (some (.reg .rax)) none (.int64 16))))),
  (.instr (.regular .W64 .W64 (.mov (.mem (.mk (some (.reg .rsp)) none (.int64 88))) (.regOrMem (.reg (.low .rcx
    .W64)))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.imm (.int64 (-16)))))),
  (.instr (.regular .W64 .W64 (.mov (.mem (.mk (some (.reg .rsp)) none (.int64 80))) (.regOrMem (.reg (.low .rax
    .W64)))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rbp .W32)) (.imm (.int64 1))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r13 .W32)) (.regOrMem (.reg (.low .r13 .W32)))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r9 .W32)) (.regOrMem (.reg (.low .r9 .W32)))))),
  (.instr (.regular .W64 .W64 (.mov (.mem (.mk (some (.reg .rsp)) none (.int64 0))) (.regOrMem (.reg (.low .r8
    .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.mem (.mk (some (.reg .rsp)) none (.int64 112))) (.regOrMem (.reg (.low .r12
    .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    24))))))),
  (.instr (.regular .W64 .W64 (.sub (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .be ".LSortByClosure03_10"))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LSortByClosure03_7") .after_current_instruction))))),
  (.align 16 (some 0x90)),
  (.label ".LSortByClosure03_62"),
  (.instr (.regular .W64 .W64 (.inc (.reg (.low .r9 .W64))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rsi .W64)))))),
  (.instr (.regular .W64 .W64 (.shr (.reg (.low .rax .W64)) (.imm8 (.int64 1))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .r13 .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rbp .W64)) (.regOrMem (.reg (.low .rsi .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    24))))))),
  (.instr (.regular .W64 .W64 (.sub (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .a ".LSortByClosure03_7"))),
  (.label ".LSortByClosure03_10"),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .rdi .W32)) (.regOrMem (.reg (.low .rdi .W32)))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rsi .W32)) (.imm (.int64 1))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r9 .W64)) (.imm (.int64 2))))),
  (.instr (.regular .W64 .W64 (.jcc .nc ".LSortByClosure03_38"))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LSortByClosure03_61") .after_current_instruction))))),
  (.align 16 (some 0x90)),
  (.label ".LSortByClosure03_7"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rcx .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    8))))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rdi .W64) (.mk (some (.reg .rax)) (some (.mk .rcx .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rsi .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    16))))))),
  (.instr (.regular .W64 .W64 (.jcc .nc ".LSortByClosure03_11"))),
  (.label ".LSortByClosure03_8"),
  (.instr (.regular .W64 .W8 (.cmp (.mem (.mk (some (.reg .rsp)) none (.int64 60))) (.imm (.int64 0))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LSortByClosure03_13"))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rsi .W64)) (.imm (.int64 32))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rax .W32)) (.imm (.int64 32))))),
  (.instr (.regular .W64 .W64 (.cmovcc .nc (.low .rsi .W64) (.reg (.low .rax .W64))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r8 .W32)) (.regOrMem (.reg (.low .r8 .W32))))))]

def sortByClosure03_1 : List Directive := [
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.regOrMem (.reg (.low .r9 .W64)))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r9 .W32)) (.regOrMem (.reg (.low .r9 .W32)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r14 .W64)) (.regOrMem (.reg (.low .rsi .W64)))))),
  (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label
    "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6stable9quicksort9quicksortTjyENCINvMNtCsgFX3jaOk65H_5alloc5sliceSB15_7sort_byNCINvXs1o_NtNtNtB1h_11collections5btree3mapINtB24_8BTreeMapjyEINtNtNtNtBa_4iter6traits7collect12FromIteratorB15_E9from_iterINtNtNtB31_8adapters3zip3ZipINtNtNtB1h_3vec9into_iter8IntoIterjEIB4m_yEEE0E0ECs2L9M1WNSt1a_8verifier")
    .after_current_instruction))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r9 .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rax .W32)) (.regOrMem (.reg (.low .r14 .W32)))))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LSortByClosure03_36") .after_current_instruction))))),
  (.align 16 (some 0x90)),
  (.label ".LSortByClosure03_11"),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rsi .W64)) (.imm (.int64 2))))),
  (.instr (.regular .W64 .W64 (.jcc .nc ".LSortByClosure03_14"))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rsi .W64)))))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LSortByClosure03_36") .after_current_instruction))))),
  (.align 16 (some 0x90)),
  (.label ".LSortByClosure03_13"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    16))))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.cmovcc .nc (.low .rsi .W64) (.reg (.low .rax .W64))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .rsi .W64)))))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LSortByClosure03_37") .after_current_instruction))))),
  (.align 16 (some 0x90)),
  (.label ".LSortByClosure03_14"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r11 .W64)) (.regOrMem (.mem (.mk (some (.reg .rdi)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r14 .W64)) (.regOrMem (.mem (.mk (some (.reg .rdi)) none (.int64
    16))))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r14 .W64)) (.regOrMem (.reg (.low .r11 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r15 .W64)) (.regOrMem (.reg (.low .rsi .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .nc ".LSortByClosure03_19"))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rsi .W64)) (.imm (.int64 2))))),
  (.instr (.regular .W64 .W64 (.jcc .nz ".LSortByClosure03_23"))),
  (.instr (.regular .W64 .W64 (.lea (.low .rbx .W64) (.mk (some (.reg .rdi)) none (.int64 32))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rax .W32)) (.imm (.int64 2))))),
  (.label ".LSortByClosure03_17"),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .rcx .W32)) (.regOrMem (.reg (.low .rcx .W32)))))),
  (.label ".LSortByClosure03_18"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .rcx .W64)))))),
  (.instr (.regular .W64 .W64 (.not (.reg (.low .rsi .W64))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rcx .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rsi .W64)) (.imm8 (.int64 4))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rdi)) (some (.mk .rcx .W8)) (.int64
    0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm1)) (.mem (.mk (some (.reg .rbx)) (some (.mk .rsi .W8)) (.int64
    0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rdi)) (some (.mk .rcx .W8)) (.int64 0))) (.avx (.xmm
    .mm1))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rbx)) (some (.mk .rsi .W8)) (.int64 0))) (.avx (.xmm
    .mm0))))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LSortByClosure03_36") .after_current_instruction))))),
  (.label ".LSortByClosure03_19"),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rax .W32)) (.imm (.int64 2))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rsi .W64)) (.imm (.int64 2))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LSortByClosure03_36"))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.regOrMem (.reg (.low .r9 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    64))))))),
  (.instr (.regular .W64 .W64 (.lea (.low .r8 .W64) (.mk (some (.reg .rax)) (some (.mk .rcx .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rax .W32)) (.imm (.int64 2))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r9 .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.align 16 (some 0x90)),
  (.label ".LSortByClosure03_21"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r10 .W64)) (.regOrMem (.reg (.low .r9 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r9 .W64)) (.regOrMem (.mem (.mk (some (.reg .r8)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r9 .W64)) (.regOrMem (.reg (.low .r10 .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .c ".LSortByClosure03_28"))),
  (.instr (.regular .W64 .W64 (.inc (.reg (.low .rax .W64))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .r8 .W64)) (.imm (.int64 16))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r15 .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .nz ".LSortByClosure03_21"))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LSortByClosure03_26") .after_current_instruction))))),
  (.label ".LSortByClosure03_23"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.regOrMem (.reg (.low .r9 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    64))))))),
  (.instr (.regular .W64 .W64 (.lea (.low .r8 .W64) (.mk (some (.reg .rax)) (some (.mk .rcx .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rax .W32)) (.imm (.int64 2))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r9 .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.align 16 (some 0x90)),
  (.label ".LSortByClosure03_24"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r10 .W64)) (.regOrMem (.reg (.low .r9 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r9 .W64)) (.regOrMem (.mem (.mk (some (.reg .r8)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r9 .W64)) (.regOrMem (.reg (.low .r10 .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .nc ".LSortByClosure03_28"))),
  (.instr (.regular .W64 .W64 (.inc (.reg (.low .rax .W64))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .r8 .W64)) (.imm (.int64 16))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r15 .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .nz ".LSortByClosure03_24"))),
  (.label ".LSortByClosure03_26"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rax .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    16))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r9 .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .c ".LSortByClosure03_8"))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LSortByClosure03_29") .after_current_instruction))))),
  (.label ".LSortByClosure03_28"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rax .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    16))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r9 .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .c ".LSortByClosure03_8"))),
  (.label ".LSortByClosure03_29"),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r14 .W64)) (.regOrMem (.reg (.low .r11 .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .nc ".LSortByClosure03_36"))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.shr (.reg (.low .rsi .W64)) (.imm8 (.int64 1))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LSortByClosure03_36"))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r8 .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .r8 .W64)) (.imm8 (.int64 4)))))]

def sortByClosure03_2 : List Directive := [
  (.instr (.regular .W64 .W64 (.lea (.low .rbx .W64) (.mk (some (.reg .rdi)) (some (.mk .r8 .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rsi .W64)) (.imm (.int64 1))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LSortByClosure03_17"))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r14 .W64)) (.regOrMem (.reg (.low .r9 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r9 .W64)) (.regOrMem (.reg (.low .rsi .W64)))))),
  (.instr (.regular .W64 .W64 (.and (.reg (.low .r9 .W64)) (.imm (.int64 (-2)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    88))))))),
  (.instr (.regular .W64 .W64 (.lea (.low .r10 .W64) (.mk (some (.reg .rdx)) (some (.mk .rcx .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .r8 .W64)) (.regOrMem (.reg (.low .rcx .W64)))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .r8 .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    80))))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .rcx .W32)) (.regOrMem (.reg (.low .rcx .W32)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.imm (.int64 1152921504606846974))))),
  (.align 16 (some 0x90)),
  (.label ".LSortByClosure03_34"),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .r10)) none (.int64 (-16))))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm1)) (.mem (.mk (some (.reg .r8)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .r10)) none (.int64 (-16)))) (.avx (.xmm .mm1))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .r8)) none (.int64 0))) (.avx (.xmm .mm0))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r11 .W64)) (.regOrMem (.reg (.low .rcx .W64)))))),
  (.instr (.regular .W64 .W64 (.xor (.reg (.low .r11 .W64)) (.regOrMem (.reg (.low .rdx .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .r11 .W64)) (.imm8 (.int64 4))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .r10)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm1)) (.mem (.mk (some (.reg .rbx)) (some (.mk .r11 .W8)) (.int64
    0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .r10)) none (.int64 0))) (.avx (.xmm .mm1))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rbx)) (some (.mk .r11 .W8)) (.int64 0))) (.avx (.xmm
    .mm0))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rcx .W64)) (.imm (.int64 2))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .r10 .W64)) (.imm (.int64 32))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .r8 .W64)) (.imm (.int64 (-32)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r9 .W64)) (.regOrMem (.reg (.low .rcx .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .nz ".LSortByClosure03_34"))),
  (.instr (.regular .W64 .W8 (.test (.reg (.low .rsi .W8)) (.imm (.int64 1))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r9 .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .nz ".LSortByClosure03_18"))),
  (.align 16 (some 0x90)),
  (.label ".LSortByClosure03_36"),
  (.instr (.regular .W64 .W64 (.lea (.low .rsi .W64) (.mk none (some (.mk .rax .W16)) (.int64 1))))),
  (.label ".LSortByClosure03_37"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rbp .W64)))))),
  (.instr (.regular .W64 .W64 (.shr (.reg (.low .rax .W64)) (.imm8 (.int64 1))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .rsi .W64)))))),
  (.instr (.regular .W64 .W64 (.shr (.reg (.low .rcx .W64)) (.imm8 (.int64 1))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rdi .W64) (.mk none (some (.mk .r13 .W16)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.sub (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rax .W64) (.mk (some (.reg .rcx)) (some (.mk .r13 .W16)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    72))))))),
  (.instr (.regular .W64 .W64 (.imul none (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .rcx .W64)))))),
  (.instr (.regular .W64 .W64 (.imul none (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rcx .W64)))))),
  (.instr (.regular .W64 .W64 (.xor (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rdi .W64)))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rdi .W32)) (.imm (.int64 127))))),
  (.instr (.regular .W64 .W64 (.bsr (.low .rdi .W64) (.reg (.low .rax .W64))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .rdi .W32)) (.imm (.int64 63))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r9 .W64)) (.imm (.int64 2))))),
  (.instr (.regular .W64 .W64 (.jcc .c ".LSortByClosure03_61"))),
  (.label ".LSortByClosure03_38"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rcx .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    8))))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rcx .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.mem (.mk (some (.reg .rsp)) none (.int64 96))) (.regOrMem (.reg (.low .rax
    .W64)))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rcx .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    80))))))),
  (.instr (.regular .W64 .W64 (.mov (.mem (.mk (some (.reg .rsp)) none (.int64 104))) (.regOrMem (.reg (.low .rcx
    .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.mem (.mk (some (.reg .rsp)) none (.int64 40))) (.regOrMem (.reg (.low .rsi
    .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.mem (.mk (some (.reg .rsp)) none (.int64 32))) (.regOrMem (.reg (.low .rdi
    .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.mem (.mk (some (.reg .rsp)) none (.int64 120))) (.regOrMem (.reg (.low .r13
    .W64)))))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LSortByClosure03_42") .after_current_instruction))))),
  (.label ".LSortByClosure03_39"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r13 .W64)) (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .r8 .W64)))))),
  (.label ".LSortByClosure03_40"),
  (.instr (.regular .W64 .W64 (.sub (.reg (.low .rbp .W64)) (.regOrMem (.reg (.low .rsi .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .rbp .W64)))))),
  (.instr (.regular .W64 .W64 (.call (.mem (.mk (some .rip) none (.sub (.label "memcpy@GOTPCREL")
    .after_current_instruction)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r12 .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    112))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r9 .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    48))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    40))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    32))))))),
  (.label ".LSortByClosure03_41"),
  (.instr (.regular .W64 .W64 (.lea (.low .rbp .W64) (.mk none (some (.mk .r14 .W16)) (.int64 1))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r13 .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    120))))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r9 .W64)) (.imm (.int64 1))))),
  (.instr (.regular .W64 .W64 (.jcc .be ".LSortByClosure03_60"))),
  (.label ".LSortByClosure03_42"),
  (.instr (.regular .W64 .W8 (.cmp (.mem (.mk (some (.reg .rsp)) (some (.mk .r9 .W8)) (.int64 133))) (.regOrMem (.reg
    (.low .rdi .W8)))))),
  (.instr (.regular .W64 .W64 (.jcc .c ".LSortByClosure03_61"))),
  (.instr (.regular .W64 .W64 (.dec (.reg (.low .r9 .W64))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) (some (.mk .r9
    .W64)) (.int64 200))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r15 .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.shr (.reg (.low .r15 .W64)) (.imm8 (.int64 1))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.regOrMem (.reg (.low .rbp .W64)))))),
  (.instr (.regular .W64 .W64 (.shr (.reg (.low .rbx .W64)) (.imm8 (.int64 1))))),
  (.instr (.regular .W64 .W64 (.lea (.low .r14 .W64) (.mk (some (.reg .r15)) (some (.mk .rbx .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r14 .W64)) (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .a ".LSortByClosure03_46"))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rcx .W32)) (.regOrMem (.reg (.low .rax .W32)))))),
  (.instr (.regular .W64 .W32 (.or (.reg (.low .rcx .W32)) (.regOrMem (.reg (.low .rbp .W32)))))),
  (.instr (.regular .W64 .W8 (.test (.reg (.low .rcx .W8)) (.imm (.int64 1))))),
  (.instr (.regular .W64 .W64 (.jcc .nz ".LSortByClosure03_46")))]

def sortByClosure03_3 : List Directive := [
  (.instr (.regular .W64 .W64 (.add (.reg (.low .r14 .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rbp .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r9 .W64)) (.imm (.int64 1))))),
  (.instr (.regular .W64 .W64 (.jcc .a ".LSortByClosure03_42"))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LSortByClosure03_60") .after_current_instruction))))),
  (.align 16 (some 0x90)),
  (.label ".LSortByClosure03_46"),
  (.instr (.regular .W64 .W64 (.sub (.reg (.low .r13 .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .r13 .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .r13 .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    8))))))),
  (.instr (.regular .W64 .W8 (.test (.reg (.low .rax .W8)) (.imm (.int64 1))))),
  (.instr (.regular .W64 .W64 (.mov (.mem (.mk (some (.reg .rsp)) none (.int64 48))) (.regOrMem (.reg (.low .r9
    .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LSortByClosure03_49"))),
  (.instr (.regular .W64 .W8 (.test (.reg (.low .rbp .W8)) (.imm (.int64 1))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LSortByClosure03_50"))),
  (.label ".LSortByClosure03_48"),
  (.instr (.regular .W64 .W64 (.test (.reg (.low .rbx .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .nz ".LSortByClosure03_51"))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LSortByClosure03_41") .after_current_instruction))))),
  (.align 16 (some 0x90)),
  (.label ".LSortByClosure03_49"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W64 (.or (.reg (.low .rax .W64)) (.imm (.int64 1))))),
  (.instr (.regular .W64 .W64 (.bsr (.low .r8 .W64) (.reg (.low .rax .W64))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r8 .W32)) (.imm (.int64 63))))),
  (.instr (.regular .W64 .W32 (.add (.reg (.low .r8 .W32)) (.regOrMem (.reg (.low .r8 .W32)))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r8 .W32)) (.imm (.int64 126))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r9 .W32)) (.regOrMem (.reg (.low .r9 .W32)))))),
  (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label
    "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6stable9quicksort9quicksortTjyENCINvMNtCsgFX3jaOk65H_5alloc5sliceSB15_7sort_byNCINvXs1o_NtNtNtB1h_11collections5btree3mapINtB24_8BTreeMapjyEINtNtNtNtBa_4iter6traits7collect12FromIteratorB15_E9from_iterINtNtNtB31_8adapters3zip3ZipINtNtNtB1h_3vec9into_iter8IntoIterjEIB4m_yEEE0E0ECs2L9M1WNSt1a_8verifier")
    .after_current_instruction))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    32))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    40))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r9 .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    48))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W8 (.test (.reg (.low .rbp .W8)) (.imm (.int64 1))))),
  (.instr (.regular .W64 .W64 (.jcc .nz ".LSortByClosure03_48"))),
  (.label ".LSortByClosure03_50"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rdi .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.or (.reg (.low .rax .W64)) (.imm (.int64 1))))),
  (.instr (.regular .W64 .W64 (.bsr (.low .r8 .W64) (.reg (.low .rax .W64))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r8 .W32)) (.imm (.int64 63))))),
  (.instr (.regular .W64 .W32 (.add (.reg (.low .r8 .W32)) (.regOrMem (.reg (.low .r8 .W32)))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r8 .W32)) (.imm (.int64 126))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r9 .W32)) (.regOrMem (.reg (.low .r9 .W32)))))),
  (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label
    "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6stable9quicksort9quicksortTjyENCINvMNtCsgFX3jaOk65H_5alloc5sliceSB15_7sort_byNCINvXs1o_NtNtNtB1h_11collections5btree3mapINtB24_8BTreeMapjyEINtNtNtNtBa_4iter6traits7collect12FromIteratorB15_E9from_iterINtNtNtB31_8adapters3zip3ZipINtNtNtB1h_3vec9into_iter8IntoIterjEIB4m_yEEE0E0ECs2L9M1WNSt1a_8verifier")
    .after_current_instruction))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    32))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    40))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r9 .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    48))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W64 (.test (.reg (.low .rbx .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LSortByClosure03_41"))),
  (.label ".LSortByClosure03_51"),
  (.instr (.regular .W64 .W64 (.test (.reg (.low .r15 .W64)) (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LSortByClosure03_41"))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rbx .W64)) (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rbp .W64)) (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .rbp .W64) (.reg (.low .rbx .W64))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r12 .W64)) (.regOrMem (.reg (.low .rbp .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .c ".LSortByClosure03_41"))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r12 .W64)) (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .r12 .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .r12 .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r15 .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.cmovcc .a (.low .rsi .W64) (.reg (.low .r12 .W64))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rbp .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .rdx .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .rbp .W64)))))),
  (.instr (.regular .W64 .W64 (.call (.mem (.mk (some .rip) none (.sub (.label "memcpy@GOTPCREL")
    .after_current_instruction)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r8 .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rbp .W64)) (.regOrMem (.reg (.low .r8 .W64)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r15 .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .be ".LSortByClosure03_57"))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    104))))))),
  (.align 16 (some 0x90)),
  (.label ".LSortByClosure03_55"),
  (.instr (.regular .W64 .W64 (.lea (.low .rcx .W64) (.mk (some (.reg .r12)) none (.int64 (-16)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.mem (.mk (some (.reg .rbp)) none (.int64
    (-16)))))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .rsi .W32)) (.regOrMem (.reg (.low .rsi .W32)))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .rdi .W32)) (.regOrMem (.reg (.low .rdi .W32)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rdx .W64)) (.regOrMem (.mem (.mk (some (.reg .r12)) none (.int64
    (-16)))))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rdx .W64) (.mk (some (.reg .rbp)) none (.int64 (-16)))))),
  (.instr (.regular .W64 .W8 (.setcc .c (.reg (.low .rsi .W8))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .rdx .W64) (.reg (.low .rcx .W64))))),
  (.instr (.regular .W64 .W8 (.setcc .nc (.reg (.low .rdi .W8))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rdx)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rax)) none (.int64 0))) (.avx (.xmm .mm0))))),
  (.instr (.regular .W64 .W32 (.shl (.reg (.low .rdi .W32)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .r12 .W64)) (.regOrMem (.reg (.low .rdi .W64)))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .r12 .W64)) (.imm (.int64 (-16)))))),
  (.instr (.regular .W64 .W32 (.shl (.reg (.low .rsi .W32)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rbp .W64)) (.regOrMem (.reg (.low .rsi .W64)))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rbp .W64)) (.imm (.int64 (-16))))))]

def sortByClosure03_4 : List Directive := [
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r12 .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LSortByClosure03_39"))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.imm (.int64 (-16)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rbp .W64)) (.regOrMem (.reg (.low .r8 .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .nz ".LSortByClosure03_55"))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LSortByClosure03_39") .after_current_instruction))))),
  (.label ".LSortByClosure03_57"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .r8 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r8 .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    96))))))),
  (.align 16 (some 0x90)),
  (.label ".LSortByClosure03_58"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .rsi .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.mem (.mk (some (.reg .r12)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .rax .W32)) (.regOrMem (.reg (.low .rax .W32)))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .rsi .W32)) (.regOrMem (.reg (.low .rsi .W32)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rcx .W64)) (.regOrMem (.mem (.mk (some (.reg .rdx)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W8 (.setcc .c (.reg (.low .rcx .W8))))),
  (.instr (.regular .W64 .W8 (.setcc .nc (.reg (.low .rsi .W8))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .rdx .W64)))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .rdi .W64) (.reg (.low .r12 .W64))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rdi)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .r13)) none (.int64 0))) (.avx (.xmm .mm0))))),
  (.instr (.regular .W64 .W32 (.shl (.reg (.low .rsi .W32)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .rdx .W64)))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .r13 .W64)) (.imm (.int64 16))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .rbp .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LSortByClosure03_40"))),
  (.instr (.regular .W64 .W8 (.mov (.reg (.low .rax .W8)) (.regOrMem (.reg (.low .rcx .W8)))))),
  (.instr (.regular .W64 .W32 (.shl (.reg (.low .rax .W32)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .r12 .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r12 .W64)) (.regOrMem (.reg (.low .r8 .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .nz ".LSortByClosure03_58"))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LSortByClosure03_40") .after_current_instruction))))),
  (.align 16 (some 0x90)),
  (.label ".LSortByClosure03_60"),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .r9 .W32)) (.imm (.int64 1))))),
  (.label ".LSortByClosure03_61"),
  (.instr (.regular .W64 .W64 (.mov (.mem (.mk (some (.reg .rsp)) (some (.mk .r9 .W64)) (.int64 200))) (.regOrMem
    (.reg (.low .rbp .W64)))))),
  (.instr (.regular .W64 .W8 (.mov (.mem (.mk (some (.reg .rsp)) (some (.mk .r9 .W8)) (.int64 134))) (.regOrMem (.reg
    (.low .rdi .W8)))))),
  (.instr (.regular .W64 .W64 (.cmp (.mem (.mk (some (.reg .rsp)) none (.int64 24))) (.regOrMem (.reg (.low .r13
    .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .a ".LSortByClosure03_62"))),
  (.instr (.regular .W64 .W8 (.test (.reg (.low .rbp .W8)) (.imm (.int64 1))))),
  (.instr (.regular .W64 .W64 (.jcc .nz ".LSortByClosure03_65"))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    24))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rsi .W64)))))),
  (.instr (.regular .W64 .W64 (.or (.reg (.low .rax .W64)) (.imm (.int64 1))))),
  (.instr (.regular .W64 .W64 (.bsr (.low .r8 .W64) (.reg (.low .rax .W64))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r8 .W32)) (.imm (.int64 63))))),
  (.instr (.regular .W64 .W32 (.add (.reg (.low .r8 .W32)) (.regOrMem (.reg (.low .r8 .W32)))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r8 .W32)) (.imm (.int64 126))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    8))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r9 .W32)) (.regOrMem (.reg (.low .r9 .W32)))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 728))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .rbx .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .r12 .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .r13 .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .r14 .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .r15 .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .rbp .W64))))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label
    "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6stable9quicksort9quicksortTjyENCINvMNtCsgFX3jaOk65H_5alloc5sliceSB15_7sort_byNCINvXs1o_NtNtNtB1h_11collections5btree3mapINtB24_8BTreeMapjyEINtNtNtNtBa_4iter6traits7collect12FromIteratorB15_E9from_iterINtNtNtB31_8adapters3zip3ZipINtNtNtB1h_3vec9into_iter8IntoIterjEIB4m_yEEE0E0ECs2L9M1WNSt1a_8verifier")
    .after_current_instruction))))),
  (.label ".LSortByClosure03_65"),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 728))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .rbx .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .r12 .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .r13 .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .r14 .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .r15 .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .rbp .W64))))),
  (.instr (.regular .W64 .W64 .ret))]

/-- `SortByClosure03` as the second reader has it. -/
def sortByClosure03 : Program := List.flatten [sortByClosure03_0, sortByClosure03_1, sortByClosure03_2,
    sortByClosure03_3, sortByClosure03_4]

def sortByClosure04_0 : List Directive := [
  (.label
    "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6stable9quicksort9quicksortTjyENCINvMNtCsgFX3jaOk65H_5alloc5sliceSB15_7sort_byNCINvXs1o_NtNtNtB1h_11collections5btree3mapINtB24_8BTreeMapjyEINtNtNtNtBa_4iter6traits7collect12FromIteratorB15_E9from_iterINtNtNtB31_8adapters3zip3ZipINtNtNtB1h_3vec9into_iter8IntoIterjEIB4m_yEEE0E0ECs2L9M1WNSt1a_8verifier"),
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .rbp .W64)))))),
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.sub (.reg (.low .rsp .W64)) (.imm (.int64 72))))),
  (.instr (.regular .W64 .W64 (.mov (.mem (.mk (some (.reg .rsp)) none (.int64 16))) (.regOrMem (.reg (.low .r9
    .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rbx .W64)) (.regOrMem (.reg (.low .rdx .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r14 .W64)) (.regOrMem (.reg (.low .rsi .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r13 .W64)) (.regOrMem (.reg (.low .rdi .W64)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rsi .W64)) (.imm (.int64 33))))),
  (.instr (.regular .W64 .W64 (.jcc .nc ".LSortByClosure04_6"))),
  (.label ".LSortByClosure04_1"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r15 .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.label ".LSortByClosure04_2"),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r14 .W64)) (.imm (.int64 2))))),
  (.instr (.regular .W64 .W64 (.jcc .c ".LSortByClosure04_10"))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r12 .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.shr (.reg (.low .r12 .W64)) (.imm8 (.int64 1))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r14 .W64)) (.imm (.int64 15))))),
  (.instr (.regular .W64 .W64 (.mov (.mem (.mk (some (.reg .rsp)) none (.int64 8))) (.regOrMem (.reg (.low .r15
    .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .be ".LSortByClosure04_4"))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r15 .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .r15 .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rdx .W64) (.mk (some (.reg .rbx)) (some (.mk .r15 .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    8))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label
    "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6shared9smallsort12sort8_stableTjyENCINvMNtCsgFX3jaOk65H_5alloc5sliceSB19_7sort_byNCINvXs1o_NtNtNtB1l_11collections5btree3mapINtB28_8BTreeMapjyEINtNtNtNtBa_4iter6traits7collect12FromIteratorB19_E9from_iterINtNtNtB35_8adapters3zip3ZipINtNtNtB1l_3vec9into_iter8IntoIterjEIB4q_yEEE0E0ECs2L9M1WNSt1a_8verifier")
    .after_current_instruction))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rsi .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    8))))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rdi .W64) (.mk (some (.reg .rax)) (some (.mk .rsi .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rdx .W64) (.mk (some (.reg .rbx)) (some (.mk .r15 .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rdx .W64)) (.imm (.int64 128))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r15 .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    8))))))),
  (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label
    "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6shared9smallsort12sort8_stableTjyENCINvMNtCsgFX3jaOk65H_5alloc5sliceSB19_7sort_byNCINvXs1o_NtNtNtB1l_11collections5btree3mapINtB28_8BTreeMapjyEINtNtNtNtBa_4iter6traits7collect12FromIteratorB19_E9from_iterINtNtNtB35_8adapters3zip3ZipINtNtNtB1l_3vec9into_iter8IntoIterjEIB4q_yEEE0E0ECs2L9M1WNSt1a_8verifier")
    .after_current_instruction))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rcx .W32)) (.imm (.int64 8))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.sub (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .c ".LSortByClosure04_14"))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LSortByClosure04_19") .after_current_instruction))))),
  (.label ".LSortByClosure04_6"),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rbp .W32)) (.regOrMem (.reg (.low .r8 .W32)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r12 .W64)) (.regOrMem (.reg (.low .rcx .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.mem (.mk (some (.reg .rsp)) none (.int64 40))) (.regOrMem (.reg (.low .rcx
    .W64)))))),
  (.label ".LSortByClosure04_7"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r11 .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.align 16 (some 0x90)),
  (.label ".LSortByClosure04_8"),
  (.instr (.regular .W64 .W32 (.test (.reg (.low .rbp .W32)) (.regOrMem (.reg (.low .rbp .W32)))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LSortByClosure04_9"))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .r11 .W64)))))),
  (.instr (.regular .W64 .W64 (.shr (.reg (.low .rcx .W64)) (.imm8 (.int64 3))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rcx .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rax .W64)) (.imm8 (.int64 6))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.imul (some (.reg (.low .rdx .W64))) (.reg (.low .rcx .W64)) (.imm (.int64 112))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r11 .W64)) (.imm (.int64 64))))),
  (.instr (.regular .W64 .W64 (.jcc .nc ".LSortByClosure04_48"))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.mem (.mk (some (.reg .r13)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.mem (.mk (some (.reg .rax)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .rsi .W64)))))),
  (.instr (.regular .W64 .W8 (.setcc .c (.reg (.low .rdi .W8))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r8 .W64)) (.regOrMem (.mem (.mk (some (.reg .rdx)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .r8 .W64)))))),
  (.instr (.regular .W64 .W8 (.setcc .c (.reg (.low .rcx .W8))))),
  (.instr (.regular .W64 .W8 (.xor (.reg (.low .rcx .W8)) (.regOrMem (.reg (.low .rdi .W8)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .r8 .W64)))))),
  (.instr (.regular .W64 .W8 (.setcc .c (.reg (.low .rsi .W8))))),
  (.instr (.regular .W64 .W8 (.xor (.reg (.low .rsi .W8)) (.regOrMem (.reg (.low .rdi .W8)))))),
  (.instr (.regular .W64 .W64 (.cmovcc .nz (.low .rax .W64) (.reg (.low .rdx .W64))))),
  (.instr (.regular .W64 .W8 (.test (.reg (.low .rcx .W8)) (.regOrMem (.reg (.low .rcx .W8)))))),
  (.instr (.regular .W64 .W64 (.cmovcc .nz (.low .rax .W64) (.reg (.low .r13 .W64))))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LSortByClosure04_50") .after_current_instruction))))),
  (.align 16 (some 0x90)),
  (.label ".LSortByClosure04_48"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r14 .W64)) (.regOrMem (.reg (.low .r11 .W64)))))),
  (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label
    "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6shared5pivot11median3_recTjyENCINvMNtCsgFX3jaOk65H_5alloc5sliceSB14_7sort_byNCINvXs1o_NtNtNtB1g_11collections5btree3mapINtB23_8BTreeMapjyEINtNtNtNtBa_4iter6traits7collect12FromIteratorB14_E9from_iterINtNtNtB30_8adapters3zip3ZipINtNtNtB1g_3vec9into_iter8IntoIterjEIB4l_yEEE0E0ECs2L9M1WNSt1a_8verifier")
    .after_current_instruction))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r11 .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.label ".LSortByClosure04_50"),
  (.instr (.regular .W64 .W32 (.dec (.reg (.low .rbp .W32))))),
  (.instr (.regular .W64 .W32 (.mov (.mem (.mk (some (.reg .rsp)) none (.int64 8))) (.regOrMem (.reg (.low .rbp
    .W32)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rbp .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.sub (.reg (.low .rbp .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .rbp .W64)))))),
  (.instr (.regular .W64 .W64 (.shr (.reg (.low .rcx .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.mov (.mem (.mk (some (.reg .rsp)) none (.int64 32))) (.regOrMem (.reg (.low .rcx
    .W64)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rax)) none (.int64 0)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (.mk (some (.reg .rax)) none (.int64
    0))))))),
  (.instr (.avx .W64 .W128 (.vmovaps (.mem (.mk (some (.reg .rsp)) none (.int64 48))) (.avx (.xmm .mm0))))),
  (.instr (.regular .W64 .W64 (.cmp (.mem (.mk (some (.reg .rsp)) none (.int64 16))) (.imm (.int64 0))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LSortByClosure04_52"))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    16)))))))]

def sortByClosure04_1 : List Directive := [
  (.instr (.regular .W64 .W64 (.cmp (.mem (.mk (some (.reg .rcx)) none (.int64 0))) (.regOrMem (.reg (.low .rax
    .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .nc ".LSortByClosure04_71"))),
  (.label ".LSortByClosure04_52"),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r12 .W64)) (.regOrMem (.reg (.low .r11 .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .c ".LSortByClosure04_41"))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r12 .W64)) (.regOrMem (.reg (.low .r11 .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .r12 .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rcx .W64) (.mk (some (.reg .rbx)) (some (.mk .r12 .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r14 .W32)) (.regOrMem (.reg (.low .r14 .W32)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    32))))))),
  (.align 16 (some 0x90)),
  (.label ".LSortByClosure04_54"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .rdx .W64)))))),
  (.instr (.regular .W64 .W64 (.sub (.reg (.low .rdi .W64)) (.imm (.int64 3))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rsi .W32)) (.imm (.int64 0))))),
  (.instr (.regular .W64 .W64 (.cmovcc .nc (.low .rsi .W64) (.reg (.low .rdi .W64))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rsi .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rsi .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .nc ".LSortByClosure04_57"))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.mem (.mk (some (.reg .r13)) (some (.mk .rbp
    .W8)) (.int64 0))))))),
  (.align 16 (some 0x90)),
  (.label ".LSortByClosure04_56"),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r8 .W32)) (.regOrMem (.reg (.low .r8 .W32)))))),
  (.instr (.regular .W64 .W64 (.cmp (.mem (.mk (some (.reg .rax)) none (.int64 0))) (.regOrMem (.reg (.low .rdi
    .W64)))))),
  (.instr (.regular .W64 .W64 (.lea (.low .r9 .W64) (.mk (some (.reg .rcx)) none (.int64 (-16)))))),
  (.instr (.regular .W64 .W8 (.setcc .c (.reg (.low .r8 .W8))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .r9 .W64) (.reg (.low .rbx .W64))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r10 .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .r10 .W64)) (.imm8 (.int64 4))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rax)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .r9)) (some (.mk .r10 .W8)) (.int64 0))) (.avx (.xmm
    .mm0))))),
  (.instr (.regular .W64 .W64 (.lea (.low .r9 .W64) (.mk (some (.reg .r14)) (some (.mk .r8 .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .r9 .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.cmp (.mem (.mk (some (.reg .rax)) none (.int64 16))) (.regOrMem (.reg (.low .rdi
    .W64)))))),
  (.instr (.regular .W64 .W64 (.lea (.low .r10 .W64) (.mk (some (.reg .rcx)) none (.int64 (-32)))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .r10 .W64) (.reg (.low .rbx .W64))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rax)) none (.int64 16)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .r10)) (some (.mk .r9 .W8)) (.int64 0))) (.avx (.xmm
    .mm0))))),
  (.instr (.regular .W64 .W64 (.adc (.reg (.low .r14 .W64)) (.regOrMem (.reg (.low .r8 .W64)))))),
  (.instr (.regular .W64 .W64 (.lea (.low .r8 .W64) (.mk (some (.reg .rcx)) none (.int64 (-48)))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r9 .W32)) (.regOrMem (.reg (.low .r9 .W32)))))),
  (.instr (.regular .W64 .W64 (.cmp (.mem (.mk (some (.reg .rax)) none (.int64 32))) (.regOrMem (.reg (.low .rdi
    .W64)))))),
  (.instr (.regular .W64 .W8 (.setcc .c (.reg (.low .r9 .W8))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .r8 .W64) (.reg (.low .rbx .W64))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r10 .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .r10 .W64)) (.imm8 (.int64 4))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rax)) none (.int64 32)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .r8)) (some (.mk .r10 .W8)) (.int64 0))) (.avx (.xmm
    .mm0))))),
  (.instr (.regular .W64 .W64 (.lea (.low .r8 .W64) (.mk (some (.reg .r14)) (some (.mk .r9 .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rcx .W64)) (.imm (.int64 (-64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .r8 .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.cmp (.mem (.mk (some (.reg .rax)) none (.int64 48))) (.regOrMem (.reg (.low .rdi
    .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r10 .W64)) (.regOrMem (.reg (.low .rcx .W64)))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .r10 .W64) (.reg (.low .rbx .W64))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rax)) none (.int64 48)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .r10)) (some (.mk .r8 .W8)) (.int64 0))) (.avx (.xmm
    .mm0))))),
  (.instr (.regular .W64 .W64 (.adc (.reg (.low .r14 .W64)) (.regOrMem (.reg (.low .r9 .W64)))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.imm (.int64 64))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rsi .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .c ".LSortByClosure04_56"))),
  (.label ".LSortByClosure04_57"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .rdx .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rsi .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rsi .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .nc ".LSortByClosure04_59"))),
  (.align 16 (some 0x90)),
  (.label ".LSortByClosure04_90"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.mem (.mk (some (.reg .rax)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rcx .W64)) (.imm (.int64 (-16)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r8 .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .r8 .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rdi .W64)) (.regOrMem (.mem (.mk (some (.reg .r13)) (some (.mk .rbp
    .W8)) (.int64 0))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .rcx .W64)))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .rdi .W64) (.reg (.low .rbx .W64))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rax)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rdi)) (some (.mk .r8 .W8)) (.int64 0))) (.avx (.xmm
    .mm0))))),
  (.instr (.regular .W64 .W64 (.adc (.reg (.low .r14 .W64)) (.imm (.int64 0))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.imm (.int64 16))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rsi .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .c ".LSortByClosure04_90"))),
  (.label ".LSortByClosure04_59"),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .r11 .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LSortByClosure04_61"))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rdx .W64)) (.imm8 (.int64 4))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rax)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rcx)) (some (.mk .rdx .W8)) (.int64 (-16)))) (.avx (.xmm
    .mm0))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rcx .W64)) (.imm (.int64 (-16)))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.imm (.int64 16))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .r11 .W64)))))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LSortByClosure04_54") .after_current_instruction))))),
  (.align 16 (some 0x90)),
  (.label ".LSortByClosure04_61"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rdx .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .rbx .W64))))))]

def sortByClosure04_2 : List Directive := [
  (.instr (.regular .W64 .W64 (.mov (.mem (.mk (some (.reg .rsp)) none (.int64 24))) (.regOrMem (.reg (.low .rdx
    .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r15 .W64)) (.regOrMem (.reg (.low .r11 .W64)))))),
  (.instr (.regular .W64 .W64 (.call (.mem (.mk (some .rip) none (.sub (.label "memcpy@GOTPCREL")
    .after_current_instruction)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r11 .W64)) (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W64 (.lea (.low .r9 .W64) (.mk (some (.reg .rbx)) (some (.mk .r12 .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r8 .W64)) (.imm (.int64 1152921504606846974))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W64 (.sub (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LSortByClosure04_68"))),
  (.instr (.regular .W64 .W64 (.lea (.low .rax .W64) (.mk (some (.reg .r14)) none (.int64 1))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r11 .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .nz ".LSortByClosure04_64"))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .rax .W32)) (.regOrMem (.reg (.low .rax .W32)))))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LSortByClosure04_67") .after_current_instruction))))),
  (.align 16 (some 0x90)),
  (.label ".LSortByClosure04_64"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .rsi .W64)))))),
  (.instr (.regular .W64 .W64 (.and (.reg (.low .rcx .W64)) (.imm (.int64 (-2)))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rax .W64) (.mk (some (.reg .r13)) none (.int64 16))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    24))))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rax .W64) (.mk (some (.reg .rbx)) none (.int64 (-16)))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .r12 .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .rax .W32)) (.regOrMem (.reg (.low .rax .W32)))))),
  (.align 16 (some 0x90)),
  (.label ".LSortByClosure04_65"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .r12)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rdx)) none (.int64 (-16)))) (.avx (.xmm .mm0))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.imm (.int64 2))))),
  (.instr (.regular .W64 .W64 (.xor (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .r8 .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rdi .W64)) (.imm8 (.int64 4))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .r9)) (some (.mk .rdi .W8)) (.int64
    0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rdx)) none (.int64 0))) (.avx (.xmm .mm0))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rdx .W64)) (.imm (.int64 32))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .r12 .W64)) (.imm (.int64 (-32)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .nz ".LSortByClosure04_65"))),
  (.instr (.regular .W64 .W8 (.test (.reg (.low .rsi .W8)) (.imm (.int64 1))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LSortByClosure04_68"))),
  (.label ".LSortByClosure04_67"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    24))))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.not (.reg (.low .rdx .W64))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rdx .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rax .W64)) (.imm8 (.int64 4))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .r9)) (some (.mk .rdx .W8)) (.int64
    0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rcx)) (some (.mk .rax .W8)) (.int64 0))) (.avx (.xmm
    .mm0))))),
  (.label ".LSortByClosure04_68"),
  (.instr (.regular .W64 .W64 (.test (.reg (.low .r14 .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r12 .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    40))))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LSortByClosure04_71"))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r11 .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .c ".LSortByClosure04_91"))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    24))))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rbp .W32)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    8))))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .r8 .W32)) (.regOrMem (.reg (.low .rbp .W32)))))),
  (.instr (.regular .W64 .W64 (.lea (.low .r9 .W64) (.mk (some (.reg .rsp)) none (.int64 48))))),
  (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label
    "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6stable9quicksort9quicksortTjyENCINvMNtCsgFX3jaOk65H_5alloc5sliceSB15_7sort_byNCINvXs1o_NtNtNtB1h_11collections5btree3mapINtB24_8BTreeMapjyEINtNtNtNtBa_4iter6traits7collect12FromIteratorB15_E9from_iterINtNtNtB31_8adapters3zip3ZipINtNtNtB1h_3vec9into_iter8IntoIterjEIB4m_yEEE0E0ECs2L9M1WNSt1a_8verifier")
    .after_current_instruction))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r11 .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r14 .W64)) (.imm (.int64 33))))),
  (.instr (.regular .W64 .W64 (.jcc .nc ".LSortByClosure04_8"))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LSortByClosure04_1") .after_current_instruction))))),
  (.align 16 (some 0x90)),
  (.label ".LSortByClosure04_71"),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r12 .W64)) (.regOrMem (.reg (.low .r11 .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .c ".LSortByClosure04_41"))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r12 .W64)) (.regOrMem (.reg (.low .r11 .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .r12 .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rcx .W64) (.mk (some (.reg .rbx)) (some (.mk .r12 .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r15 .W32)) (.regOrMem (.reg (.low .r15 .W32)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r9 .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    32))))))),
  (.align 16 (some 0x90)),
  (.label ".LSortByClosure04_73"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .r9 .W64)))))),
  (.instr (.regular .W64 .W64 (.sub (.reg (.low .rsi .W64)) (.imm (.int64 3))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rdx .W32)) (.imm (.int64 0))))),
  (.instr (.regular .W64 .W64 (.cmovcc .nc (.low .rdx .W64) (.reg (.low .rsi .W64))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rdx .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rdx .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .nc ".LSortByClosure04_76"))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.mem (.mk (some (.reg .r13)) (some (.mk .rbp
    .W8)) (.int64 0))))))),
  (.align 16 (some 0x90)),
  (.label ".LSortByClosure04_75"),
  (.instr (.regular .W64 .W64 (.lea (.low .rdi .W64) (.mk (some (.reg .rcx)) none (.int64 (-16)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r8 .W64)) (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .r8 .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rsi .W64)) (.regOrMem (.mem (.mk (some (.reg .rax)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W64 (.cmovcc .nc (.low .rdi .W64) (.reg (.low .rbx .W64))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rax)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rdi)) (some (.mk .r8 .W8)) (.int64 0))) (.avx (.xmm
    .mm0))))),
  (.instr (.regular .W64 .W64 (.sbb (.reg (.low .r15 .W64)) (.imm (.int64 (-1)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rdi .W64)) (.imm8 (.int64 4)))))]

def sortByClosure04_3 : List Directive := [
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rsi .W64)) (.regOrMem (.mem (.mk (some (.reg .rax)) none (.int64
    16))))))),
  (.instr (.regular .W64 .W64 (.lea (.low .r8 .W64) (.mk (some (.reg .rcx)) none (.int64 (-32)))))),
  (.instr (.regular .W64 .W64 (.cmovcc .nc (.low .r8 .W64) (.reg (.low .rbx .W64))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rax)) none (.int64 16)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .r8)) (some (.mk .rdi .W8)) (.int64 0))) (.avx (.xmm
    .mm0))))),
  (.instr (.regular .W64 .W64 (.sbb (.reg (.low .r15 .W64)) (.imm (.int64 (-1)))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rdi .W64) (.mk (some (.reg .rcx)) none (.int64 (-48)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r8 .W64)) (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .r8 .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rsi .W64)) (.regOrMem (.mem (.mk (some (.reg .rax)) none (.int64
    32))))))),
  (.instr (.regular .W64 .W64 (.cmovcc .nc (.low .rdi .W64) (.reg (.low .rbx .W64))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rax)) none (.int64 32)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rdi)) (some (.mk .r8 .W8)) (.int64 0))) (.avx (.xmm
    .mm0))))),
  (.instr (.regular .W64 .W64 (.sbb (.reg (.low .r15 .W64)) (.imm (.int64 (-1)))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rcx .W64)) (.imm (.int64 (-64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rdi .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rsi .W64)) (.regOrMem (.mem (.mk (some (.reg .rax)) none (.int64
    48))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r8 .W64)) (.regOrMem (.reg (.low .rcx .W64)))))),
  (.instr (.regular .W64 .W64 (.cmovcc .nc (.low .r8 .W64) (.reg (.low .rbx .W64))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rax)) none (.int64 48)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .r8)) (some (.mk .rdi .W8)) (.int64 0))) (.avx (.xmm
    .mm0))))),
  (.instr (.regular .W64 .W64 (.sbb (.reg (.low .r15 .W64)) (.imm (.int64 (-1)))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.imm (.int64 64))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rdx .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .c ".LSortByClosure04_75"))),
  (.label ".LSortByClosure04_76"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .r9 .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rdx .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rdx .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .nc ".LSortByClosure04_78"))),
  (.align 16 (some 0x90)),
  (.label ".LSortByClosure04_92"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.mem (.mk (some (.reg .r13)) (some (.mk .rbp
    .W8)) (.int64 0))))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rcx .W64)) (.imm (.int64 (-16)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rdi .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rsi .W64)) (.regOrMem (.mem (.mk (some (.reg .rax)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .rcx .W64)))))),
  (.instr (.regular .W64 .W64 (.cmovcc .nc (.low .rsi .W64) (.reg (.low .rbx .W64))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rax)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rsi)) (some (.mk .rdi .W8)) (.int64 0))) (.avx (.xmm
    .mm0))))),
  (.instr (.regular .W64 .W64 (.sbb (.reg (.low .r15 .W64)) (.imm (.int64 (-1)))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.imm (.int64 16))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rdx .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .c ".LSortByClosure04_92"))),
  (.label ".LSortByClosure04_78"),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r9 .W64)) (.regOrMem (.reg (.low .r11 .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LSortByClosure04_80"))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rcx .W64)) (.imm (.int64 (-16)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rdx .W64)) (.imm8 (.int64 4))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rax)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rbx)) (some (.mk .rdx .W8)) (.int64 0))) (.avx (.xmm
    .mm0))))),
  (.instr (.regular .W64 .W64 (.inc (.reg (.low .r15 .W64))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.imm (.int64 16))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r9 .W64)) (.regOrMem (.reg (.low .r11 .W64)))))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LSortByClosure04_73") .after_current_instruction))))),
  (.align 16 (some 0x90)),
  (.label ".LSortByClosure04_80"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rbp .W64)) (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rbp .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .rbp .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r14 .W64)) (.regOrMem (.reg (.low .r11 .W64)))))),
  (.instr (.regular .W64 .W64 (.call (.mem (.mk (some .rip) none (.sub (.label "memcpy@GOTPCREL")
    .after_current_instruction)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.sub (.reg (.low .r14 .W64)) (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LSortByClosure04_10"))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r8 .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .r8 .W64)) (.regOrMem (.reg (.low .rbp .W64)))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rax .W64) (.mk (some (.reg .r15)) none (.int64 1))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.lea (.low .r10 .W64) (.mk (some (.reg .rbx)) (some (.mk .r12 .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.jcc .nz ".LSortByClosure04_83"))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .rax .W32)) (.regOrMem (.reg (.low .rax .W32)))))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LSortByClosure04_86") .after_current_instruction))))),
  (.label ".LSortByClosure04_83"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.and (.reg (.low .rcx .W64)) (.imm (.int64 (-2)))))),
  (.instr (.regular .W64 .W64 (.lea (.low .r9 .W64) (.mk none (some (.mk .rbp .W8)) (.int64 16))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .r9 .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rax .W64) (.mk (some (.reg .rbx)) none (.int64 (-16)))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .r12 .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .rax .W32)) (.regOrMem (.reg (.low .rax .W32)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.imm (.int64 1152921504606846974))))),
  (.align 16 (some 0x90)),
  (.label ".LSortByClosure04_84"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .r12)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .r9)) none (.int64 (-16)))) (.avx (.xmm .mm0))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.imm (.int64 2))))),
  (.instr (.regular .W64 .W64 (.xor (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .rdi .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rsi .W64)) (.imm8 (.int64 4))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .r10)) (some (.mk .rsi .W8)) (.int64
    0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .r9)) none (.int64 0))) (.avx (.xmm .mm0))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .r9 .W64)) (.imm (.int64 32))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .r12 .W64)) (.imm (.int64 (-32))))))]

def sortByClosure04_4 : List Directive := [
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .nz ".LSortByClosure04_84"))),
  (.instr (.regular .W64 .W8 (.test (.reg (.low .r14 .W8)) (.imm (.int64 1))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LSortByClosure04_87"))),
  (.label ".LSortByClosure04_86"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.not (.reg (.low .rcx .W64))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rcx .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rax .W64)) (.imm8 (.int64 4))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .r10)) (some (.mk .rcx .W8)) (.int64
    0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .r8)) (some (.mk .rax .W8)) (.int64 0))) (.avx (.xmm
    .mm0))))),
  (.label ".LSortByClosure04_87"),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r12 .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    40))))))),
  (.instr (.regular .W64 .W64 (.jcc .c ".LSortByClosure04_89"))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r15 .W64)) (.regOrMem (.reg (.low .r8 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r13 .W64)) (.regOrMem (.reg (.low .r8 .W64)))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rax .W32)) (.imm (.int64 0))))),
  (.instr (.regular .W64 .W64 (.mov (.mem (.mk (some (.reg .rsp)) none (.int64 16))) (.regOrMem (.reg (.low .rax
    .W64)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r14 .W64)) (.imm (.int64 33))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rbp .W32)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    8))))))),
  (.instr (.regular .W64 .W64 (.jcc .nc ".LSortByClosure04_7"))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LSortByClosure04_2") .after_current_instruction))))),
  (.label ".LSortByClosure04_9"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .r11 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .r8 .W32)) (.imm (.int64 1))))),
  (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label
    "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6stable5drift4sortTjyENCINvMNtCsgFX3jaOk65H_5alloc5sliceSBW_7sort_byNCINvXs1o_NtNtNtB18_11collections5btree3mapINtB1U_8BTreeMapjyEINtNtNtNtBa_4iter6traits7collect12FromIteratorBW_E9from_iterINtNtNtB2R_8adapters3zip3ZipINtNtNtB18_3vec9into_iter8IntoIterjEIB4b_yEEE0E0ECs2L9M1WNSt1a_8verifier")
    .after_current_instruction))))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LSortByClosure04_10") .after_current_instruction))))),
  (.label ".LSortByClosure04_4"),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r14 .W64)) (.imm (.int64 7))))),
  (.instr (.regular .W64 .W64 (.jcc .be ".LSortByClosure04_12"))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (.mk (some (.reg .r15)) none (.int64
    16))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.mem (.mk (some (.reg .r15)) none (.int64
    48))))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r8 .W32)) (.regOrMem (.reg (.low .r8 .W32)))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .rsi .W32)) (.regOrMem (.reg (.low .rsi .W32)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rax .W64)) (.regOrMem (.mem (.mk (some (.reg .r15)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W8 (.setcc .nc (.reg (.low .r8 .W8))))),
  (.instr (.regular .W64 .W8 (.setcc .c (.reg (.low .rsi .W8))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .rdx .W32)) (.regOrMem (.reg (.low .rdx .W32)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rcx .W64)) (.regOrMem (.mem (.mk (some (.reg .r15)) none (.int64
    32))))))),
  (.instr (.regular .W64 .W8 (.setcc .c (.reg (.low .rdx .W8))))),
  (.instr (.regular .W64 .W32 (.shl (.reg (.low .rsi .W32)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rcx .W64) (.mk (some (.reg .r15)) (some (.mk .rsi .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W32 (.shl (.reg (.low .r8 .W32)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rax .W64) (.mk (some (.reg .r15)) (some (.mk .r8 .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .r9 .W32)) (.regOrMem (.reg (.low .rdx .W32)))))),
  (.instr (.regular .W64 .W32 (.shl (.reg (.low .r9 .W32)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rdi .W64) (.mk (some (.reg .r15)) (some (.mk .r9 .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rdi .W64)) (.imm (.int64 32))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .rdx .W32)) (.imm (.int64 3))))),
  (.instr (.regular .W64 .W32 (.shl (.reg (.low .rdx .W32)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r9 .W64)) (.regOrMem (.mem (.mk (some (.reg .r15)) (some (.mk .r9
    .W8)) (.int64 32))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r10 .W64)) (.regOrMem (.mem (.mk (some (.reg .r15)) (some (.mk .rdx
    .W8)) (.int64 0))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r8 .W64)) (.regOrMem (.mem (.mk (some (.reg .r15)) (some (.mk .r8
    .W8)) (.int64 0))))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r10 .W64)) (.regOrMem (.reg (.low .r8 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r11 .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .r11 .W64) (.reg (.low .rdi .W64))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r9 .W64)) (.regOrMem (.mem (.mk (some (.reg .r15)) (some (.mk .rsi
    .W8)) (.int64 0))))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .r11 .W64) (.reg (.low .rcx .W64))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .rcx .W64) (.reg (.low .rdi .W64))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rdx .W64) (.mk (some (.reg .r15)) (some (.mk .rdx .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .rdi .W64) (.reg (.low .rax .W64))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r10 .W64)) (.regOrMem (.reg (.low .r8 .W64)))))),
  (.instr (.regular .W64 .W64 (.cmovcc .nc (.low .rax .W64) (.reg (.low .rdx .W64))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .rdi .W64) (.reg (.low .rdx .W64))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.mem (.mk (some (.reg .rdi)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rdx .W64)) (.regOrMem (.mem (.mk (some (.reg .r11)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .r11 .W64)))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .rdx .W64) (.reg (.low .rdi .W64))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .rdi .W64) (.reg (.low .r11 .W64))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rcx)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rbx)) none (.int64 0))) (.avx (.xmm .mm0))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rdx)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rbx)) none (.int64 16))) (.avx (.xmm .mm0))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rdi)) none (.int64 0)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rcx .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.mem (.mk (some (.reg .r15)) (some (.mk .rcx
    .W8)) (.int64 16))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.mem (.mk (some (.reg .r15)) (some (.mk .rcx
    .W8)) (.int64 48))))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r10 .W32)) (.regOrMem (.reg (.low .r10 .W32)))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r8 .W32)) (.regOrMem (.reg (.low .r8 .W32)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rdx .W64)) (.regOrMem (.mem (.mk (some (.reg .r15)) (some (.mk .rcx
    .W8)) (.int64 0))))))),
  (.instr (.regular .W64 .W8 (.setcc .nc (.reg (.low .r10 .W8))))),
  (.instr (.regular .W64 .W8 (.setcc .c (.reg (.low .r8 .W8))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .rsi .W32)) (.regOrMem (.reg (.low .rsi .W32)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rdi .W64)) (.regOrMem (.mem (.mk (some (.reg .r15)) (some (.mk .rcx
    .W8)) (.int64 32))))))),
  (.instr (.regular .W64 .W64 (.lea (.low .r9 .W64) (.mk (some (.reg .r15)) (some (.mk .rcx .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W8 (.setcc .c (.reg (.low .rsi .W8))))),
  (.instr (.regular .W64 .W32 (.shl (.reg (.low .r8 .W32)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W32 (.shl (.reg (.low .r10 .W32)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rdx .W64) (.mk (some (.reg .r9)) (some (.mk .r10 .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .r11 .W32)) (.regOrMem (.reg (.low .rsi .W32)))))),
  (.instr (.regular .W64 .W32 (.shl (.reg (.low .r11 .W32)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rdi .W64) (.mk (some (.reg .r11)) (some (.mk .r9 .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rdi .W64)) (.imm (.int64 32))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .rsi .W32)) (.imm (.int64 3))))),
  (.instr (.regular .W64 .W32 (.shl (.reg (.low .rsi .W32)) (.imm8 (.int64 4)))))]

def sortByClosure04_5 : List Directive := [
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r15 .W64)) (.regOrMem (.mem (.mk (some (.reg .rsi)) (some (.mk .r9
    .W8)) (.int64 0))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r10 .W64)) (.regOrMem (.mem (.mk (some (.reg .r10)) (some (.mk .r9
    .W8)) (.int64 0))))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r15 .W64)) (.regOrMem (.reg (.low .r10 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r13 .W64)) (.regOrMem (.reg (.low .rdx .W64)))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .r13 .W64) (.reg (.low .rdi .W64))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r11 .W64)) (.regOrMem (.mem (.mk (some (.reg .r9)) (some (.mk .r11
    .W8)) (.int64 32))))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r11 .W64)) (.regOrMem (.mem (.mk (some (.reg .r8)) (some (.mk .r9
    .W8)) (.int64 0))))))),
  (.instr (.regular .W64 .W64 (.lea (.low .r8 .W64) (.mk (some (.reg .r9)) (some (.mk .r8 .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .r13 .W64) (.reg (.low .r8 .W64))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .r8 .W64) (.reg (.low .rdi .W64))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rsi .W64) (.mk (some (.reg .r9)) (some (.mk .rsi .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .rdi .W64) (.reg (.low .rdx .W64))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r15 .W64)) (.regOrMem (.reg (.low .r10 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r15 .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    8))))))),
  (.instr (.regular .W64 .W64 (.cmovcc .nc (.low .rdx .W64) (.reg (.low .rsi .W64))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .rdi .W64) (.reg (.low .rsi .W64))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rbx)) none (.int64 32))) (.avx (.xmm .mm0))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.mem (.mk (some (.reg .rdi)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rsi .W64)) (.regOrMem (.mem (.mk (some (.reg .r13)) none (.int64
    0))))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rax)) none (.int64 0)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .r13 .W64)))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .rax .W64) (.reg (.low .rdi .W64))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rbx)) none (.int64 48))) (.avx (.xmm .mm0))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .rdi .W64) (.reg (.low .r13 .W64))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .r8)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rbx)) (some (.mk .rcx .W8)) (.int64 0))) (.avx (.xmm
    .mm0))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rax)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rbx)) (some (.mk .rcx .W8)) (.int64 16))) (.avx (.xmm
    .mm0))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rdi)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rbx)) (some (.mk .rcx .W8)) (.int64 32))) (.avx (.xmm
    .mm0))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rdx)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rbx)) (some (.mk .rcx .W8)) (.int64 48))) (.avx (.xmm
    .mm0))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rcx .W32)) (.imm (.int64 4))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.sub (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .c ".LSortByClosure04_14"))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LSortByClosure04_19") .after_current_instruction))))),
  (.label ".LSortByClosure04_12"),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .r15)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rbx)) none (.int64 0))) (.avx (.xmm .mm0))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rax .W64)) (.imm8 (.int64 4))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .r15)) (some (.mk .rax .W8)) (.int64
    0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rbx)) (some (.mk .rax .W8)) (.int64 0))) (.avx (.xmm
    .mm0))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rcx .W32)) (.imm (.int64 1))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.sub (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .nc ".LSortByClosure04_19"))),
  (.label ".LSortByClosure04_14"),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rax .W32)) (.regOrMem (.reg (.low .rcx .W32)))))),
  (.instr (.regular .W64 .W32 (.shl (.reg (.low .rax .W32)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .rcx .W64)))))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LSortByClosure04_15") .after_current_instruction))))),
  (.align 16 (some 0x90)),
  (.label ".LSortByClosure04_18"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r9 .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.label ".LSortByClosure04_45"),
  (.instr (.regular .W64 .W64 (.mov (.mem (.mk (some (.reg .r9)) none (.int64 0))) (.regOrMem (.reg (.low .rdi
    .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.mem (.mk (some (.reg .r9)) none (.int64 8))) (.regOrMem (.reg (.low .r8
    .W64)))))),
  (.label ".LSortByClosure04_46"),
  (.instr (.regular .W64 .W64 (.inc (.reg (.low .rsi .W64))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.imm (.int64 16))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LSortByClosure04_19"))),
  (.label ".LSortByClosure04_15"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r8 .W64)) (.regOrMem (.reg (.low .rsi .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .r8 .W64)) (.imm8 (.int64 4))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .r15)) (some (.mk .r8 .W8)) (.int64
    0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rbx)) (some (.mk .r8 .W8)) (.int64 0))) (.avx (.xmm
    .mm0))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.mem (.mk (some (.reg .rbx)) (some (.mk .r8
    .W8)) (.int64 0))))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rdi .W64)) (.regOrMem (.mem (.mk (some (.reg .rbx)) (some (.mk .r8
    .W8)) (.int64 (-16)))))))),
  (.instr (.regular .W64 .W64 (.jcc .nc ".LSortByClosure04_46"))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .r8 .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r8 .W64)) (.regOrMem (.mem (.mk (some (.reg .r8)) none (.int64
    8))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r10 .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.align 16 (some 0x90)),
  (.label ".LSortByClosure04_17"),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rbx)) (some (.mk .r10 .W8)) (.int64
    (-16))))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rbx)) (some (.mk .r10 .W8)) (.int64 0))) (.avx (.xmm
    .mm0))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r10 .W64)) (.imm (.int64 16))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LSortByClosure04_18"))),
  (.instr (.regular .W64 .W64 (.lea (.low .r9 .W64) (.mk (some (.reg .r10)) none (.int64 (-16)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rdi .W64)) (.regOrMem (.mem (.mk (some (.reg .rbx)) (some (.mk .r10
    .W8)) (.int64 (-32)))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r10 .W64)) (.regOrMem (.reg (.low .r9 .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .c ".LSortByClosure04_17"))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .r9 .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LSortByClosure04_45") .after_current_instruction))))),
  (.label ".LSortByClosure04_19"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .r12 .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rsi .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rax .W64) (.mk (some (.reg .rbx)) (some (.mk .rsi .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .rdx .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .nc ".LSortByClosure04_29"))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rdi .W32)) (.regOrMem (.reg (.low .rcx .W32)))))),
  (.instr (.regular .W64 .W32 (.shl (.reg (.low .rdi .W32)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LSortByClosure04_21") .after_current_instruction))))),
  (.label ".LSortByClosure04_24")]

def sortByClosure04_6 : List Directive := [
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r10 .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.label ".LSortByClosure04_27"),
  (.instr (.regular .W64 .W64 (.mov (.mem (.mk (some (.reg .r10)) none (.int64 0))) (.regOrMem (.reg (.low .r8
    .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.mem (.mk (some (.reg .r10)) none (.int64 8))) (.regOrMem (.reg (.low .r9
    .W64)))))),
  (.label ".LSortByClosure04_28"),
  (.instr (.regular .W64 .W64 (.inc (.reg (.low .rcx .W64))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rdi .W64)) (.imm (.int64 16))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .rdx .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LSortByClosure04_29"))),
  (.label ".LSortByClosure04_21"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r9 .W64)) (.regOrMem (.reg (.low .rcx .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .r9 .W64)) (.imm8 (.int64 4))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rsi)) (some (.mk .r9 .W8)) (.int64
    0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rax)) (some (.mk .r9 .W8)) (.int64 0))) (.avx (.xmm
    .mm0))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r8 .W64)) (.regOrMem (.mem (.mk (some (.reg .rax)) (some (.mk .r9
    .W8)) (.int64 0))))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r8 .W64)) (.regOrMem (.mem (.mk (some (.reg .rax)) (some (.mk .r9
    .W8)) (.int64 (-16)))))))),
  (.instr (.regular .W64 .W64 (.jcc .nc ".LSortByClosure04_28"))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .r9 .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r9 .W64)) (.regOrMem (.mem (.mk (some (.reg .r9)) none (.int64
    8))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r11 .W64)) (.regOrMem (.reg (.low .rdi .W64)))))),
  (.align 16 (some 0x90)),
  (.label ".LSortByClosure04_23"),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .rax)) (some (.mk .r11 .W8)) (.int64
    (-16))))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rax)) (some (.mk .r11 .W8)) (.int64 0))) (.avx (.xmm
    .mm0))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r11 .W64)) (.imm (.int64 16))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LSortByClosure04_24"))),
  (.instr (.regular .W64 .W64 (.lea (.low .r10 .W64) (.mk (some (.reg .r11)) none (.int64 (-16)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r8 .W64)) (.regOrMem (.mem (.mk (some (.reg .rax)) (some (.mk .r11
    .W8)) (.int64 (-32)))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r11 .W64)) (.regOrMem (.reg (.low .r10 .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .c ".LSortByClosure04_23"))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .r10 .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LSortByClosure04_27") .after_current_instruction))))),
  (.label ".LSortByClosure04_29"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .rcx .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.lea (.low .r8 .W64) (.mk (some (.reg .r15)) (some (.mk .rcx .W8)) (.int64 0))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .r8 .W64)) (.imm (.int64 (-16)))))),
  (.instr (.regular .W64 .W64 (.mov (.mem (.mk (some (.reg .rsp)) none (.int64 16))) (.regOrMem (.reg (.low .rcx
    .W64)))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rdx .W64) (.mk (some (.reg .rbx)) (some (.mk .rcx .W8)) (.int64 (-16)))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rcx .W64) (.mk (some (.reg .rax)) none (.int64 (-16)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LSortByClosure04_30") .after_current_instruction))))),
  (.align 16 (some 0x90)),
  (.label ".LSortByClosure04_34"),
  (.instr (.regular .W64 .W8 (.mov (.reg (.low .r10 .W8)) (.regOrMem (.reg (.low .r15 .W8)))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .r15 .W32)) (.imm (.int64 0))))),
  (.instr (.regular .W64 .W64 (.sbb (.reg (.low .r15 .W64)) (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W32 (.shl (.reg (.low .r10 .W32)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .r10 .W64)))))),
  (.instr (.regular .W64 .W32 (.movzx (w' := .W8) (.reg (.low .r10 .W32)) (.mem (.mk (some (.reg .rsp)) none (.int64
    32)))))),
  (.instr (.regular .W64 .W8 (.mov (.reg (.low .r9 .W8)) (.regOrMem (.reg (.low .r10 .W8)))))),
  (.instr (.regular .W64 .W32 (.shl (.reg (.low .r9 .W32)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .r9 .W64)))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rdi .W64)) (.imm (.int64 16))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .r13)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .r8)) none (.int64 0))) (.avx (.xmm .mm0))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .r11 .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rdx .W64)) (.regOrMem (.reg (.low .r11 .W64)))))),
  (.instr (.regular .W64 .W64 (.shl (.reg (.low .r15 .W64)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .r8 .W64)) (.imm (.int64 (-16)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r12 .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    24))))))),
  (.instr (.regular .W64 .W64 (.dec (.reg (.low .r12 .W64))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LSortByClosure04_35"))),
  (.label ".LSortByClosure04_30"),
  (.instr (.regular .W64 .W64 (.mov (.mem (.mk (some (.reg .rsp)) none (.int64 24))) (.regOrMem (.reg (.low .r12
    .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r15 .W64)) (.regOrMem (.mem (.mk (some (.reg .rax)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r9 .W32)) (.regOrMem (.reg (.low .r9 .W32)))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r10 .W32)) (.regOrMem (.reg (.low .r10 .W32)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r11 .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r15 .W64)) (.regOrMem (.mem (.mk (some (.reg .rsi)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W8 (.setcc .nc (.mem (.mk (some (.reg .rsp)) none (.int64 32)))))),
  (.instr (.regular .W64 .W8 (.setcc .c (.reg (.low .r15 .W8))))),
  (.instr (.regular .W64 .W64 (.jcc .c ".LSortByClosure04_32"))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r11 .W64)) (.regOrMem (.reg (.low .rsi .W64)))))),
  (.label ".LSortByClosure04_32"),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .r11)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rdi)) none (.int64 0))) (.avx (.xmm .mm0))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r12 .W64)) (.regOrMem (.mem (.mk (some (.reg .rdx)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rbp .W64)) (.regOrMem (.mem (.mk (some (.reg .rcx)) none (.int64
    0))))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r12 .W64)) (.regOrMem (.reg (.low .rbp .W64)))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .r11 .W32)) (.imm (.int64 0))))),
  (.instr (.regular .W64 .W64 (.adc (.reg (.low .r11 .W64)) (.imm (.int64 (-1)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r13 .W64)) (.regOrMem (.reg (.low .rcx .W64)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .r12 .W64)) (.regOrMem (.reg (.low .rbp .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .c ".LSortByClosure04_34"))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r13 .W64)) (.regOrMem (.reg (.low .rdx .W64)))))),
  (.instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label ".LSortByClosure04_34") .after_current_instruction))))),
  (.label ".LSortByClosure04_35"),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rcx .W64)) (.imm (.int64 16))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rdx .W64)) (.imm (.int64 16))))),
  (.instr (.regular .W64 .W8 (.test (.reg (.low .r14 .W8)) (.imm (.int64 1))))),
  (.instr (.regular .W64 .W64 (.jcc .nz ".LSortByClosure04_36"))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rdx .W64)))))),
  (.instr (.regular .W64 .W8 (.setcc .nz (.reg (.low .rax .W8))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .rcx .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .nz ".LSortByClosure04_38"))),
  (.label ".LSortByClosure04_39"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r15 .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    8)))))))]

def sortByClosure04_7 : List Directive := [
  (.instr (.regular .W64 .W8 (.test (.reg (.low .rax .W8)) (.regOrMem (.reg (.low .rax .W8)))))),
  (.instr (.regular .W64 .W64 (.jcc .nz ".LSortByClosure04_40"))),
  (.label ".LSortByClosure04_10"),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 72))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .rbx .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .r12 .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .r13 .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .r14 .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .r15 .W64))))),
  (.instr (.regular .W64 .W64 (.pop (.reg (.low .rbp .W64))))),
  (.instr (.regular .W64 .W64 .ret)),
  (.label ".LSortByClosure04_36"),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r8 .W32)) (.regOrMem (.reg (.low .r8 .W32)))))),
  (.instr (.regular .W64 .W32 (.xor (.reg (.low .r9 .W32)) (.regOrMem (.reg (.low .r9 .W32)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .rcx .W64)))))),
  (.instr (.regular .W64 .W8 (.setcc .nc (.reg (.low .r8 .W8))))),
  (.instr (.regular .W64 .W8 (.setcc .c (.reg (.low .r9 .W8))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r10 .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.cmovcc .c (.low .r10 .W64) (.reg (.low .rsi .W64))))),
  (.instr (.avx .W64 .W128 (.vmovups (.avx (.xmm .mm0)) (.mem (.mk (some (.reg .r10)) none (.int64 0)))))),
  (.instr (.avx .W64 .W128 (.vmovups (.mem (.mk (some (.reg .rdi)) none (.int64 0))) (.avx (.xmm .mm0))))),
  (.instr (.regular .W64 .W32 (.shl (.reg (.low .r9 .W32)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .r9 .W64)))))),
  (.instr (.regular .W64 .W32 (.shl (.reg (.low .r8 .W32)) (.imm8 (.int64 4))))),
  (.instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .r8 .W64)))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rdx .W64)))))),
  (.instr (.regular .W64 .W8 (.setcc .nz (.reg (.low .rax .W8))))),
  (.instr (.regular .W64 .W64 (.cmp (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .rcx .W64)))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LSortByClosure04_39"))),
  (.label ".LSortByClosure04_38"),
  (.instr (.regular .W64 .W8 (.mov (.reg (.low .rax .W8)) (.imm (.int64 1))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r15 .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    8))))))),
  (.instr (.regular .W64 .W8 (.test (.reg (.low .rax .W8)) (.regOrMem (.reg (.low .rax .W8)))))),
  (.instr (.regular .W64 .W64 (.jcc .z ".LSortByClosure04_10"))),
  (.label ".LSortByClosure04_40"),
  (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label
    "_RNvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6shared9smallsort22panic_on_ord_violation")
    .after_current_instruction))))),
  (.label ".LSortByClosure04_41"),
  (.instr (.regular .W64 .W64 .ud2)),
  (.label ".LSortByClosure04_91"),
  (.instr (.regular .W64 .W64 (.lea (.low .rdi .W64) (.mk (some .rip) none (.sub (.label
    ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.103") .after_current_instruction))))),
  (.instr (.regular .W64 .W64 (.lea (.low .rdx .W64) (.mk (some .rip) none (.sub (.label
    ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.21") .after_current_instruction))))),
  (.instr (.regular .W64 .W32 (.mov (.reg (.low .rsi .W32)) (.imm (.int64 19))))),
  (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label "_RNvNtCskADBYZwJmSU_4core9panicking9panic_fmt")
    .after_current_instruction))))),
  (.label ".LSortByClosure04_89"),
  (.instr (.regular .W64 .W64 (.lea (.low .rcx .W64) (.mk (some .rip) none (.sub (.label
    ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.22") .after_current_instruction))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .rdx .W64)))))),
  (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label "_RNvNtNtCskADBYZwJmSU_4core5slice5index16slice_index_fail")
    .after_current_instruction))))),
  (.label ".LSortByClosure04_42"),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .r14 .W64)) (.regOrMem (.reg (.low .rax .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .r15 .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rsi .W64)) (.regOrMem (.reg (.low .rbx .W64)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdx .W64)) (.regOrMem (.mem (.mk (some (.reg .rsp)) none (.int64
    16))))))),
  (.instr (.regular .W64 .W64 (.call (.mem (.mk (some .rip) none (.sub (.label "memcpy@GOTPCREL")
    .after_current_instruction)))))),
  (.instr (.regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.reg (.low .r14 .W64)))))),
  (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label "_Unwind_Resume@PLT") .after_current_instruction)))))]

/-- `SortByClosure04` as the second reader has it. -/
def sortByClosure04 : Program := List.flatten [sortByClosure04_0, sortByClosure04_1, sortByClosure04_2,
    sortByClosure04_3, sortByClosure04_4, sortByClosure04_5,
    sortByClosure04_6, sortByClosure04_7]

/-- **The six functions as the second reader finds them** in the pinned assembly, each with its symbol. -/
def moreParsed : List (String × Program) := [
    ("_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtNtNtCsgFX3jaOk65H_5alloc11collections5btree3map8BTreeMapjyEECs2L9M1WNSt1a_8verifier",
      mapBTreeMap),
    ("_RINvNtNtNtCskADBYZwJmSU_4core5slice4sort6stable14driftsort_mainTjyENCINvMNtCsgFX3jaOk65H_5alloc5sliceSBZ_7sort_byNCINvXs1o_NtNtNtB1b_11collections5btree3mapINtB1X_8BTreeMapjyEINtNtNtNtB8_4iter6traits7collect12FromIteratorBZ_E9from_iterINtNtNtB2U_8adapters3zip3ZipINtNtNtB1b_3vec9into_iter8IntoIterjEIB4e_yEEE0E0INtB4i_3VecBZ_EECs2L9M1WNSt1a_8verifier",
      pairDriftsortMain),
    ("_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6shared5pivot11median3_recTjyENCINvMNtCsgFX3jaOk65H_5alloc5sliceSB14_7sort_byNCINvXs1o_NtNtNtB1g_11collections5btree3mapINtB23_8BTreeMapjyEINtNtNtNtBa_4iter6traits7collect12FromIteratorB14_E9from_iterINtNtNtB30_8adapters3zip3ZipINtNtNtB1g_3vec9into_iter8IntoIterjEIB4l_yEEE0E0ECs2L9M1WNSt1a_8verifier",
      sortByClosure0),
    ("_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6shared9smallsort12sort8_stableTjyENCINvMNtCsgFX3jaOk65H_5alloc5sliceSB19_7sort_byNCINvXs1o_NtNtNtB1l_11collections5btree3mapINtB28_8BTreeMapjyEINtNtNtNtBa_4iter6traits7collect12FromIteratorB19_E9from_iterINtNtNtB35_8adapters3zip3ZipINtNtNtB1l_3vec9into_iter8IntoIterjEIB4q_yEEE0E0ECs2L9M1WNSt1a_8verifier",
      sortByClosure02),
    ("_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6stable5drift4sortTjyENCINvMNtCsgFX3jaOk65H_5alloc5sliceSBW_7sort_byNCINvXs1o_NtNtNtB18_11collections5btree3mapINtB1U_8BTreeMapjyEINtNtNtNtBa_4iter6traits7collect12FromIteratorBW_E9from_iterINtNtNtB2R_8adapters3zip3ZipINtNtNtB18_3vec9into_iter8IntoIterjEIB4b_yEEE0E0ECs2L9M1WNSt1a_8verifier",
      sortByClosure03),
    ("_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6stable9quicksort9quicksortTjyENCINvMNtCsgFX3jaOk65H_5alloc5sliceSB15_7sort_byNCINvXs1o_NtNtNtB1h_11collections5btree3mapINtB24_8BTreeMapjyEINtNtNtNtBa_4iter6traits7collect12FromIteratorB15_E9from_iterINtNtNtB31_8adapters3zip3ZipINtNtNtB1h_3vec9into_iter8IntoIterjEIB4m_yEEE0E0ECs2L9M1WNSt1a_8verifier",
      sortByClosure04) ]

end

private theorem mapBTreeMap_eq : ProverX64V3Clmul.Verifier.MapBTreeMap.code = mapBTreeMap := by
  decide +kernel

private theorem pairDriftsortMain_eq : ProverX64V3Clmul.Verifier.PairDriftsortMain.code = pairDriftsortMain := by
  decide +kernel

private theorem sortByClosure0_eq : ProverX64V3Clmul.Verifier.SortByClosure0.code = sortByClosure0 := by
  decide +kernel

private theorem sortByClosure02_eq : ProverX64V3Clmul.Verifier.SortByClosure02.code = sortByClosure02 := by
  decide +kernel

private theorem sortByClosure03_eq : ProverX64V3Clmul.Verifier.SortByClosure03.code = sortByClosure03 := by
  decide +kernel

private theorem sortByClosure04_eq : ProverX64V3Clmul.Verifier.SortByClosure04.code = sortByClosure04 := by
  decide +kernel

/-- **The six ingested functions are the assembly's**, by symbol and directive. -/
public theorem more_eq : proverFunctionsMore = moreParsed :=
    (congr (congrArg List.cons (congr (congrArg Prod.mk rfl) mapBTreeMap_eq))
    (congr (congrArg List.cons (congr (congrArg Prod.mk rfl) pairDriftsortMain_eq))
    (congr (congrArg List.cons (congr (congrArg Prod.mk rfl) sortByClosure0_eq))
    (congr (congrArg List.cons (congr (congrArg Prod.mk rfl) sortByClosure02_eq))
    (congr (congrArg List.cons (congr (congrArg Prod.mk rfl) sortByClosure03_eq))
    (congr (congrArg List.cons (congr (congrArg Prod.mk rfl) sortByClosure04_eq)) rfl))))))

#guard_axioms more_eq

end ProverAsm.Contract.Prove.PlacedMore
