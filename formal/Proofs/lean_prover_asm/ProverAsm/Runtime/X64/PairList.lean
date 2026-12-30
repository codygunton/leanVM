module

public import Bridge.ProverAsm.StatementX64.Functions
public import Bridge.ProverAsm.StatementX64.FunctionsMore
public import ProverAsm.Runtime.X64.PairPlace
import ProverAsm.Witness.ImageSplit
import ProverAsm.Heavy

/-!
# HELD: the 67 thread-local pairs are all of them

Written by `w1l-tlspairs/count.py`. `SecCode.place`: in a function of the program that `SecCode` accepts, each instruction that names a `tls_index` is at one of the
67 `places`. So the list that a run with the linker's moves takes (`pairs_run`) leaves out no place where the file differs from the program.

`SecCode` brings the question down to one form: `leaq l(%rip), %rdi`, and directly after it a direct call. The kernel finds the 179 places of this form in the 725
functions (`scan0`, …), and compares names only as literals. Nine other functions are called so, and `__tls_get_addr`.
-/

set_option maxRecDepth 100000

namespace ProverAsm.Runtime.X64

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Statement.X64

@[expose] public section

namespace PairList

/-- The 725 functions of the program. -/
def allFns : List (String × Program) := proverFunctions ++ proverFunctionsMore

/-- The label of `leaq l(%rip), %rdi`. -/
def leaLab : Directive → Option Label
  | .instr (.regular .W64 .W64 (.lea (.low .rdi .W64) ⟨some .rip, none, .sub (.label l) .after_current_instruction⟩)) => some l
  | _ => none

/-- The label of a direct call. -/
def callLab : Directive → Option Label
  | .instr (.regular .W64 .W64 (.call (.rel (.sub (.label l) .after_current_instruction)))) => some l
  | _ => none

/-- Function, place, the label in RDI, the callee. -/
abbrev Row := Nat × Nat × Label × Label

/-- The places of function `i` from `n` on. The test `ble` is always true: it makes the kernel compute `n`. -/
def calls (i : Nat) : Program → Nat → List Row
  | [], _ => []
  | d :: ds, n => bif Nat.ble 0 n then
      match leaLab d with
      | none => calls i ds (n + 1)
      | some l => match ds.head?.bind callLab with
        | none => calls i ds (n + 1)
        | some c => (i, n, l, c) :: calls i ds (n + 1)
    else []

/-- The places of the functions, from number `i` on. -/
def scan : List (String × Program) → Nat → List Row
  | [], _ => []
  | f :: fs, i => calls i f.2 0 ++ scan fs (i + 1)

/-- A row; without a callee it is `__tls_get_addr`. -/
abbrev Found := Nat × Nat × Label × Option Label

def row : Found → Row
  | (i, j, l, none) => (i, j, l, "__tls_get_addr@PLT")
  | (i, j, l, some c) => (i, j, l, c)

def place : Found → Option (Nat × Nat × Label)
  | (i, j, l, none) => some (i, j, l)
  | (_, _, _, some _) => none

def other : Found → Bool
  | (_, _, _, none) => true
  | (_, _, _, some c) => c != "__tls_get_addr@PLT"

/-- A `tls_index`. -/
def index0 : Label := "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@TLSLD"

/-- A `tls_index`. -/
def index1 : Label := "_RNvNCNKNvCsbEINLP2WzYj_8parallel9WORKER_ID0s_023___RUST_STD_INTERNAL_VAL@TLSLD"

/-- A `tls_index`. -/
def index2 : Label := "_RNvNCNKNvNtNtCs8ZKwes1zzDd_3std6thread9spawnhook11SPAWN_HOOKS0023___RUST_STD_INTERNAL_VAL@TLSLD"

/-- A `tls_index`. -/
def index3 : Label := "_RNvNCNKNvNvMNtNtCs8ZKwes1zzDd_3std4hash6randomNtBa_11RandomState3new4KEYS0s_023___RUST_STD_INTERNAL_VAL@TLSLD"

/-- A `tls_index`. -/
def index4 : Label := "_RNvNCNKNvNvNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt7scratch12with_scratch7SCRATCH0023___RUST_STD_INTERNAL_VAL@TLSLD"

/-- A `tls_index`. -/
def index5 : Label := "_RNvNtNtNtCs8ZKwes1zzDd_3std6thread7current2id2ID@TLSLD"

/-- A callee that is not `__tls_get_addr`. -/
def callee0 : Label := "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtNtNtCs8ZKwes1zzDd_3std11collections4hash3map7HashMapmINtNtCsgFX3jaOk65H_5alloc3vec3VecmEINtNtB4_4hash18BuildHasherDefaultNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute4FoldEEEB2J_"

/-- A callee that is not `__tls_get_addr`. -/
def callee1 : Label := "_RNvMNtNtNtNtCs8ZKwes1zzDd_3std3sys4sync6rwlock5futexNtB2_6RwLock14read_contended"

/-- A callee that is not `__tls_get_addr`. -/
def callee2 : Label := "_RNvMNtNtNtNtCs8ZKwes1zzDd_3std3sys4sync6rwlock5futexNtB2_6RwLock22wake_writer_or_readers"

/-- A callee that is not `__tls_get_addr`. -/
def callee3 : Label := "_RNvNtCskADBYZwJmSU_4core4cell22panic_already_borrowed"

/-- A callee that is not `__tls_get_addr`. -/
def callee4 : Label := "_RNvNtCskADBYZwJmSU_4core6option13unwrap_failed"

/-- A callee that is not `__tls_get_addr`. -/
def callee5 : Label := "_RNvNtNtCs8ZKwes1zzDd_3std6thread5local18panic_access_error"

/-- A callee that is not `__tls_get_addr`. -/
def callee6 : Label := "_RNvNtNtCskADBYZwJmSU_4core9panicking11panic_const23panic_const_div_by_zero"

/-- A callee that is not `__tls_get_addr`. -/
def callee7 : Label := "_RNvNtNtNtCskADBYZwJmSU_4core3num3imp9int_log1030panic_for_nonpositive_argument"

/-- **The 67 pairs**: the function's number, the place of the `leaq`, its `tls_index`. -/
def places : List (Nat × Nat × Label) :=
  [(16, 14, index1), (20, 12, index1), (24, 12, index1), (30, 277, index0), (35, 12, index1), (36, 12, index1), (37, 12, index1),
    (73, 2457, index0), (86, 1279, index0), (86, 5081, index0), (108, 242, index0), (159, 273, index0), (167, 27, index0), (214, 143, index0),
    (217, 202, index0), (252, 2, index3), (279, 12, index1), (280, 12, index1), (281, 121, index0), (282, 12, index1), (283, 12, index1),
    (300, 18, index1), (304, 601, index0), (306, 14, index1), (307, 12, index1), (316, 23, index1), (321, 14, index1), (326, 196, index0),
    (328, 743, index0), (332, 583, index0), (332, 1386, index0), (335, 289, index0), (335, 437, index0), (335, 1020, index0), (335, 1229, index0),
    (340, 14, index4), (342, 54, index0), (344, 13, index4), (345, 13, index4), (351, 18, index4), (352, 26, index4), (357, 50, index0),
    (359, 13, index4), (363, 34, index4), (369, 12, index1), (370, 12, index2), (372, 10, index1), (376, 114, index2), (380, 834, index3),
    (385, 207, index0), (453, 13, index5), (527, 76, index0), (627, 10, index1), (637, 12, index1), (645, 12, index1), (647, 107, index0),
    (647, 2338, index0), (658, 12, index1), (661, 297, index0), (662, 40, index0), (670, 250, index0), (671, 243, index0), (703, 264, index0),
    (704, 370, index0), (705, 354, index0), (706, 103, index0), (707, 373, index0)]

/-- The places in the functions 0 to 72 (27307 directives). -/
def found0 : List Found :=
  [(16, 14, index1, none), (20, 12, index1, none), (24, 12, index1, none), (30, 277, index0, none),
    (30, 9172, ".Lanon.fa7bb112913a791c48da4d7d7df50f96.382", some callee6),
    (30, 9176, ".Lanon.b200fe83cd96b2f76967ecd9681daf6d.12", some callee6),
    (30, 9222, ".Lanon.fa7bb112913a791c48da4d7d7df50f96.382", some callee6), (31, 68, ".Lanon.b200fe83cd96b2f76967ecd9681daf6d.12", some callee6),
    (33, 71, ".Lanon.b200fe83cd96b2f76967ecd9681daf6d.12", some callee6), (35, 12, index1, none), (36, 12, index1, none), (37, 12, index1, none),
    (54, 556, ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.47", some callee4), (54, 560, ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.47", some callee4),
    (69, 217, ".Lanon.fa7bb112913a791c48da4d7d7df50f96.237", some callee6)]

/-- The places in the functions 73 to 115 (26723 directives). -/
def found1 : List Found :=
  [(73, 2457, index0, none), (79, 162, ".Lanon.b200fe83cd96b2f76967ecd9681daf6d.12", some callee6), (86, 1279, index0, none),
    (86, 5081, index0, none), (91, 305, ".Lanon.8452a034753561ef8dfe2924a1481160.298", some callee6),
    (91, 308, ".Lanon.8452a034753561ef8dfe2924a1481160.302", some callee6), (92, 319, ".Lanon.8452a034753561ef8dfe2924a1481160.218", some callee6),
    (93, 182, ".Lanon.8452a034753561ef8dfe2924a1481160.231", some callee7), (93, 189, ".Lanon.8452a034753561ef8dfe2924a1481160.230", some callee6),
    (97, 34, ".Lanon.d74135bdccc798679365a46b1d65ca28.83", some callee4), (99, 34, ".Lanon.d74135bdccc798679365a46b1d65ca28.83", some callee4),
    (108, 242, index0, none), (108, 3565, ".Lanon.607ba1a7bd7acfc380732952602b524f.15", some callee0)]

/-- The places in the functions 116 to 167 (26953 directives). -/
def found2 : List Found :=
  [(128, 304, ".Lanon.fa7bb112913a791c48da4d7d7df50f96.586", some callee4),
    (128, 307, ".Lanon.fa7bb112913a791c48da4d7d7df50f96.597", some callee4),
    (128, 310, ".Lanon.fa7bb112913a791c48da4d7d7df50f96.596", some callee4),
    (128, 313, ".Lanon.b200fe83cd96b2f76967ecd9681daf6d.12", some callee6), (135, 148, ".Lanon.b200fe83cd96b2f76967ecd9681daf6d.12", some callee6),
    (136, 150, ".Lanon.b200fe83cd96b2f76967ecd9681daf6d.12", some callee6), (143, 151, ".Lanon.d74135bdccc798679365a46b1d65ca28.83", some callee4),
    (145, 151, ".Lanon.d74135bdccc798679365a46b1d65ca28.83", some callee4), (159, 273, index0, none), (167, 27, index0, none)]

/-- The places in the functions 168 to 274 (29885 directives). -/
def found3 : List Found :=
  [(214, 143, index0, none), (214, 453, ".Lanon.b200fe83cd96b2f76967ecd9681daf6d.25", some callee6), (217, 202, index0, none),
    (228, 67, ".Lanon.d74135bdccc798679365a46b1d65ca28.83", some callee4), (234, 219, ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.28", some callee4),
    (234, 223, ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.6", some callee4), (250, 2139, ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.28", some callee4),
    (250, 2157, ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.28", some callee4),
    (250, 2173, ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.1", some callee4),
    (250, 2576, ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.28", some callee4),
    (250, 2580, ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.6", some callee4), (252, 2, index3, none)]

/-- The places in the functions 275 to 315 (28575 directives). -/
def found4 : List Found :=
  [(279, 12, index1, none), (280, 12, index1, none), (281, 121, index0, none), (282, 12, index1, none), (283, 12, index1, none),
    (289, 258, ".Lanon.b200fe83cd96b2f76967ecd9681daf6d.12", some callee6), (290, 262, ".Lanon.b200fe83cd96b2f76967ecd9681daf6d.12", some callee6),
    (300, 18, index1, none), (304, 601, index0, none), (304, 10485, ".Lanon.1c3fde9392cb6b7d548c96c127253740.156", some callee6),
    (304, 10510, ".Lanon.1c3fde9392cb6b7d548c96c127253740.189", some callee6),
    (304, 10605, ".Lanon.1c3fde9392cb6b7d548c96c127253740.31", some callee6),
    (304, 10609, ".Lanon.1c3fde9392cb6b7d548c96c127253740.31", some callee6), (306, 14, index1, none),
    (306, 795, ".Lanon.1c3fde9392cb6b7d548c96c127253740.62", some callee6), (307, 12, index1, none),
    (307, 1136, ".Lanon.1c3fde9392cb6b7d548c96c127253740.62", some callee6),
    (307, 1148, ".Lanon.1c3fde9392cb6b7d548c96c127253740.90", some callee6)]

/-- The places in the functions 316 to 379 (28545 directives). -/
def found5 : List Found :=
  [(316, 23, index1, none), (321, 14, index1, none), (324, 676, ".Lanon.1c3fde9392cb6b7d548c96c127253740.231", some callee6),
    (326, 196, index0, none), (328, 743, index0, none), (328, 2558, ".Lanon.1c3fde9392cb6b7d548c96c127253740.156", some callee6),
    (332, 583, index0, none), (332, 1386, index0, none), (335, 289, index0, none), (335, 437, index0, none), (335, 1020, index0, none),
    (335, 1229, index0, none), (335, 1568, ".Lanon.8452a034753561ef8dfe2924a1481160.240", some callee7),
    (335, 1895, ".Lanon.8452a034753561ef8dfe2924a1481160.252", some callee6),
    (335, 1910, ".Lanon.8452a034753561ef8dfe2924a1481160.464", some callee6),
    (335, 1913, ".Lanon.8452a034753561ef8dfe2924a1481160.243", some callee6),
    (335, 1916, ".Lanon.8452a034753561ef8dfe2924a1481160.244", some callee6), (340, 14, index4, none),
    (340, 262, ".Lanon.8452a034753561ef8dfe2924a1481160.98", some callee3), (340, 265, ".Lanon.8452a034753561ef8dfe2924a1481160.61", some callee5),
    (340, 268, ".Lanon.b200fe83cd96b2f76967ecd9681daf6d.12", some callee6), (342, 54, index0, none), (344, 13, index4, none),
    (344, 305, ".Lanon.8452a034753561ef8dfe2924a1481160.98", some callee3), (344, 315, ".Lanon.8452a034753561ef8dfe2924a1481160.61", some callee5),
    (344, 323, ".Lanon.b200fe83cd96b2f76967ecd9681daf6d.12", some callee6), (345, 13, index4, none),
    (345, 287, ".Lanon.8452a034753561ef8dfe2924a1481160.98", some callee3), (345, 303, ".Lanon.8452a034753561ef8dfe2924a1481160.61", some callee5),
    (345, 311, ".Lanon.b200fe83cd96b2f76967ecd9681daf6d.12", some callee6), (349, 80, ".Lanon.8452a034753561ef8dfe2924a1481160.204", some callee6),
    (350, 81, ".Lanon.8452a034753561ef8dfe2924a1481160.204", some callee6), (351, 18, index4, none),
    (351, 1597, ".Lanon.8452a034753561ef8dfe2924a1481160.98", some callee3),
    (351, 1600, ".Lanon.8452a034753561ef8dfe2924a1481160.61", some callee5), (352, 26, index4, none),
    (352, 623, ".Lanon.8452a034753561ef8dfe2924a1481160.98", some callee3), (352, 627, ".Lanon.8452a034753561ef8dfe2924a1481160.61", some callee5),
    (353, 2989, ".Lanon.8452a034753561ef8dfe2924a1481160.101", some callee4),
    (354, 1487, ".Lanon.8452a034753561ef8dfe2924a1481160.101", some callee4), (357, 50, index0, none),
    (357, 381, ".Lanon.8452a034753561ef8dfe2924a1481160.479", some callee6), (359, 13, index4, none),
    (359, 419, ".Lanon.8452a034753561ef8dfe2924a1481160.98", some callee3), (359, 422, ".Lanon.8452a034753561ef8dfe2924a1481160.61", some callee5),
    (359, 425, ".Lanon.b200fe83cd96b2f76967ecd9681daf6d.12", some callee6), (361, 70, ".Lanon.b200fe83cd96b2f76967ecd9681daf6d.12", some callee6),
    (362, 74, ".Lanon.b200fe83cd96b2f76967ecd9681daf6d.12", some callee6), (363, 34, index4, none),
    (363, 359, ".Lanon.8452a034753561ef8dfe2924a1481160.98", some callee3), (363, 362, ".Lanon.8452a034753561ef8dfe2924a1481160.61", some callee5),
    (365, 173, ".Lanon.b200fe83cd96b2f76967ecd9681daf6d.12", some callee6), (367, 173, ".Lanon.b200fe83cd96b2f76967ecd9681daf6d.12", some callee6),
    (369, 12, index1, none), (370, 12, index2, none), (370, 95, ".Lanon.d74135bdccc798679365a46b1d65ca28.19", some callee5),
    (372, 10, index1, none), (374, 114, ".Lanon.607ba1a7bd7acfc380732952602b524f.27", some callee6), (376, 114, index2, none),
    (376, 665, ".Lanon.d74135bdccc798679365a46b1d65ca28.83", some callee4)]

/-- The places in the functions 380 to 532 (29980 directives). -/
def found6 : List Found :=
  [(380, 834, index3, none), (382, 13, ".Lanon.d74135bdccc798679365a46b1d65ca28.83", some callee4),
    (383, 13, ".Lanon.d74135bdccc798679365a46b1d65ca28.83", some callee4), (385, 207, index0, none),
    (385, 7826, ".Lanon.b200fe83cd96b2f76967ecd9681daf6d.25", some callee6), (406, 82, ".Lanon.d74135bdccc798679365a46b1d65ca28.83", some callee4),
    (426, 61, "_RNvNtNtNtCs8ZKwes1zzDd_3std3sys3env4unix8ENV_LOCK", some callee1),
    (426, 90, "_RNvNtNtNtCs8ZKwes1zzDd_3std3sys3env4unix8ENV_LOCK", some callee2), (453, 13, index5, none), (527, 76, index0, none)]

/-- The places in the functions 533 to 633 (26901 directives). -/
def found7 : List Found :=
  [(537, 219, ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.28", some callee4), (537, 223, ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.6", some callee4),
    (538, 258, ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.26", some callee4), (538, 267, ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.1", some callee4),
    (541, 464, ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.28", some callee4), (547, 982, ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.47", some callee4),
    (547, 997, ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.45", some callee4), (547, 1006, ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.1", some callee4),
    (558, 857, ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.28", some callee4), (563, 232, ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.28", some callee4),
    (566, 240, ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.28", some callee4), (571, 53, ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.317", some callee4),
    (575, 249, ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.28", some callee4), (606, 283, ".Lanon.b200fe83cd96b2f76967ecd9681daf6d.12", some callee6),
    (617, 499, ".Lanon.b200fe83cd96b2f76967ecd9681daf6d.12", some callee6), (627, 10, index1, none)]

/-- The places in the functions 634 to 670 (29541 directives). -/
def found8 : List Found :=
  [(634, 4897, ".Lanon.8452a034753561ef8dfe2924a1481160.174", some callee6), (637, 12, index1, none), (645, 12, index1, none),
    (647, 107, index0, none), (647, 2338, index0, none), (658, 12, index1, none), (661, 297, index0, none), (662, 40, index0, none),
    (667, 212, ".Lanon.8452a034753561ef8dfe2924a1481160.357", some callee6), (670, 250, index0, none),
    (670, 8900, ".Lanon.8452a034753561ef8dfe2924a1481160.438", some callee7),
    (670, 9471, ".Lanon.b200fe83cd96b2f76967ecd9681daf6d.25", some callee6)]

/-- The places in the functions 671 to 724 (16824 directives). -/
def found9 : List Found :=
  [(671, 243, index0, none), (672, 150, ".Lanon.8452a034753561ef8dfe2924a1481160.415", some callee6),
    (685, 107, ".Lanon.b200fe83cd96b2f76967ecd9681daf6d.12", some callee6), (686, 111, ".Lanon.b200fe83cd96b2f76967ecd9681daf6d.12", some callee6),
    (688, 1926, ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.1", some callee4), (696, 67, ".Lanon.b200fe83cd96b2f76967ecd9681daf6d.12", some callee6),
    (697, 67, ".Lanon.b200fe83cd96b2f76967ecd9681daf6d.12", some callee6), (703, 264, index0, none), (704, 370, index0, none),
    (705, 354, index0, none), (706, 103, index0, none), (707, 373, index0, none),
    (718, 203, ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.28", some callee4)]

/-- All places of the form. -/
def found : List (List Found) := [found0, found1, found2, found3, found4, found5, found6, found7, found8, found9]

end PairList

end

public section

namespace PairList

private theorem scan0 : scan ((allFns.drop 0).take 73) 0 = found0.map row := by
  kernel_rfl

private theorem scan1 : scan ((allFns.drop 73).take 43) 73 = found1.map row := by
  kernel_rfl

private theorem scan2 : scan ((allFns.drop 116).take 52) 116 = found2.map row := by
  kernel_rfl

private theorem scan3 : scan ((allFns.drop 168).take 107) 168 = found3.map row := by
  kernel_rfl

private theorem scan4 : scan ((allFns.drop 275).take 41) 275 = found4.map row := by
  kernel_rfl

private theorem scan5 : scan ((allFns.drop 316).take 64) 316 = found5.map row := by
  kernel_rfl

private theorem scan6 : scan ((allFns.drop 380).take 153) 380 = found6.map row := by
  kernel_rfl

private theorem scan7 : scan ((allFns.drop 533).take 101) 533 = found7.map row := by
  kernel_rfl

private theorem scan8 : scan ((allFns.drop 634).take 37) 634 = found8.map row := by
  kernel_rfl

private theorem scan9 : scan ((allFns.drop 671).take 54) 671 = found9.map row := by
  kernel_rfl

private theorem place_all : found.flatten.filterMap place = places := by
  kernel_rfl

private theorem other_all : found.flatten.all other = true := by decide +kernel

theorem places_length : places.length = 67 := by decide +kernel

theorem fns_length : allFns.length = 725 := by
  kernel_rfl

/-! ## The scan finds each place of the form -/

private theorem mem_calls {i : Nat} {l c : Label} : ∀ {p : Program} {n j : Nat}, p[j]?.bind leaLab = some l → p[j + 1]?.bind callLab = some c →
    (i, n + j, l, c) ∈ calls i p n
  | [], _, _, h, _ => by simp at h
  | d :: ds, n, 0, h1, h2 => by
    have h1 : leaLab d = some l := by simpa using h1
    have h2 : ds.head?.bind callLab = some c := by simpa [List.head?_eq_getElem?] using h2
    rw [calls, show Nat.ble 0 n = true from Nat.ble_eq.mpr (Nat.zero_le n), Bool.cond_true, h1]
    dsimp only
    rw [h2]
    exact List.mem_cons_self
  | d :: ds, n, j + 1, h1, h2 => by
    have h := mem_calls (i := i) (n := n + 1) (p := ds) (j := j) (by simpa using h1) (by simpa using h2)
    rw [show n + 1 + j = n + (j + 1) by omega] at h
    rw [calls, show Nat.ble 0 n = true from Nat.ble_eq.mpr (Nat.zero_le n), Bool.cond_true]
    split
    · exact h
    · split
      · exact h
      · exact List.mem_cons_of_mem _ h

private theorem mem_scan {x : Row} : ∀ {fs : List (String × Program)} {i k : Nat} {F : String × Program}, fs[k]? = some F → x ∈ calls (i + k) F.2 0 →
    x ∈ scan fs i
  | [], _, _, _, h, _ => by simp at h
  | f :: fs, i, 0, F, h, hx => by
    obtain rfl : f = F := by simpa using h
    exact List.mem_append_left _ hx
  | f :: fs, i, k + 1, F, h, hx => by
    refine List.mem_append_right _ (mem_scan (i := i + 1) (k := k) (by simpa using h) ?_)
    rwa [show i + 1 + k = i + (k + 1) by omega]

private theorem mem_shard {x : Row} {a b i : Nat} {E : List Found} (hE : scan ((allFns.drop a).take b) a = E.map row) (hf : E ∈ found) (h1 : a ≤ i)
    (h2 : i < a + b) {F : String × Program} (hF : allFns[i]? = some F) (hx : x ∈ calls i F.2 0) : ∃ e ∈ found.flatten, row e = x := by
  have h : x ∈ scan ((allFns.drop a).take b) a := by
    refine mem_scan (k := i - a) (F := F) ?_ ?_
    · rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, show a + (i - a) = i by omega, hF]
    · rwa [show a + (i - a) = i by omega]
  rw [hE] at h
  obtain ⟨e, he, h⟩ := List.mem_map.mp h
  exact ⟨e, List.mem_flatten.mpr ⟨E, hf, he⟩, h⟩

private theorem mem_found {x : Row} {i : Nat} {F : String × Program} (hF : allFns[i]? = some F) (hx : x ∈ calls i F.2 0) :
    ∃ e ∈ found.flatten, row e = x := by
  have hi : i < 725 := fns_length ▸ (List.getElem?_eq_some_iff.mp hF).1
  by_cases h0 : i < 73
  · exact mem_shard scan0 (by simp [found]) (by omega) (by omega) hF hx
  by_cases h1 : i < 116
  · exact mem_shard scan1 (by simp [found]) (by omega) (by omega) hF hx
  by_cases h2 : i < 168
  · exact mem_shard scan2 (by simp [found]) (by omega) (by omega) hF hx
  by_cases h3 : i < 275
  · exact mem_shard scan3 (by simp [found]) (by omega) (by omega) hF hx
  by_cases h4 : i < 316
  · exact mem_shard scan4 (by simp [found]) (by omega) (by omega) hF hx
  by_cases h5 : i < 380
  · exact mem_shard scan5 (by simp [found]) (by omega) (by omega) hF hx
  by_cases h6 : i < 533
  · exact mem_shard scan6 (by simp [found]) (by omega) (by omega) hF hx
  by_cases h7 : i < 634
  · exact mem_shard scan7 (by simp [found]) (by omega) (by omega) hF hx
  by_cases h8 : i < 671
  · exact mem_shard scan8 (by simp [found]) (by omega) (by omega) hF hx
  exact mem_shard scan9 (by simp [found]) (by omega) (by omega) hF hx

/-- A `leaq l(%rip), %rdi` with a direct call of `__tls_get_addr` after it is at one of the 67 places. -/
theorem mem_places_of {i j : Nat} {F : String × Program} {l : Label} (hF : allFns[i]? = some F) (h1 : F.2[j]?.bind leaLab = some l)
    (h2 : F.2[j + 1]?.bind callLab = some "__tls_get_addr@PLT") : (i, j, l) ∈ places := by
  obtain ⟨e, he, h⟩ := mem_found hF (mem_calls (i := i) (n := 0) h1 h2)
  rw [Nat.zero_add] at h
  obtain ⟨i', j', l', c⟩ := e
  cases c with
  | none =>
    simp only [row, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, -⟩ := h
    rw [← place_all]
    exact List.mem_filterMap.mpr ⟨_, he, rfl⟩
  | some c =>
    simp only [row, Prod.mk.injEq] at h
    have ho : (c != "__tls_get_addr@PLT") = true := List.all_eq_true.mp other_all _ he
    rw [h.2.2.2] at ho
    exact absurd ho (by simp)

/-- **A pair of the program is at one of the 67 places.** -/
theorem mem_places {i j : Nat} {F : String × Program} {l : Label} (hF : allFns[i]? = some F) (h1 : F.2[j]? = (accessPair l)[0]?)
    (h2 : F.2[j + 1]? = (accessPair l)[1]?) : (i, j, l) ∈ places :=
  mem_places_of hF (by rw [h1]; rfl) (by rw [h2]; rfl)

end PairList

open PairList

variable {f : File} {adr : Label → Option Nat} {s : FlatSec Instr ConstExpr}

/-- **There is no other place**: in the function number `i` of the program, where `SecCode` accepts it, an instruction that names a `tls_index` is the first half of
one of the 67 pairs. -/
theorem SecCode.place (h : SecCode f adr s) {i j : Nat} {F : String × Program} (hF : allFns[i]? = some F) (hs : s.prog = F.2) {e : Instr}
    (hj : F.2[j]? = some (.instr e)) (he : (instrLabels e).any (·.endsWith "@TLSLD") = true) :
    ∃ l, (i, j, l) ∈ places ∧ F.2[j]? = (accessPair l)[0]? ∧ F.2[j + 1]? = (accessPair l)[1]? := by
  obtain ⟨l, -, h1, h2⟩ := h.pair_at (hs ▸ hj) he
  rw [hs] at h1 h2
  exact ⟨l, mem_places hF h1 h2, h1, h2⟩

end

#guard_axioms SecCode.place

end ProverAsm.Runtime.X64
