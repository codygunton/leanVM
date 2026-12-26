module

public import Bridge.ProverAsm.Statement.Runtime.Setup
public import Bridge.ProverX64V3Clmul.Code.Isa.LinuxHashmapRandomKeys
public meta import Bridge.ProverX64V3Clmul.Code.Isa.LinuxHashmapRandomKeys
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverAsm.Statement.Runtime.Setup

/-!
# `hashmap_random_keys`: the walks

The function runs from cut to cut, each walk from a state whose registers are the machine's own (`Sym.reg`) but RSP,
RBP and what the cut says. Regions: `0` the frame, 112 bytes below the entry's RSP and the return address; `1` to `4`
the statics it writes (`GETRANDOM_AVAILABLE`, `GRND_INSECURE_AVAILABLE`, `DEVICE`, `OS_FUNCTIONS`); read only, `5` to
`8` the GOT slots of `getrandom`, `__errno_location`, `read` and `syscall`, `9` the OS-error table, `10` and `11` the
two jump tables, and after `__errno_location` returned, `12` the thread's `errno`.

The cuts, by directive: `17` and `20` the head of the `getrandom` loop before and after the test of its address, `54`
the head of the system call's loop, `40` and `75` the jumps on `errno`, `112` the way to `/dev/urandom`, `137` the head
of the read loop, `122` a failed read, `129` the test of its `errno` for `EINTR`, `168` the panic, `194` the failure
of the way to `/dev/urandom`; `157` and `182` the calls of `slice_index_fail`, which no run reaches.
-/

namespace ProverAsm.Runtime.Hrk.Main

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys

@[expose] public section

/-- The regions' sizes, `n` of them for `errno`. -/
def sizes (n : Nat) : List Nat := [120, 1, 1, 8, 8, 8, 8, 8, 8, 24, 152, 152] ++ List.replicate n 4

/-- The regions' labels. -/
def labs : List (Label × Nat) :=
  [(hrkAvail, 1), (hrkInsecure, 2), (hrkDevice, 3), (hrkOsFunctions, 4), (gotLabel "getrandom", 5),
    (gotLabel "__errno_location", 6), (gotLabel "read", 7), (gotLabel "syscall", 8), (hrkOsTable, 9),
    (".LJTI1119_0", 10), (".LJTI1119_1", 11)]

/-- The read-only words the code calls through, but `getrandom`'s, which may be `0`. -/
def slots : List Write :=
  [⟨6, 0, 8, .label "__errno_location"⟩, ⟨7, 0, 8, .label "read"⟩, ⟨8, 0, 8, .label "syscall"⟩,
    ⟨9, 16, 8, .label hrkIsInterrupted⟩]

/-- A cut's state: `n` regions for `errno`, the known registers `regs`, the facts `bd` and the known words `kn`. -/
def cut (n : Nat) (regs : List (Reg64 × Sym)) (bd : List (Sym × Nat)) (kn : List Write) : SState :=
  { init (sizes n) regs labs bd with known := kn ++ slots, roRegions := List.range' 5 (7 + n) }

/-- RSP and RBP in the function's body. -/
def body : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 104)]

/-- The entry: the buffer's address (`40` in the frame) is a multiple of `16`. -/
def entryS : SState := cut 0 [(.rsp, .ptr 0 112)] [(.bin .and .W64 (.ptr 0 40) (.lit 15), 1)] []

/-- `errno`'s address in RAX. -/
def errS : SState := cut 1 (body ++ [(.rax, .ptr 12 0)]) [] []

/-- The jump on `errno - 1`, in RCX. -/
def jumpS : SState := cut 0 body [(.reg .rcx, 38)] []

set_option Elab.async false

sym_walk wEntry := run code jumpTargets [17, 112] 0 entryS
sym_walk w17 := run code jumpTargets [20, 54] 17 (cut 0 body [] [])
sym_walk w20a := run code jumpTargets [] 20 (cut 0 body [] [⟨2, 0, 1, .lit 0⟩])
sym_walk w20b := run code jumpTargets [] 20 (cut 0 body [] [⟨2, 0, 1, .lit 1⟩])
sym_walk w33 := run code jumpTargets [17, 182] 33 (cut 0 body [] [])
sym_walk w36 := run code jumpTargets [40, 168] 36 errS
sym_walk w40 := run code jumpTargets [] 40 jumpS
sym_walk w44a := run code jumpTargets [20, 168] 44 (cut 0 (body ++ [(.r15, .lit 0)]) [] [])
sym_walk w44b := run code jumpTargets [20, 168] 44 (cut 0 (body ++ [(.r15, .lit 1)]) [] [])
sym_walk w48 := run code jumpTargets [20] 48 (cut 0 body [] [])
sym_walk w54a := run code jumpTargets [] 54 (cut 0 body [] [⟨2, 0, 1, .lit 0⟩])
sym_walk w54b := run code jumpTargets [] 54 (cut 0 body [] [⟨2, 0, 1, .lit 1⟩])
sym_walk w68 := run code jumpTargets [17, 182] 68 (cut 0 body [] [])
sym_walk w71 := run code jumpTargets [75, 168] 71 errS
sym_walk w75 := run code jumpTargets [] 75 jumpS
sym_walk w79a := run code jumpTargets [54, 168] 79 (cut 0 (body ++ [(.r15, .lit 0)]) [] [])
sym_walk w79b := run code jumpTargets [54, 168] 79 (cut 0 (body ++ [(.r15, .lit 1)]) [] [])
sym_walk w102 := run code jumpTargets [112] 102 (cut 0 body [] [])
sym_walk w109 := run code jumpTargets [112, 168] 109 (cut 0 body [] [])
sym_walk w112a := run code jumpTargets [137] 112 (cut 0 body [] [⟨3, 0, 4, .lit 0⟩])
sym_walk w112b := run code jumpTargets [137] 112 (cut 0 body [] [⟨3, 0, 4, .lit 3⟩])
sym_walk w117 := run code jumpTargets [137, 194] 117 (cut 0 body [] [])
sym_walk w122 := run code jumpTargets [] 122 (cut 0 body [] [])
sym_walk w124 := run code jumpTargets [129] 124 errS
sym_walk w129 := run code jumpTargets [] 129 (cut 0 body [] [⟨4, 0, 8, .ptr 9 0⟩])
sym_walk w133 := run code jumpTargets [137, 194] 133 (cut 0 body [] [])
sym_walk w137 := run code jumpTargets [] 137 (cut 0 body [] [])
sym_walk w142 := run code jumpTargets [122, 137, 157, 194] 142 (cut 0 body [] [])
sym_walk w168 := run code jumpTargets [] 168 (cut 0 body [] [])
sym_walk w194 := run code jumpTargets [] 194 (cut 0 body [] [])

end

end ProverAsm.Runtime.Hrk.Main
