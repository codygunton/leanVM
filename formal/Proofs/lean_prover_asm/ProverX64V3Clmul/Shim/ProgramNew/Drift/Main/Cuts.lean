module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Isa.FieldKVec2

/-!
# `driftsort_main<(K, Vec<u16>)>`'s cuts

`core::slice::sort::stable::driftsort_main` for `Bytecode::new`'s `members.sort_by_key(|(_, at)|
at.len())`, as the ingested code `ProverX64V3Clmul.Isa.FieldKVec2.code`. Directive numbers are the
code's (labels and alignments counted, the exception-table labels not).

The frame (region 0) is the six pushes, 4096 bytes of scratch, three more words and a callee's
return slot below the return address: 4176 bytes, 4184 with it. The scratch, 128 entries, is at the
frame's offset 32. Regions 1 and 2 are the GOT slots of `malloc` and `free`.

`driftsort_main` sizes the scratch `drift::sort` needs, `r = max(min(len, 250000), len - len / 2)`
(ghost 20): up to 128 entries the frame's, above it a block of `max(r, 48)` entries (ghost 21) from
`malloc`, `free`d after the sort. It sorts by `drift::sort` with the eager flag `len ≤ 64`.

The cuts, with their directives:
- `entry` (0): `capacity_overflow` (refuted) returns to 34;
- `ma` (38): the call of `malloc` of `32 max(r, 48)` bytes (ghost 22), which returns to 44;
- `pm` (44): after it, RAX its result (ghost 23); `handle_error`, an allocation failure, returns to 76;
- `ds` (53): the call of `drift::sort` on the scratch (ghost 23) of `k` entries (ghost 21), which
  returns to 59;
- `rd` (59): after it; `free` returns to 63;
- `x` (63): the return.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Main

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The GOT slots `driftsort_main` calls through. -/
def syms : List Label := ["malloc", "free"]

/-- The GOT slots' words. -/
def gotW : List Write := gotWords 0 syms

/-- The frame's size below the return address. -/
abbrev fsz : Nat := 4176

/-- The entry: the frame, the GOT slots; `capacity_overflow` returns to 34. -/
def entry : Cut2 := Cut2.entryGot fsz [] syms 34

/-- The regions every cut has. -/
def rs0 : List (Nat × Nat) := [(17, 4184), (18, 8), (19, 8)]

/-- The GOT slots' label regions. -/
def labels0 : List (Label × Nat) := [(gotLabel "malloc", 1), (gotLabel "free", 2)]

/-- The read-only regions: the GOT slots. -/
def ro0 : List Nat := [1, 2]

/-- The pushed callee-saved registers and the return address. -/
def pushW : List Write :=
  [⟨0, 4176, 8, .var 16⟩, ⟨0, 4168, 8, .var 7⟩, ⟨0, 4160, 8, .var 15⟩, ⟨0, 4152, 8, .var 14⟩,
    ⟨0, 4144, 8, .var 13⟩, ⟨0, 4136, 8, .var 12⟩, ⟨0, 4128, 8, .var 1⟩]

/-- The words every cut knows. -/
def words0 : List Write := pushW ++ gotW

/-- A cut after the entry: the regions `rs0`, the words `words0`, the frame dirty. -/
def dcut (i : Nat) (regs : List (Reg64 × Sym)) (ret : Nat := 0) : Cut2 where
  i := i
  rs := rs0
  regs := (.rsp, .ptr 0 8) :: regs
  words := words0
  dirty := [(0, 0, fsz)]
  labels := labels0
  ro := ro0
  ret := ret

/-- The call of `malloc`: `v` (RDI) and `len` (RSI), `r` (R15), `max(r, 48)` (RCX) and its bytes
(R14). -/
def ma : Cut2 :=
  dcut 38 [(.rdi, .var 5), (.rsi, .var 4), (.r15, .var 20), (.rcx, .var 21), (.r14, .var 22)] 44

/-- After `malloc`: RAX its result (ghost 23), `v` in R12, `len` in R13, `max(r, 48)` in RBP. -/
def pm : Cut2 :=
  dcut 44 [(.r12, .var 5), (.r13, .var 4), (.r15, .var 20), (.rbp, .var 21), (.r14, .var 22),
    (.rax, .var 23)] 76

/-- The call of `drift::sort`: the scratch in RBX (ghost 23), its `k` entries in RCX (ghost 21). -/
def ds : Cut2 :=
  dcut 53 [(.rdi, .var 5), (.rsi, .var 4), (.r15, .var 20), (.rbx, .var 23), (.rcx, .var 21)] 59

/-- After `drift::sort`; `free` returns to 63. -/
def rd : Cut2 := dcut 59 [(.r15, .var 20), (.rbx, .var 23)] 63

/-- The return. -/
def x : Cut2 := dcut 63 []

/-- The cuts' directives. -/
def cuts : List Nat := [38, 44, 53, 59, 63]

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Main
