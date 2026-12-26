module

public import Bridge.ProverX64V3Clmul.Code.Runtime.LazyKeyInit
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.LazyKeyInit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `LazyKey::lazy_init`: the walks' states

Regions: `0` the frame, 48 bytes below the entry's RSP and the return address; `1` the destructor's address, the word
at `DTORS + 8`; `2`, `3` the GOT slots of `pthread_key_create` and `pthread_key_delete`; only the frame is written,
its lowest word by the calls' return addresses. The key itself, the word at `DTORS`, is in no region: other threads
set it, so only the `lock cmpxchg` (directive 30), the end of a segment, touches it. `DTORS` is therefore known by an
alias, 8 bytes below region `1`.
-/

namespace ProverAsm.Runtime.Worker.LazyKey

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- std's `DTORS`. -/
def dtors : Label := "_RNvNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local5guard3key6enable5DTORS"

/-- A state of the walks: `known` the registers; the slots' words. -/
def st (known : List (Reg64 × Sym)) : SState :=
  { init [56, 8, 8, 8] known [(gotLabel "pthread_key_create", 2), (gotLabel "pthread_key_delete", 3)] []
      [(.label dtors, 1, -8)] with
    known := [⟨2, 0, 8, .label "pthread_key_create"⟩, ⟨3, 0, 8, .label "pthread_key_delete"⟩]
    roRegions := [1, 2, 3] }

/-- The entry. -/
def entryS : SState := st [(.rsp, .ptr 0 48)]

/-- After a call, in the body: RBP the frame's. -/
def bodyS : SState := st [(.rsp, .ptr 0 8), (.rbp, .ptr 0 40)]

/-- The cuts: the `lock cmpxchg`, and the three blocks that print a message and abort: a failed `pthread_key_create`
(`43`), a second key that is `0` (`51`), a failed `pthread_key_delete` (`59`). -/
def cuts : List Nat := [30, 43, 51, 59]

/-- At the `lock cmpxchg`: region `0` the key's word. -/
def keyS : SState := init [8] [] [(dtors, 0)]

end

end ProverAsm.Runtime.Worker.LazyKey
