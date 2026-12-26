module

public import ProverAsm.Runtime.X64.Topology.Effect

/-!
# The contracts of `std`'s `Vec` growth, for `Vec<u8>`

In the form of `Topology/Effect.lean`. Every caller in `TOPOLOGY`'s setup passes the alignment `1` and the element size
`1`. The block's first bytes are kept: `PathBuf::push` and the line buffers read them after a growth. None is an
assumption: each names pinned code, and is a hypothesis of its callers' proofs until its own proof lands. Producers:
`finishGrow_spec` (`Read/FinishGrow.lean`), `reserve_spec` (`Read/Reserve.lean`).
-/

namespace ProverAsm.Runtime.Topo

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk

@[expose] public section

/-- `RawVecInner::finish_grow`, the copy in `std`. -/
def finishGrowStdLabel : Label :=
  "_RNvMs5_NtCsgFX3jaOk65H_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs8ZKwes1zzDd_3std"

/-- **`finish_grow(out, cap, p, n, 1, 1)`** (RDI, RSI, RDX, RCX, R8, R9): it grows the buffer of `cap` bytes at `p` to
`n` bytes, `n` positive and at least `cap`. The word at `out` is `0`, then the new block's address and `n` follow and
the block holds the old one's bytes; or it is `1` and the buffer's block is still live. -/
def FinishGrowStdSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecOrStop (Kraken.label! finishGrowStdLabel)
    (fun m ↦ CallOk rt S σ (bufBlk (reg m .rdx) (reg m .rsi).toNat) m ∧ OutOk σ S m (reg m .rdi) 24 ∧
      (∀ i < 24, ¬ InBlks (bufBlk (reg m .rdx) (reg m .rsi).toNat) (reg m .rdi + BitVec.ofNat 64 i)) ∧
      0 < (reg m .rcx).toNat ∧ (reg m .rsi).toNat ≤ (reg m .rcx).toNat ∧ reg m .r8 = 1#64 ∧ reg m .r9 = 1#64)
    (fun m m' ↦ ∃ σ',
      (WordAt m'.dmem (reg m .rdi) 8 1 ∧ Eff rt S σ σ' (InRange (reg m .rdi) 24)
        (bufBlk (reg m .rdx) (reg m .rsi).toNat) (bufBlk (reg m .rdx) (reg m .rsi).toNat) m m') ∨
      ∃ q, WordAt m'.dmem (reg m .rdi) 8 0 ∧ WordAt m'.dmem (reg m .rdi + 8#64) 8 q.toNat ∧
        WordAt m'.dmem (reg m .rdi + 16#64) 8 (reg m .rcx).toNat ∧
        Eff rt S σ σ' (InRange (reg m .rdi) 24) (bufBlk (reg m .rdx) (reg m .rsi).toNat)
          [(q, (reg m .rcx).toNat)] m m' ∧
        BytesAt m'.dmem q (bytesOf m.dmem (reg m .rdx) (reg m .rsi).toNat))

/-- `RawVecInner::reserve::do_reserve_and_handle::<Global>`, the copy in `std`. -/
def reserveStdLabel : Label :=
  "_RINvNvMs2_NtCsgFX3jaOk65H_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs8ZKwes1zzDd_3std"

/-- **`do_reserve_and_handle(v, len, add, 1, 1)`** (RDI, RSI, RDX, RCX, R8): `v` is a `Vec`'s capacity `cap` and address
`p`, 16 bytes, too small: `cap < len + add`, as its callers check. It grows the buffer to
`cap' ≥ len + add` bytes at `p'`, the first `cap` bytes kept, and writes them to `v`. A sum that overflows and a failed
allocation stop at `handle_error`. -/
def ReserveStdSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ cap p, SpecOrStop (Kraken.label! reserveStdLabel)
    (fun m ↦ CallOk rt S σ (bufBlk p cap) m ∧ OutOk σ S m (reg m .rdi) 16 ∧
      (∀ i < 16, ¬ InBlks (bufBlk p cap) (reg m .rdi + BitVec.ofNat 64 i)) ∧
      WordAt m.dmem (reg m .rdi) 8 cap ∧ WordAt m.dmem (reg m .rdi + 8#64) 8 p.toNat ∧
      cap < (reg m .rsi).toNat + (reg m .rdx).toNat ∧
      reg m .rcx = 1#64 ∧ reg m .r8 = 1#64)
    (fun m m' ↦ ∃ σ' cap' p', Eff rt S σ σ' (InRange (reg m .rdi) 16) (bufBlk p cap) (bufBlk p' cap') m m' ∧
      WordAt m'.dmem (reg m .rdi) 8 cap' ∧ WordAt m'.dmem (reg m .rdi + 8#64) 8 p'.toNat ∧
      (reg m .rsi).toNat + (reg m .rdx).toNat ≤ cap' ∧ BytesAt m'.dmem p' (bytesOf m.dmem p cap))

end

end ProverAsm.Runtime.Topo
