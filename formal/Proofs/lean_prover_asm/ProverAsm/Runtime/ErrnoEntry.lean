module

public import Bridge.ProverAsm.Statement.Runtime.Once
public import ProverX64V3Clmul.KeccakGkr.Frame

/-!
# `Once::call`'s `__errno_location` slot at the entry: the host / entry separation, explicit (untrusted)

`OnceErrnoSlot` asks of `__errno_location`'s GOT slot: data memory, not wrapping, none of the runtime's memory and
off the stack and the return address. `OnceErrno.onceErrnoSlot_of_loader` gives the first two from the loader (F2's
`LoaderImage` row) and takes the rest as a hypothesis. The loader's section offsets do not give it: the slot's
non-ownership and its place off the stack are facts about the HOST, the runtime and the entry's stack, apart from
the image.

`onceErrnoSlot_at_entry` states them as two EXPLICIT named hypotheses at the entry `m` (whose stack is `N` bytes
below RSP, the end statement's `stackSize`), and gives `OnceErrnoSlot` for every call whose stack lies inside it:
- `INIT-OWN-EXCLUDES-ERRNO-GOT` (`hown`): the runtime at the entry (`σ`) owns no byte of the slot;
- `ENTRY-STACK-APART-ERRNO-GOT` (`hstk`): no byte of the slot is in the entry's stack or its return address.
Neither is in the end statement today: `ImageApart` (`imageRegions`) covers the image's `tls_index` words, tables
and statics, not the prover's GOT slots. Keeping the slot so from the entry to `Once::call`'s callers
(`AbsorbPre`'s producers) is separate (`Merkle.onceErrnoSlot_frame`).
-/

namespace ProverAsm.Runtime.ErrnoEntry

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr (scratchRet_iff)

@[expose] public section

/-- A call's stack inside the entry's: `S ≤ N` bytes below the same RSP. -/
theorem scratchRet_mono {m : MachineData} {S N : Nat} (hSN : S ≤ N) (hN : N ≤ (rspOf m).toNat)
    (htop : (rspOf m).toNat + 8 ≤ 2 ^ 64) {p : BitVec 64} (h : scratchRet m S p) : scratchRet m N p := by
  rw [scratchRet_iff (Nat.le_trans hSN hN) htop] at h
  rw [scratchRet_iff hN htop]
  omega

/-- **`OnceErrnoSlot` at the entry**, from the loader's facts (`hmap`, `hnw`) and the two host / entry facts
(`hown`: INIT-OWN-EXCLUDES-ERRNO-GOT; `hstk`: ENTRY-STACK-APART-ERRNO-GOT), for any stack of `S ≤ N` bytes. -/
theorem onceErrnoSlot_at_entry [Kraken.Labels] {S N : Nat} {σ : RtState} {m : MachineData}
    (hmap : Mapped m.dmem (gotAddr "__errno_location") 8) (hnw : NoWrap (gotAddr "__errno_location") 8)
    (hown : ∀ i < 8, ¬ σ.own (gotAddr "__errno_location" + BitVec.ofNat 64 i))
    (hstk : ∀ i < 8, ¬ scratchRet m N (gotAddr "__errno_location" + BitVec.ofNat 64 i))
    (hSN : S ≤ N) (hN : N ≤ (rspOf m).toNat) (htop : (rspOf m).toNat + 8 ≤ 2 ^ 64) :
    OnceErrnoSlot S σ m :=
  ⟨hmap, hnw, fun i hi ↦ ⟨hown i hi, fun h ↦ hstk i hi (scratchRet_mono hSN hN htop h)⟩⟩

end

end ProverAsm.Runtime.ErrnoEntry
