import ProverX64V3Clmul.Runtime.Witness.Joint.Host
import ProverAsm.Witness.WarmPool
import ProverAsm.Witness.TwoState
import ProverAsm.Witness.EntryProve
import ProverAsm.Heavy

/-!
# The base state of the C12 examples: two threads, a live block and bytes that the library owns

`LibBase m` is the library's side of each state that the C12 examples build on `hostS`. The runtime's state is `TwoState.sT` and the memory is `TwoState.dT`
(`m.dmem = dT slotOf (startOf cellsAt) es` for the call's data `es`). It has:

- two threads: the dispatcher's block (`sT.tls 0`) and the pool's late worker's (`sT.tls 1`), two different blocks, both numbered;
- a live block of 64 bytes at `0x100004D0`, the one that a `free` or a `realloc` may take;
- bytes that the library owns: the eight bytes of the allocator's bump word at `bumpW`;
- the runtime's invariant in the memory (`RtAt`), for the runtime `wrt 64`.

`libBase_of` gives it for any memory `dT slotOf (startOf cellsAt) es` of a call's data `es` (`Data es`).
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Runtime.LibcWitness.Two (End)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.PlaceCells ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand ProverAsm.Witness.TwoState

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- **The library's side of the base state**: two threads, a live block and owned bytes, at the memory of `m`. -/
structure LibBase (m : MachineData) : Prop where
  two : sT.tls 0 ≠ 0 ∧ sT.tls 1 ≠ 0 ∧ sT.tls 0 ≠ sT.tls 1
  live : (qT, 64) ∈ sT.live
  owns : ∀ i < 8, sT.own (bumpW + BitVec.ofNat 64 i)
  rt : RtAt (wrt 64) sT m.dmem

/-- **The end of the pool's setup that the base state needs exists** (`WarmProve.end_exists`): each theorem on the base state takes it as an instance. -/
theorem base_exists : Nonempty End := WarmProve.end_exists

theorem libBase_of [End] {es : List ProverAsm.Witness.Commit.Ent} (hD : Data es) {m : MachineData} (hm : m.dmem = dT slotOf (startOf cellsAt) es) :
    LibBase m where
  two := ⟨by decide, by decide, by decide⟩
  live := block_live
  owns := fun i hi ↦ (alloc_ok (G := slotOf) (C := startOf cellsAt) factsS).2.ownBump i (by omega)
  rt := hm ▸ rtAt factsS hD

/-- **A static of the image has its word of Prove's first entry on the base memory**: a listed static, off `TOPOLOGY` and `POOL`. -/
theorem dT_static_word [End] {es : List ProverAsm.Witness.Commit.Ent} (hD : Data es) {l : Label} {k o n v : Nat}
    (hs : (l, k) ∈ proveImageAll.statics) (h1 : (l, k) ≠ (topologyLabel, 24)) (h2 : (l, k) ≠ (poolLabel, 16)) (hn : o + n ≤ k)
    (h : ProverAsm.Runtime.WordAt (EntryProve.dP slotOf (startOf cellsAt)) (addrOf l + BitVec.ofNat 64 o) n v) :
    ProverAsm.Runtime.WordAt (dT slotOf (startOf cellsAt) es) (addrOf l + BitVec.ofNat 64 o) n v := by
  refine (WarmProve.low_word factsS hs h1 h2 hn h).of_agree fun i hi => ?_
  have hk := (WarmProve.static_at factsS hs).2.2.2
  have hq : InRange (addrOf l) k (addrOf l + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact ProverAsm.Runtime.inRange_add (by omega)
  have hw := win_low factsS (win_of0 factsS (ProverAsm.Witness.ImageWindows.static_labels hs) hk hq)
  exact dT_off hD (by unfold Area; omega) (by omega) (by omega)

/-- The bytes of a static of the image are data memory on the base memory. -/
theorem dT_static_mapped [End] {es : List ProverAsm.Witness.Commit.Ent} (hD : Data es) {l : Label} {k : Nat}
    (hs : (l, k) ∈ proveImageAll.statics) : Mapped (dT slotOf (startOf cellsAt) es) (addrOf l) k := fun i hi => by
  have hk := (WarmProve.static_at factsS hs).2.2.2
  have hq : InRange (addrOf l) k (addrOf l + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add hi
  have hw := win_low factsS (win_of0 factsS (ProverAsm.Witness.ImageWindows.static_labels hs) hk hq)
  exact dT_some hD (by omega)

/-- A static of the image is in the windows, from `0x1000000` to `0x5000000`. -/
theorem static_addr {l : Label} {k : Nat} (hs : (l, k) ∈ proveImageAll.statics) :
    0x1000000 ≤ (addrOf l).toNat ∧ (addrOf l).toNat + k ≤ 0x5000000 := by
  obtain ⟨e, h1, h2, h3⟩ := WarmProve.static_at factsS hs
  dsimp only at e h1 h2 h3
  rw [e, ProverAsm.Witness.EntryLoaded.nat_ofNat (by omega)]
  omega

/-- The bytes of a static of the image are not the runtime's: it owns bytes of the heap only. -/
theorem dT_static_own {l : Label} {k : Nat} (hs : (l, k) ∈ proveImageAll.statics) {q : BitVec 64} (hq : InRange (addrOf l) k q) :
    ¬ sT.own q := fun ho => by
  have hk := (WarmProve.static_at factsS hs).2.2.2
  have hw := win_low factsS (win_of0 factsS (ProverAsm.Witness.ImageWindows.static_labels hs) hk hq)
  have := (own_at ho).1
  omega

end ProverX64V3Clmul.Runtime.Witness.Joint
