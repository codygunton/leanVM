module

public import Bridge.ProverAsm.Statement.Runtime.Pool
public import ProverAsm.Runtime.Bytes
public import ProverX64V3Clmul.KeccakGkr.Frame

/-!
# `TOPOLOGY`'s setup writes `KEYS`' first key: a LOCAL changed-byte test (untrusted)

`parallel::topology::perf_cores` (canonical `prover-x86v3clmul.s`, sha256 `643eaaae…`, from line 234810) adds `1`
to the calling thread's `KEYS` first key: `movq (%rbx), %rax` (line 235681), `leaq 1(%rax), %rcx` (235687),
`movq %rcx, (%rbx)` (235688), with RBX the address of `KEYS` (`leaq …KEYS…@DTPOFF(%rax), %rbx`, 235678, after
`__tls_get_addr` on `KEYS`' `tls_index`, 235676–235677).

This is a LOCAL test, not an end-to-end refutation. Its EXPLICIT reachability assumptions:
- (R1) `TOPOLOGY` is not complete at the setup's entry (its `Once` word not `0`), so the setup runs
  `default_topology` and `perf_cores` (`hnc`);
- (R2) `perf_cores` reaches line 235681 with RBX `keysCell tb`: the 18-byte `bcmp` at 235670 matches (235675 falls
  through) and the thread-local access returns the calling thread's block `tb` (`TlsAccesses`);
- (R3) the three instructions store `k + 1` (`k` the first key at the setup's entry), and no later write of the
  setup changes byte `0` of `KEYS` back before the return (`hm'`, the return's byte `0` is the store's). The
  fragment is NOT walked here.
Under them: byte `0` of `KEYS` changes (`bump_byte0`), for every first key `k`, the wrap included: at
`k = 2 ^ 64 - 1` the byte goes from `0xff` to `0x00` (`bump_byte0_wrap`). The byte is one of `KEYS`' 24 bytes
(`byte0_in_keys`) and, under `TopoKeys`, outside EVERY region the old frame lets the setup change (`OldWrites`:
`RtPost`'s runtime-owned memory, scratch stack, `G` = `TOPOLOGY`'s 24 bytes, and unmapped memory;
`byte0_outside_old`). So `TopologyInitSpec`'s old frame cannot hold of the run (`old_frame_forbids`), while the
held draft's path-dependent frame `TopoWrites` contains the byte (`new_frame_allows`).

The walked fragment is `KeysBumpWalk` (from `.LBB584_182`, directive 841, to 847: one write, RAX + 1 at
`KEYS + 0`). Its reachability assumptions, the walked form of (R1)–(R3), stay EXPLICIT and OPEN:
- (W1) the run is at directive 841 of the placed `perf_cores` with RBX the address of `KEYS` and RAX its first
  key, on either path (fast: read back from `KEYS + 0`; slow: drawn by `hashmap_random_keys`);
- (W2) the walk's environment matches that machine state, region 0 `KEYS`' 24 bytes (the `Match` / `WFRo`
  bridge is not built);
- (W3) no later write of the setup changes `KEYS + 0` back before the return.
-/

namespace ProverAsm.Runtime.KeysBump

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

variable [Kraken.Labels]

/-- The store at line 235688: the word `k + 1` written little-endian at `a`. -/
def bump (d : DataMem) (a : BitVec 64) (k : Nat) : DataMem :=
  writeBytes d a (fun i ↦ UInt8.ofNat ((k + 1) / 256 ^ i)) 8

omit [Kraken.Labels] in
/-- **The store changes byte `0`**: it holds `k + 1` there modulo `256`, where `k` was. -/
theorem bump_byte0 {d : DataMem} {a : BitVec 64} {k : Nat} (hw : WordAt d a 8 k) :
    (bump d a k).get? (a + BitVec.ofNat 64 0) ≠ d.get? (a + BitVec.ofNat 64 0) := by
  have h0 := hw.byte (i := 0) (by decide)
  have e : (a + BitVec.ofNat 64 0 - a).toNat = 0 := toNat_add_ofNat_sub a (by decide)
  rw [bump, get?_writeBytes _ _ _ _ 8 (by decide), e, ite_eq_left (by decide), h0]
  intro h
  have := congrArg (fun o ↦ (Option.getD o 0).toNat) h
  simp only [Option.getD_some, UInt8.toNat_ofNat', Nat.pow_zero, Nat.div_one] at this
  omega

omit [Kraken.Labels] in
/-- **At the wrap the byte still changes**: with the first key `2 ^ 64 - 1`, byte `0` is `0xff` before the store
and `0x00` after it (the store writes `k + 1` modulo `2 ^ 64`). -/
theorem bump_byte0_wrap {d : DataMem} {a : BitVec 64} (hw : WordAt d a 8 (2 ^ 64 - 1)) :
    ((d.get? (a + BitVec.ofNat 64 0)).getD 0).toNat = 255 ∧
      (((bump d a (2 ^ 64 - 1)).get? (a + BitVec.ofNat 64 0)).getD 0).toNat = 0 := by
  have h0 := hw.byte (i := 0) (by decide)
  have e : (a + BitVec.ofNat 64 0 - a).toNat = 0 := toNat_add_ofNat_sub a (by decide)
  refine ⟨?_, ?_⟩
  · rw [h0]
    simp only [Option.getD_some, UInt8.toNat_ofNat', Nat.pow_zero, Nat.div_one]
  · rw [bump, get?_writeBytes _ _ _ _ 8 (by decide), e, ite_eq_left (by decide)]
    simp only [Option.getD_some, UInt8.toNat_ofNat', Nat.pow_zero, Nat.div_one]

/-- **What the OLD `TopologyInitSpec` frame lets the setup change**, from its entry `m`: `RtPost`'s
`SameOutside` with `G` `TOPOLOGY`'s 24 bytes keeps every byte but those the runtime owns, those of the scratch
stack, `TOPOLOGY`'s 24 bytes and the unmapped ones (the old spec's `NoGift`, `KeepsLive`, `TopologyAt` and
`HoleKept` permit no further change). -/
def OldWrites (S : Nat) (σ : RtState) (m : MachineData) (p : BitVec 64) : Prop :=
  σ.own p ∨ scratch m S p ∨ InRange (addrOf topologyLabel) 24 p ∨ (m.dmem.get? p).isNone

/-- **The changed byte is in `KEYS`**: byte `0` is one of `KEYS`' 24 bytes. -/
theorem byte0_in_keys (tb : BitVec 64) : InRange (keysCell tb) keysBytes (keysCell tb + BitVec.ofNat 64 0) := by
  unfold InRange
  rw [toNat_add_ofNat_sub _ (by decide)]
  decide

/-- **The changed byte is outside every old permitted region**: under `TopoKeys`, byte `0` of `KEYS` is none of
the runtime's, off the scratch stack (and the return address), apart from `TOPOLOGY` and data memory. -/
theorem byte0_outside_old {S : Nat} {σ : RtState} {tb : BitVec 64} {m : MachineData}
    (hkeys : TopoKeys S σ tb m) : ¬ OldWrites S σ m (keysCell tb + BitVec.ofNat 64 0) := by
  obtain ⟨hsr, hown, htopo, -⟩ := hkeys.2.2.1 _ (byte0_in_keys tb)
  have hmap : (m.dmem.get? (keysCell tb + BitVec.ofNat 64 0)).isSome := hkeys.1 0 (by decide)
  rintro (h | h | h | h)
  · exact hown h
  · exact hsr (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
  · exact htopo h
  · rw [Option.isNone_iff_eq_none.mp h] at hmap
    cases hmap

/-- **The old frame forbids the change**: byte `0` of `KEYS` is outside every region the old frame permits
(`byte0_outside_old`), so a return meeting `RtPost` with the old frame (`TOPOLOGY`'s 24 bytes) keeps it,
against (R3). -/
theorem old_frame_forbids {rt : Runtime} {S : Nat} {σ σ' : RtState} {tb : BitVec 64} {m m' : MachineData}
    {k : Nat} (hkeys : TopoKeys S σ tb m) (hw : WordAt m.dmem (keysCell tb) 8 k)
    (hm' : m'.dmem.get? (keysCell tb + BitVec.ofNat 64 0) =
      (bump m.dmem (keysCell tb) k).get? (keysCell tb + BitVec.ofNat 64 0)) :
    ¬ RtPost rt S σ σ' (InRange (addrOf topologyLabel) 24) m m' := by
  intro hp
  have hs := hp.2.2.2.1 (keysCell tb + BitVec.ofNat 64 0) (byte0_outside_old hkeys)
  exact bump_byte0 hw (hm'.symm.trans hs)

/-- **The held draft's frame contains the change**: when `TOPOLOGY` is not complete at the entry (R1), byte `0`
of `KEYS` is in `TopoWrites`. -/
theorem new_frame_allows {tb : BitVec 64} {m : MachineData}
    (hnc : ¬ WordAt m.dmem (addrOf topologyLabel + 16#64) 4 0) :
    TopoWrites tb m (keysCell tb + BitVec.ofNat 64 0) := by
  refine .inr ⟨hnc, .inl ?_⟩
  unfold InRange
  rw [toNat_add_ofNat_sub _ (by decide)]
  decide

end

end ProverAsm.Runtime.KeysBump
