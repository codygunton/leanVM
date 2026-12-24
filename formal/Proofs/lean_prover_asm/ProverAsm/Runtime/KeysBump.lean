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
Under them: byte `0` of `KEYS` changes (`bump_byte0`), so `TopologyInitSpec`'s old frame (`TOPOLOGY`'s 24 bytes)
cannot hold of the run (`old_frame_forbids`: under `TopoKeys`, the byte is none of the runtime's, off the stack,
mapped and apart from `TOPOLOGY`), while the held draft's path-dependent frame `TopoWrites` contains it
(`new_frame_allows`).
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

/-- **The old frame forbids the change**: under `TopoKeys`, byte `0` of `KEYS` is none of the runtime's, off the
stack and the return address, data memory and apart from `TOPOLOGY`, so a return meeting `RtPost` with the old
frame (`TOPOLOGY`'s 24 bytes) keeps it, against (R3). -/
theorem old_frame_forbids {rt : Runtime} {S : Nat} {σ σ' : RtState} {tb : BitVec 64} {m m' : MachineData}
    {k : Nat} (hkeys : TopoKeys S σ tb m) (hw : WordAt m.dmem (keysCell tb) 8 k)
    (hm' : m'.dmem.get? (keysCell tb + BitVec.ofNat 64 0) =
      (bump m.dmem (keysCell tb) k).get? (keysCell tb + BitVec.ofNat 64 0)) :
    ¬ RtPost rt S σ σ' (InRange (addrOf topologyLabel) 24) m m' := by
  intro hp
  have hin : InRange (keysCell tb) keysBytes (keysCell tb + BitVec.ofNat 64 0) := by
    unfold InRange
    rw [toNat_add_ofNat_sub _ (by decide)]
    decide
  obtain ⟨hsr, hown, htopo, -⟩ := hkeys.2.2.1 _ hin
  have hmap : (m.dmem.get? (keysCell tb + BitVec.ofNat 64 0)).isSome := hkeys.1 0 (by decide)
  have hs := hp.2.2.2.1 (keysCell tb + BitVec.ofNat 64 0) fun h ↦ by
    rcases h with h | h | h | h
    · exact hown h
    · exact hsr (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
    · exact htopo h
    · rw [Option.isNone_iff_eq_none.mp h] at hmap
      cases hmap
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
