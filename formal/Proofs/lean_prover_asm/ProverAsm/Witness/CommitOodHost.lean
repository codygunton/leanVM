module

public import ProverAsm.Witness.OodTwo
public import ProverAsm.Commit.X64.Ood.Entry.CommitRoom
public import ProverAsm.Runtime.LibcWitness.RoomRealloc
public import ProverX64V3Clmul.Mle.EvalPar.DrainRoom
import ProverAsm.Heavy

/-!
# The commitment and `ood_sample` in one run that does not stop

`commit_ood_two` is the run of `prove_execution` from 3267 to 3748 on one state, with two threads, a real stack and the
real Merkle sink, on a host that places the code and the witness's library. The run reaches 3748: no size check fails in
that state, and the heap has room for each allocation. Its one premise on the code beside the placement is the run of
`transform` with its room (`TransformTo`).

`drain` is the library's stand-in there: it runs all tasks in one claim on the caller's thread.
-/

namespace ProverAsm.Witness.TwoState

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness (wrt wrtR CContracts bumpW libcOf cContracts roomsM_host)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve
open ProverAsm.Witness.Commit (zs)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Keep ProverAsm.Commit.X64.Ood.Entry
open ProverAsm.Commit.X64.Absorb (CodePlaced)

public section

-- The labels are the host's, not those of the model states that this file imports.
attribute [local instance high] instLabelsOfHost

/-- `__tls_get_addr` on a host of the library keeps the room. -/
theorem tls_room [h : Host] {N : LibcWitness.Names} {k : Nat} (B S r : Nat)
    (hp : NativeRustcX64.Placed (libcOf N) k) (hno : (libcOf N).all noZmmsDf = true) :
    TlsGetAddrSpec (wrtR B r) S tbP := by
  have hL : @instLabelsOfHost (stripZmmsDfHost h) = @instLabelsOfHost h := stripZmmsDfHost_labels h
  intro σ
  have e := @LibcWitness.tlsGetAddr_spec (stripZmmsDfHost h) k S N (hp.toStripZmmsDf hno) (dfKept_stripZmmsDf h)
    (wrtR B r)
  unfold TlsGetAddrSpec at e
  rw [hL] at e
  exact LibcWitness.spec_of_strip (e σ)

section
variable [Host] [End] {G C : Label → Nat}

/-- What the run takes of the heap beside `transform`: at most 2 MB. -/
theorem ood_room_two (t : Nat) : commitOodRoom (mC G C) t 0 0 2 ≤ 0x200000 + 2 * t := by
  have h1 := room_two (G := G) (C := C)
  have h2 : Contract.Commit.Room.blockRoom (finBytes (mC G C)) + oodRoom 0 0 (proveCommitLoc.logN (mC G C)) 2 ≤
      0x100000 := by
    unfold finBytes
    rw [shape_two.1, commit_sizes.1]
    decide +kernel
  unfold commitOodRoom
  omega

/-- **The run from 3267 to 3748 in one state, and it does not stop.** `prove_execution` runs `commit_keeping`, with the
real Merkle sink, then `finish`, `add_root` and `ood_sample`, with `log_n = 16` and two threads. At 3748 `OodStop` holds
and the heap has room for `a` more bytes.

- `hF`, `hT`: the host's addresses. `hP`: the commitment's code. `hp`, `hno`, `hc`, `hs`: the library and its two
copies. `hR`: the library may refuse.
- `htr`: `transform` runs from the commitment's calls to its return, does not stop, and takes at most `t` bytes of the
  heap. `ht`: the heap has room for two such calls.

No premise says that an allocation succeeds: `roomsM_host` proves it from the room. -/
theorem commit_ood_two (hF : HostFacts G C) (hT : ThreadFacts C) (hP : CodePlaced commitCode)
    {kl kc ks : Nat} {lt lo lp : Option String}
    (hp : NativeRustcX64.Placed (libcOf { topology := lt, once := lo, pool := lp }) kl)
    (hno : (libcOf { topology := lt, once := lo, pool := lp }).all noZmmsDf = true)
    (hc : NativeRustcX64.Placed Common.Memcpy.code kc) (hs : NativeRustcX64.Placed Common.Memset.code ks) (hR : Host.refuses) {t a : Nat}
    (ht : 2 * t + a ≤ 0xF000000)
    (htr : ∀ r, TransformTo (fun _ => False) (wrtR 64 (t + r)) (wrt 64) (wrtR 64 r) (transformStack 64) (sinkStack 64)
      4 sT 2 pE wE cellW (scW C) (zs 1024) (mC G C)) :
    ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧
      Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + 3748) ∧
        OodStop (wrtR 64 a) (commitStack 64) sT 2 pE wE cellW (scW C) (zs 1024) spongeZ [] (mC G C) s.data)
        ⟨mC G C, Host.addrOf (k + 3267)⟩ := by
  have hC := CommitCode.of_placed hP
  obtain ⟨k, hk⟩ := hC.prove
  obtain ⟨_, hpT⟩ := hC.claimShim
  obtain ⟨_, hpE⟩ := hC.evalParRow
  obtain ⟨h1, -, h3⟩ := commit_premises_two (G := G) hF hT
  have hL : ∀ S, CContracts (wrt 64) S tbP := fun S => cContracts hp hno hc hs hR
  have hlen : (zs 1024).length = 1024 := List.length_replicate
  have hlog := (commit_sizes (G := G) (C := C)).1
  have hi : (wrtR 64 (commitOodRoom (mC G C) t 0 0 2 + a)).Inv sT (mC G C).dmem := by
    obtain ⟨h, hi⟩ := (rtAt hF data_commit).1
    refine ⟨h, hi, ?_⟩
    have := hi.bump.2.symm.trans (bump_two hF).2
    have := ood_room_two (G := G) (C := C) t
    omega
  refine ⟨k, hk, (commit_ood_room (R := wrtR 64) (rt := wrt 64) (Full := False) (S0 := 64) (T := 2) (t := t) (a := a)
    (tb := tbP) (off := C scratchDtpoffLabel) (proof := []) (pv := ⟨0, 0⟩) (p := 0) hP hk
    (roomsM_host 64 64 hp hno hc hs) (LibcWitness.wrtR_wrt 64) (Nat.le_refl 64) (fun _ => Nat.le_refl 64)
    (hL 64).memcpy (hL 64).memset (hL 64).calloc (fun r => tls_room 64 64 r hp hno) (hL 64).plt (fun r => ?_)
    (fun r b w buf σ lines cx pin a' d h hv => (htr r b w buf σ lines cx pin a' d h hv).mono fun _ hs =>
      hs.imp_right False.elim)
    (Nat.le_refl _) tb_eq.symm rfl (h1.of_inv hi) (ood_entry_two hF hT stacks_two.2) h3 ?_ ?_ ?_ ?_ (by decide)
    (by unfold FewThreads; decide) (by decide) ?_).mono fun _ hs => ?_⟩
  · exact ProverX64V3Clmul.Mle.EvalPar.mleDrain_host (S' := 64) (rt := wrtR 64 r) (tb := tbP) hp hno
      (fun S => (hL S).futexWake) hpT hpE
      (fun _ _ ⟨_, hi, _⟩ => hi.tls0) (tls_room 64 64 r hp hno) (hL 64).plt (by decide)
      (by unfold ProverX64V3Clmul.Mle.EvalPar.claimStack; decide) cellW (C scratchDtpoffLabel)
  · rw [msg_commit]
    decide
  · rw [hlen, hlog]
    unfold Contract.Commit.MleEvalPar.ParFits
    decide
  · rw [hlen, hlog]
    unfold ProverX64V3Clmul.Mle.EvalPar.SmallTable
    decide
  · rw [hlog]
    decide
  · unfold finBytes
    rw [shape_two.1]
    decide +kernel
  · exact hs.resolve_right fun h => h.elim (fun h => h.2.elim (fun h => h.1) fun h => h sized_two) fun h => h.1

end

end

#guard_axioms commit_ood_two

end ProverAsm.Witness.TwoState
