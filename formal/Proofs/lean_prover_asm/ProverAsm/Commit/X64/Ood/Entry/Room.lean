module

public import ProverAsm.Commit.X64.Ood.Entry.Producer
public import ProverAsm.Transcript.X64Tier.AddRoot.Placed
public import ProverX64V3Clmul.Mle.EvalPar.Room
import ProverAsm.Heavy

/-!
# From `commit_keeping`'s stop to `ood_sample`'s with room in the heap

`entry_ood_room`: from 3673 to 3748, `add_root` and `ood_sample` on the pinned code, the run stops only when an
allocation fails, which only `Full` allows. The heap needs `oodRoom` bytes: `add_root`'s append to the proof (at most
`capA` bytes), `sample_vec`'s challenges, the four blocks of `mle_eval_par`, and `ood_sample`'s append (at most `capB`
bytes). On a host whose allocator does not fail while there is room, `Full` is false, and the run does not stop.

The sizes are those of a table that `mle_eval_par` evaluates itself. They are hypotheses (`ParFits`, not `SmallTable`,
fewer than `26` coordinates, `FewThreads`), as is a proof of fewer than `2^63` bytes after both appends.
-/

namespace ProverAsm.Commit.X64.Ood.Entry

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Ood ProverAsm.Contract.Commit.Room
open ProverAsm.Statement.TranscriptTier (VecHdr rootObserved duplexStack)
open ProverAsm.Transcript.X64Tier.SampleVec (frameSize)
open ProverAsm.Runtime.X64.Reserve (newCap)
open ProverAsm.Contract.Commit.MleEvalPar (ParFits)
open ProverX64V3Clmul.Mle.EvalPar (claimStack closedStack closed_budget SmallTable)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

@[expose] public section

/-- The capacity of the proof's `Vec` after `add_root`, at most: a proof of `len` bytes in a block of `cap`. -/
def capA (len cap : Nat) : Nat := newCap len 32 cap 1

/-- The capacity after `ood_sample`, at most. -/
def capB (len cap : Nat) : Nat := newCap (len + 32) 24 (capA len cap) 1

/-- The room for `mle_eval_par`'s four blocks, for `n` coordinates and `T` threads. -/
def mleRoom (n T : Nat) : Nat :=
  blockRoom (24 * 2 ^ min n 10) + (alignedRoom (192 * (2 ^ min n 10 / 8)) +
    (blockRoom (24 * 2 ^ (n - min n 10)) + alignedRoom (128 * T)))

/-- The room that `ood_sample` takes, its append to the proof at most `B` bytes. -/
def sampleRoom (n T B : Nat) : Nat := blockRoom (24 * n) + (mleRoom n T + blockRoom B)

/-- **The room that 3673 to 3748 takes**, for a proof of `len` bytes in a block of `cap`, `n` coordinates and `T`
threads. -/
def oodRoom (len cap n T : Nat) : Nat :=
  blockRoom (capA len cap) + sampleRoom n T (capB len cap)

section
variable [Host]

/-- An allocation of at most `N` bytes, from room for `N`. -/
theorem mallocTo_le {R : Nat → Runtime} {Full : Prop} {S N n a : Nat} (h : Rooms R Full S) (h0 : 0 < n) (hn : n ≤ N) :
    MallocTo (R (blockRoom N + a)) (R a) Full S n :=
  (h.malloc n a h0).of_weak (h.weak (by unfold blockRoom; omega))

theorem reallocTo_le {R : Nat → Runtime} {Full : Prop} {S N n a : Nat} (h : RoomsR R Full S) (h0 : 0 < n) (hn : n ≤ N) :
    ReallocTo (R (blockRoom N + a)) (R a) Full S n := fun σ n0 m hm =>
  h.realloc n a h0 σ n0 m ⟨RtPre.weak (h.weak (by unfold blockRoom; omega)) hm.1, hm.2⟩

variable {R : Nat → Runtime} {Full : Prop} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {sponge : Sponge} {proof : List UInt8} {pv : VecHdr} {p : BitVec 64}
  {m0 m1 : MachineData} {k : Nat}

theorem grow_full {N : Nat} (hN : N < 2 ^ 63) {s : MachineState}
    (hs : ProverAsm.Runtime.X64.ReserveFs.GrowStop Full N s) : Full ∧ AllocStop s := (hs.2.resolve_right (by omega)).imp_right FailStop.alloc

/-- `mle_eval_par` with room for its four blocks. -/
theorem mle_room {km kt kr kp kf kd : Nat}
    (hpm : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearMleEvalPar.code km)
    (hpt : NativeRustcX64.Placed ProverX64V3Clmul.Pool.Closure0Closure1.code kt)
    (hpr : NativeRustcX64.Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kr)
    (hpp : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    {S0 Sr a n len : Nat} {tb : BitVec 64} {off : Nat} (hR : RoomsM R Full S0) (hfit : ∀ r, (R r).budget ≤ S0)
    (htls : ∀ r, TlsGetAddrSpec (R r) S0 tb) (hplt : PltJmp "__tls_get_addr")
    (hdr : ∀ r, ProverX64V3Clmul.Pool.MleEvalPar.MleDrain (R r) (claimStack S0) cell off) (hS0 : closedStack S0 ≤ Sr)
    (hok : ParFits len n) (hbig : ¬ SmallTable len n) (hn26 : n < 26) (hT0 : 0 < T) (hT : FewThreads T) :
    ProverAsm.Contract.Commit.MleEvalPar.MleEvalParSpecIn (fun s => Full ∧ AllocStop s) (R (mleRoom n T + a)) (R a) Sr
      cell tb off T len n := by
  have hn3 : 3 ≤ n := hok.2.1
  have hp8 : 0 < 2 ^ min n 10 / 8 :=
    Nat.div_pos (Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))) (by decide)
  have he : mleRoom n T + a = blockRoom (24 * 2 ^ min n 10) + (alignedRoom (192 * (2 ^ min n 10 / 8)) +
      (blockRoom (24 * 2 ^ (n - min n 10)) + (alignedRoom (128 * T) + a))) := by
    simp only [mleRoom, Nat.add_assoc]
  rw [he]
  exact ProverX64V3Clmul.Mle.EvalPar.mleEvalPar_room hpm hpt hpr hpp hpf hpd hok hbig hn26 hT
    (hR.weak (Nat.le_add_left _ _)) (hR.weak (Nat.le_add_left _ _)) (hR.weak (Nat.le_add_left _ _))
    (hR.weak (Nat.le_add_left _ _)) (hR.malloc _ _ (Nat.mul_pos (by decide) (Nat.two_pow_pos _)))
    (hR.memalign 6 _ _ (by decide) (by decide) (Nat.mul_pos (by decide) hp8))
    (hR.malloc _ _ (Nat.mul_pos (by decide) (Nat.two_pow_pos _)))
    (hR.memalign 7 _ _ (by decide) (by decide) (Nat.mul_pos (by decide) hT0)) (hfit _) (hR.free _) (hR.free _) (htls _)
    hplt (hdr _) hS0

/-- **`ood_sample` with room for `sampleRoom` bytes** (3677 to 3748). -/
theorem ood_room {kv kx kg kh km kt kr kp kf kd : Nat}
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    (hpv : NativeRustcX64.Placed ProverX64V3Clmul.Transcript.ProverStateSampleVec.code kv)
    (hpx : NativeRustcX64.Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kx)
    (hpg : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kg)
    (hph : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kh)
    (hpm : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearMleEvalPar.code km)
    (hpt : NativeRustcX64.Placed ProverX64V3Clmul.Pool.Closure0Closure1.code kt)
    (hpr : NativeRustcX64.Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kr)
    (hpp : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    {S0 Sr a n : Nat} {tb : BitVec 64} {off : Nat} (hR : RoomsM R Full S0) (hfit : ∀ r, (R r).budget ≤ S0)
    (htls : ∀ r, TlsGetAddrSpec (R r) S0 tb) (hplt : PltJmp "__tls_get_addr")
    (hdr : ∀ r, ProverX64V3Clmul.Pool.MleEvalPar.MleDrain (R r) (claimStack S0) cell off) (hS0 : closedStack S0 ≤ Sr)
    (hSd : duplexStack + frameSize ≤ Sr) (hSr : Sr + 8 ≤ S) (htb : sc.tbs 0 = tb) (hoff : sc.off = off)
    {buf : BitVec 64} {cap B : Nat} (hn : proveOodLoc.logN m0 = n) (hok : ParFits msg.length n)
    (hbig : ¬ SmallTable msg.length n) (hn26 : n < 26) (hT0 : 0 < T) (hT : FewThreads T)
    (hN : newCap proof.length 24 cap 1 ≤ B) (hB : B < 2 ^ 63)
    (h : OodPre (R (sampleRoom n T B + a)) S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap msg m0) :
    Eventually (step1 Host.exe) (fun s => (s.pc = Host.addrOf (k + 3748) ∧
      OodEnd (R a) S σ0 T pool wp cell sc sponge proof buf cap msg m0 s.data) ∨ (Full ∧ AllocStop s))
      ⟨m0, Host.addrOf (k + 3677)⟩ := by
  obtain ⟨-, -, -, -, -, -, -, hb⟩ := closed_budget S0
  subst htb hoff hn
  have he : sampleRoom (proveOodLoc.logN m0) T B + a = blockRoom (24 * proveOodLoc.logN m0) +
      (mleRoom (proveOodLoc.logN m0) T + (blockRoom B + a)) := by simp only [sampleRoom, Nat.add_assoc]
  rw [he] at h
  have hx := ProverAsm.Transcript.X64Tier.Duplex.duplex_spec hpx
  have hf : frameSize = 112 := rfl
  have hw : ∀ x y, Weaker (R (x + y)) (R y) := fun _ _ => hR.weak (Nat.le_add_left _ _)
  refine ood_runIn (B := (· ≤ newCap proof.length 24 cap 1)) hp (hw _ _) (hw _ _) (hw _ _) (by omega) hSr (by omega) hx
    (ProverAsm.Transcript.X64Tier.SampleVec.sampleVec_specIn (hw _ _) hpv
      (fun h0 => hR.malloc _ _ (Nat.mul_pos (by decide) h0)) hx (by omega) hSd)
    (mle_room hpm hpt hpr hpp hpf hpd hR hfit htls hplt hdr hS0 hok hbig hn26 hT0 hT) (fun σ hd hc _ => ?_) h
  subst hc
  exact fun m hm e1 e2 => (ProverAsm.Runtime.X64.ReserveFs.reserve_fs_in hpg hph (hw _ _)
    (fun _ h1 h2 => mallocTo_le hR.toRooms h1 (h2.trans hN)) (fun _ h1 h2 => reallocTo_le hR.toRoomsR h1 (h2.trans hN))
    (by omega) m hm e1 e2).mono fun _ hs => hs.imp_right (grow_full (Nat.lt_of_le_of_lt hN hB))

/-- `add_root` with room for its append to the proof, on every state that holds the bytes of a hole. -/
theorem root_room {ka kx kg kh : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Transcript.ProverStateAddRoot.code ka)
    (hpx : NativeRustcX64.Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kx)
    (hpg : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kg)
    (hph : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kh)
    {S0 a : Nat} (hR : RoomsM R Full S0) (hA : capA proof.length pv.cap.toNat < 2 ^ 63) :
    AddRootSpecHIn (fun s => Full ∧ AllocStop s) (· ≤ capA proof.length pv.cap.toNat)
      (R (blockRoom (capA proof.length pv.cap.toNat) + a)) (R a) (S0 + 80) proof ⟨pv, ⟨0, p⟩, []⟩ := by
  have hw : Weaker (R (blockRoom (capA proof.length pv.cap.toNat) + a)) (R a) := hR.weak (Nat.le_add_left _ _)
  have hm : ∀ n, 0 < n → n ≤ newCap proof.length 32 pv.cap.toNat 1 →
      MallocTo (R (blockRoom (capA proof.length pv.cap.toNat) + a)) (R a) Full S0 n := fun _ h1 h2 =>
    mallocTo_le hR.toRooms h1 h2
  have hr : ∀ n, 0 < n → n ≤ newCap proof.length 32 pv.cap.toNat 1 →
      ReallocTo (R (blockRoom (capA proof.length pv.cap.toNat) + a)) (R a) Full S0 n := fun _ h1 h2 =>
    reallocTo_le hR.toRoomsR h1 h2
  revert hw hm hr
  generalize R (blockRoom (capA proof.length pv.cap.toNat) + a) = rt
  generalize R a = rt'
  intro hw hm hr
  refine addRootSpecHIn_of fun H σ sponge openings root m h => ?_
  exact (ProverAsm.Transcript.X64Tier.AddRoot.add_root_in_placed (h := ⟨pv, ⟨0, p⟩, []⟩) hpa hpx hpg hph hw.hold
    (fun n h1 h2 => (hm n h1 h2).hold) (fun n h1 h2 => (hr n h1 h2).hold) (Nat.le_refl _) sponge openings root m h).mono
    fun _ hs => hs.imp_right (grow_full hA)

/-- **From `commit_keeping`'s stop to `ood_sample`'s with room for `oodRoom` bytes**: the run ends at 3748 with
`OodStop`
and room for `a` bytes, or stops because an allocation failed, which only `Full` allows. `RoomsM R Full S0` is the
allocator's contract with room. `__tls_get_addr` meets its contract with each room, and so does the dispatch of
`mle_eval_par` (`MleDrain`, which `drain`'s contract gives). -/
theorem entry_ood_room {ka kv kx kg kh km kt kr kp kf kd : Nat}
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Transcript.ProverStateAddRoot.code ka)
    (hpv : NativeRustcX64.Placed ProverX64V3Clmul.Transcript.ProverStateSampleVec.code kv)
    (hpx : NativeRustcX64.Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kx)
    (hpg : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kg)
    (hph : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kh)
    (hpm : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearMleEvalPar.code km)
    (hpt : NativeRustcX64.Placed ProverX64V3Clmul.Pool.Closure0Closure1.code kt)
    (hpr : NativeRustcX64.Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kr)
    (hpp : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    {S0 Sr a n : Nat} {tb : BitVec 64} {off : Nat} (hR : RoomsM R Full S0) (hfit : ∀ r, (R r).budget ≤ S0)
    (htls : ∀ r, TlsGetAddrSpec (R r) S0 tb) (hplt : PltJmp "__tls_get_addr")
    (hdr : ∀ r, ProverX64V3Clmul.Pool.MleEvalPar.MleDrain (R r) (claimStack S0) cell off) (hS0 : closedStack S0 ≤ Sr)
    (hSd : duplexStack + frameSize ≤ Sr) (hSr : Sr + 8 ≤ S) (htb : sc.tbs 0 = tb) (hoff : sc.off = off)
    (hn : proveCommitLoc.logN m0 = n) (hok : ParFits msg.length n) (hbig : ¬ SmallTable msg.length n) (hn26 : n < 26)
    (hT0 : 0 < T) (hT : FewThreads T) (hcap : capB proof.length pv.cap.toNat < 2 ^ 63)
    (h : CommitPre (R (oodRoom proof.length pv.cap.toNat n T + a)) S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0)
    (hq : Keep.CommitEnd (R (oodRoom proof.length pv.cap.toNat n T + a)) S σ0 T pool wp cell sc msg m0 m1)
    (hdf : m1.df = false) :
    Eventually (step1 Host.exe) (fun s => (s.pc = Host.addrOf (k + 3748) ∧
      OodStop (R a) S σ0 T pool wp cell sc msg sponge proof m0 s.data) ∨ (Full ∧ AllocStop s))
      ⟨m1, Host.addrOf (k + 3673)⟩ := by
  obtain ⟨-, -, -, -, -, -, -, hb⟩ := closed_budget S0
  have hAB : capA proof.length pv.cap.toNat ≤ capB proof.length pv.cap.toNat := by unfold capB newCap; omega
  have he : oodRoom proof.length pv.cap.toNat n T + a = blockRoom (capA proof.length pv.cap.toNat) +
      (sampleRoom n T (capB proof.length pv.cap.toNat) + a) := by simp only [oodRoom, Nat.add_assoc]
  rw [he] at h hq
  have hw : ∀ x y, Weaker (R (x + y)) (R y) := fun _ _ => hR.weak (Nat.le_add_left _ _)
  refine (ood_entryIn hp (hw _ _) (root_room hpa hpx hpg hph hR (Nat.lt_of_le_of_lt hAB hcap))
    (by simp only [ProverAsm.Statement.TranscriptTier.addRootStack, duplexStack]; omega) h e hq hdf).bind fun s hs => ?_
  rcases hs with ⟨hpc, ⟨σ', lines, buf, cap, hpre, ha, hho, hwd, hdat⟩, cap', hcw, hcle⟩ | hs
  swap
  · exact .done _ (.inr hs)
  have hcE : cap = cap' := by
    have hps : proveOodLoc.ps s.data = frameAt m0 960 := congrArg (· + BitVec.ofNat 64 960) ha.rsp
    have hu := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hps] at hu
    exact (ProverAsm.Bus.X64.wordAt_of_usizeAt hu).2.symm.trans hcw.2
  have hN : newCap (proof ++ digestBytes (commitRoot m0 msg)).length 24 cap 1 ≤ capB proof.length pv.cap.toNat := by
    rw [hcE, List.length_append, ProverAsm.Commit.X64.Finish.length_digestBytes]
    unfold capB newCap
    omega
  obtain ⟨m, pc⟩ := s
  simp only at hpc
  subst hpc
  refine (ood_room hp hpv hpx hpg hph hpm hpt hpr hpp hpf hpd hR hfit htls hplt hdr hS0 hSd hSr
    (sc := { sc with lines := lines }) htb hoff (hwd.1.trans hn) hok hbig hn26 hT0 hT hN hcap hpre).mono
    fun s hs => hs.imp_left fun ⟨h3, h4⟩ => ⟨h3, ?_⟩
  exact ood_stop (by omega) ⟨h.1, h.2.1, h.2.2.1, RtPre.weak ((hw _ _).trans (hw _ _)) h.2.2.2.1, h.2.2.2.2⟩ e
    (oodPre_weak (hw _ _) hpre) { ha with rt := dispatchRt_weak (hw _ _) ha.rt } hho hwd hdat h4

end

end

#guard_axioms ood_room
#guard_axioms entry_ood_room

end ProverAsm.Commit.X64.Ood.Entry
