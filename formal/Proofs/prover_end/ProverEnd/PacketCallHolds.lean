import ProverAsm.Witness.ColdRandom
import ProverAsm.Witness.LaterCall
import ProverAsm.Witness.LinkPlaced
import ProverX64V3Clmul.Execute.ExecOnce.LaterCalls
import ProverX64V3Clmul.Shim.ExecuteJoin.Example
import ProverX64V3Clmul.Shim.ProveJoin.EachTarget
import ProverEnd.EndPremises
import ProverEnd.ProveEntry
import ProverAsm.Heavy

/-!
# A legal call of C5.08 and an execution of it, on one host (x86-64)

**`packetCall_runs`**, **`packetCall_runs_warm`**: the premises of `PacketReturn` hold together, with no premise, on `ColdLib.host2`, at the first call of a process and at a later one, which finds a pool of two threads: `PacketCall.Legal` holds of a call, and there is an execution of this call with all that `RunToExit` asks. The input is one on which the executor halts and that has a witness.
The memory of the first call is the one of Execute's example (`written_call`); that of the later call is `LaterCall.dL` with another return address. The return address is at no directive of the program.

**It is a consistency example on a model library**, with the limits of `ProverAsm/Witness/ColdCall.lean`: a program of one instruction, no real process, and the setup of a fresh `TOPOLOGY` stops there. So nothing here says that a call comes to the packet, nor which end the execution has.
-/

namespace ProverEnd

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Commit.X64.Keep (CommitCode)
open ProverAsm.Witness ProverAsm.Witness.ColdLib ProverAsm.Witness.ColdCall ProverAsm.Witness.EntryProve
open ProverAsm.Witness.EntryLoaded (argR wInput)
open ProverX64V3Clmul.DispKit (exists_trace)
open ProverX64V3Clmul.Execute.ExecOnce ProverX64V3Clmul.Shim.ExecuteJoin
open ProverAsm.Statement.Closed (inv_step inv_start)
open Deployment.C5.Target (PacketCall)

attribute [local instance high] instLabelsOfHost
attribute [local instance high] host2

/-- **A legal call with its return address at no code has an execution with the premises of `RunToExit`.** `h`: the code, the linked file and the library of the host, as an example of a first call has them. -/
private theorem runs_of {b b0 : ProverX64V3Clmul.Shim.Ctx} {R R0 M M0 : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {Sw S Sc ke kp k ks kw : Nat} {T : Nat → MachineState} {eno : BitVec 64} {V : ProverAsm.Runtime.Hrk.Seen}
    (h : EntryPremises b0 wInput R0 M0 tbP (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel) Sw S Sc ke kp k ks kw none T eno V) (hrt : b0.rt = b.rt) (hS : b0.S = b.S) (hk : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hI : LegalCall b wInput R tbP (tbP + addrOf workerIdDtpoffLabel) (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel) M t) (hO : ExecOnlyAt b.σ₀ tbP (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hM : ∀ q, M q → ¬ ProverAsm.Statement.Commit.X64.InRegions execOnly.readOnly q) (hret : retOf b.m0 = noCode)
    (hrandom : ∀ r, ProverX64V3Clmul.DispKit.Trace r → ∃ e, @ProverAsm.Runtime.Hrk.HrkCallsWith (Frozen.P08.exitHost [noCode]) b.rt (ProverX64V3Clmul.DispKit.CallOff (· ∈ [noCode]) r) (fun _ _ _ _ ↦ True) b.rt.budget e ProverAsm.Statement.Closed.anyAnswer) :
    ∃ c : PacketCall, c.Legal ∧ c.b = b ∧ ∃ e r, c.Runs e r := by
  obtain ⟨W, ex, he, hW⟩ := witness_w
  obtain ⟨Rp, hRp⟩ := replay_of_execute _ ex he
  have hc := PlacedCode.runCode h.list h.more h.execution
  obtain ⟨ka, hka⟩ := hc.alloc
  obtain ⟨kl, hkl⟩ := hc.layout.code
  obtain ⟨_, _, kR, _, _, _, _, _, _, _, _, hb, -⟩ := hc.build
  have hC := CommitCode.of_placed hc.commit
  obtain ⟨kn, hkn⟩ := hC.builderNew
  obtain ⟨kt, hkt⟩ := hC.standard
  obtain ⟨kf, hkf⟩ := hC.builderFinish
  obtain ⟨kg, hkg⟩ := hC.finishGrow
  obtain ⟨kv, hkv⟩ := hC.sampleVec
  obtain ⟨kh, hkh⟩ := hC.finishGrowBytes
  obtain ⟨kc, hkc⟩ := (ProverAsm.Commit.X64.Absorb.AbsorbCode.of_placed (hc.commit.mono (List.subset_append_left _ _))).onceClosure
  obtain ⟨r, hT, hT0⟩ := exists_trace ⟨b.m0, Host.addrOf b.k⟩
  obtain ⟨e, hrnd⟩ := hrandom r hT
  refine ⟨{ b, x := wInput, ex, Rp, W, R := _, tb := _, off := _, M, t, Sw, S, Sc, cd := ke, ka, kR, ko := k, kr := ks, ke := kw, kn, ks := kt, kf, kg, kc, kv, kh, kl }, {
    listed := h.list
    more := h.more
    shim := hk
    body := h.execution
    alloc := hka
    blocks := hb.run
    once := h.once
    run := h.segments
    walk := h.walk
    commit := ⟨hkn, hkt, hkf, hkg, hkc, hkv, hkh⟩
    layout := hkl
    link := { h.link with claim := claim_wrap hostFacts2, gPow := LaterCall.vtable_wrap hostFacts2 }
    secs := h.secs
    execLink := h.exec
    execOnly := hO
    tables := h.tables
    library := (hrt ▸ hS ▸ h.library)
    profile := (hrt ▸ h.getenv)
    walkStack := (hrt ▸ h.claimStack)
    workerStack := h.workerStack
    onceStack := h.callerStack
    call := hI
    keptOff := hM
    valid := h.valid
    rate := h.rate
    fits := h.fits
    halts := he
    replay := hRp
    witness := hW
    mask := pathMask_of_legal hI }, rfl, e, r, {
    trace := hT
    start := hT0
    outside := fun _ _ _ _ _ _ ↦ hret ▸ noCode_ne _
    library := by
      show @ProveLibraryDf (Frozen.P08.exitHost [retOf b.m0]) _ _ _ _ _ _ _
      rw [hret, exit_same]
      exact (hrt ▸ hS ▸ h.library)
    profile := by
      show @GetenvDbgProfSpec (Frozen.P08.exitHost [retOf b.m0]) _ _
      rw [hret, exit_same]
      exact (hrt ▸ h.getenv)
    random := by
      show @ProverAsm.Runtime.Hrk.HrkCallsWith (Frozen.P08.exitHost [retOf b.m0]) _ (ProverX64V3Clmul.DispKit.CallOff (· ∈ [retOf b.m0]) r) _ _ _ _
      rw [hret]
      exact hrnd }⟩

/-- **There is a legal first call of C5.08 with an execution of it**: no pool is there yet. -/
theorem packetCall_runs : ∃ c : PacketCall, c.Legal ∧ PoolUninit c.b.m0.dmem ∧ ∃ e r, c.Runs e r := by
  obtain ⟨b, R, M, Sw, S, Sc, ke, kp, k, ks, kw, T, h, -, -, k0, rfl⟩ := cold_entry (Sl := 400) (by decide)
  obtain ⟨⟨_, _, _, _⟩, σ, m0, m, ⟨_, _, _, _, _⟩, -, w2, -, w4, w5, w6, hret, w7, w8, ax, aR, ab, ac, -, e1, e2, e3, e4, e5⟩ := written_call 0 0 0 0 0
  dsimp only at ax aR ab ac e1 e2 e3 e4 e5
  subst ax aR ab ac e1 e2 e3 e4 e5
  obtain ⟨hr, M', t', hk, hK⟩ := inv_step (inv_start w2 w4) w5
  let b' : ProverX64V3Clmul.Shim.Ctx := { bF k0 (400 + 1312) Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt) with m0 := m }
  have got : ∀ {q}, CallByte (ProverX64V3Clmul.Shim.frameSize + 130160) 8 argR 0#64 0 m q → GotApart q 1 := fun hq ↦ Classical.not_not.1 fun hn ↦ (w6.own _ hq).2 (.inr hn)
  have C : CallerInput b' wInput argR := {
    input := w6.input
    output := w6.output
    align := w6.align
    df := w6.flag
    stack := w6.stack
    stackOwn := fun q hq ↦ (w6.own q (.inr (.inr (.inr hq)))).1
    stackGot := fun l hl i hi hs ↦ got (.inr (.inr (.inr hs))) l hl i hi (by unfold InRange; simp)
    areas := fun q hq ↦ ⟨(w6.apart.1 q hq).1, (w6.apart.1 q hq).2.1, (w6.apart.1 q hq).2.2, (w6.own q (.inl hq)).1⟩
    out := fun q hq ↦ ⟨(w6.apart.2.1 q hq).1, (w6.apart.2.1 q hq).2, (w6.own q (.inr (.inl hq))).1⟩
    buf := fun q hq ↦ ⟨w6.apart.2.2 q hq, (w6.own q (.inr (.inr (.inl hq)))).1⟩
    outWrap := w6.wrap
    empty := fun _ o _ ↦ .inr (show (0#64).toNat + 0 ≤ o.1.toNat from Nat.zero_le _)
    got := fun q hq ↦ got (hq.elim .inl fun hq ↦ hq.elim (fun hq ↦ .inr (.inl hq)) fun hq ↦ .inr (.inr (.inl hq)))
    live := fun _ h ↦ nomatch h }
  obtain ⟨t'', hI, hO, hM⟩ := hk.laterCalls h.legal h.objects hr.2.1 hr.2.2 b' wInput argR rfl ⟨⟨⟨rfl, rfl⟩, hr.2.1, fun _ _ ↦ rfl, fun q hq ↦ w5.quiet.own q (hK q (hq.imp_right .inl)), fun _ h _ ↦ h, fun _ h ↦ .inl h⟩, hk.hole, hr⟩ h.prove C
    fun q hq ↦ ⟨fun hx ↦ (w6.own q hq).2 (hK q (.inl hx)), fun hx ↦ (w6.own q hq).2 (hK q (.inr (.inl hx)))⟩
  obtain ⟨c, h1, e, h2⟩ := runs_of h rfl rfl h.prove hI hO hM (b := b') hret fun r hr ↦ (w7 r hr).imp fun _ h ↦ h.2
  exact ⟨c, h1, e ▸ w8, h2⟩

/-- **The input's premises with other bytes in the caller's stack**: the same bytes are mapped, and off the call's stack nothing changes. -/
private theorem input_stack {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {d : DataMem} (I : ProveInput b x R) (hs : ∀ p, (d.get? p).isSome = (b.m0.dmem.get? p).isSome)
    (same : ∀ p, ¬ scratchRet b.m0 (ProverX64V3Clmul.Shim.frameSize + b.S) p → d.get? p = b.m0.dmem.get? p) : ProveInput { b with m0 := { b.m0 with dmem := d } } x R where
  input := ProverX64V3Clmul.Shim.InputAt.congr I.input fun p hp ↦ same p (I.areas p hp).2.2.1
  output := ProverX64V3Clmul.Shim.OutputAt.congr I.output (fun p hp ↦ (hs p).trans hp) fun i hi ↦ same _ (I.out _ (ProverAsm.Runtime.inRange_add (by omega))).2.1
  align := I.align
  df := I.df
  rt := by
    obtain ⟨⟨s1, s2, s3⟩, i1, l1, o1, g1, a1⟩ := I.rt
    exact ⟨⟨s1, s2, fun i hi ↦ (hs _).trans (s3 i hi)⟩, b.rt.inv_frame _ _ _ i1 fun p hp ↦ same p fun h ↦ o1 p h hp, ⟨l1.1, l1.2.1, fun c hc ↦ ⟨fun i hi ↦ (hs _).trans ((l1.2.2 c hc).1 i hi), (l1.2.2 c hc).2⟩⟩, o1,
      ⟨fun l hl ↦ ⟨(g1.1 l hl).1.of_agree fun i hi ↦ same _ (a1 l hl i hi), (g1.1 l hl).2⟩, g1.2⟩, a1⟩
  hole := fun p hp ↦ by
    have h := I.hole p hp
    have e := hs p
    revert h e
    show (b.m0.dmem.get? p).isNone = true → (d.get? p).isSome = (b.m0.dmem.get? p).isSome → (d.get? p).isNone = true
    cases b.m0.dmem.get? p <;> cases d.get? p <;> simp
  areas := I.areas
  out := I.out
  buf := I.buf
  outWrap := I.outWrap
  empty := I.empty
  got := I.got
  live := I.live

/-- **The objects of a legal call are off the bytes that the process keeps.** -/
private theorem kept_off {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R M : BitVec 64 → Prop} {tb cell : BitVec 64} {off : Nat} {t : Option ProverX64V3Clmul.Hints.GPowHdr} (I : LegalCall b x R tb cell off M t) {q : BitVec 64}
    (hq : CallByte (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0 q) : ¬ KeptByte b.σ₀ tb M t q := by
  rintro (h | ⟨r, hr, hx⟩)
  · have up : ∀ p, M p ∨ ProverX64V3Clmul.Hints.TableMem t p → sharedMem tb M t p := fun _ h ↦ h.imp_left .inl
    exact I.apart q (h.elim (fun h ↦ .inl (up q h)) fun ⟨c, hc, ⟨p, hp, hi⟩, hx⟩ ↦ .inr ⟨c, hc, ⟨p, up p hp, hi⟩, hx⟩) hq
  · exact (List.mem_append.1 hr).elim (fun hr ↦ ((I.image.held.held r hr).2 q hx).2.2 hq) fun hr ↦ ((I.image.held.cells r hr).2 q hx).2.2 hq

/-- The memory of the state `m` with the bytes `0xFF` at the return address. -/
private def retWritten (m : MachineData) : MachineData := { m with dmem := writeBytes m.dmem (rspOf m) (fun _ ↦ 0xFF) 8 }

private theorem retWritten_get (m : MachineData) (p : BitVec 64) : (retWritten m).dmem.get? p = if (p - rspOf m).toNat < 8 then some 0xFF else m.dmem.get? p := get?_writeBytes _ _ _ _ _ (by decide)

/-- The call `b` with that return address. -/
private def retB (b : ProverX64V3Clmul.Shim.Ctx) : ProverX64V3Clmul.Shim.Ctx := { b with m0 := retWritten b.m0 }

/-- **A legal later call stays legal with another return address**, one that is at no code. `hmap`: the input's bytes are data memory. -/
private theorem later_ret {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R M : BitVec 64 → Prop} {tb : BitVec 64} {off : Nat} {t : Option ProverX64V3Clmul.Hints.GPowHdr} (K : KeptState b.σ₀ tb off M t b.m0) (I : ProveInput b x R)
    (hmap : ∀ p, R p → (b.m0.dmem.get? p).isSome) (hk : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hI : LegalCall b x (InMem R b.m0.dmem) tb (tb + addrOf workerIdDtpoffLabel) off M t)
    (hO : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 (InMem R b.m0.dmem) b.buf b.cap b.m0) :
    retOf (retB b).m0 = noCode ∧ ∃ t', LegalCall (retB b) x (InMem R (retB b).m0.dmem) tb (tb + addrOf workerIdDtpoffLabel) off M t' ∧ ExecOnlyAt (retB b).σ₀ tb (ProverX64V3Clmul.Shim.frameSize + (retB b).S) 1 (InMem R (retB b).m0.dmem) (retB b).buf (retB b).cap (retB b).m0 ∧
      ∀ q, M q → ¬ ProverAsm.Statement.Commit.X64.InRegions execOnly.readOnly q := by
  let b' := retB b
  have hr := I.rt
  have slot : ∀ {p : BitVec 64}, (p - rspOf b.m0).toNat < 8 → scratchRet b.m0 (ProverX64V3Clmul.Shim.frameSize + b.S) p := fun {p} hp ↦ by
    obtain ⟨h1, h2, -⟩ := hr.1
    generalize ProverX64V3Clmul.Shim.frameSize + b.S = n at h1 ⊢
    show (p - (rspOf b.m0 - BitVec.ofNat 64 n)).toNat < n + 8
    bv_omega
  have same : ∀ p, ¬ scratchRet b.m0 (ProverX64V3Clmul.Shim.frameSize + b.S) p → b'.m0.dmem.get? p = b.m0.dmem.get? p := fun p hp ↦ (retWritten_get _ p).trans (ite_eq_right fun h ↦ hp (slot h))
  have hs : ∀ p, (b'.m0.dmem.get? p).isSome = (b.m0.dmem.get? p).isSome := fun p ↦ by
    refine (congrArg Option.isSome (retWritten_get b.m0 p)).trans ?_
    by_cases hp : (p - rspOf b.m0).toNat < 8
    · rw [ite_eq_left hp]
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.range_offset (slot hp)
      exact (hr.1.2.2 i hi).symm
    · rw [ite_eq_right hp]
  have J : ProveInput b' x R := input_stack I hs same
  have hr' := J.rt
  have mapped : ∀ {q}, CallByte (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0 q → CallByte (ProverX64V3Clmul.Shim.frameSize + b.S) 1 (InMem R b.m0.dmem) b.buf b.cap b.m0 q := fun hq ↦ hq.imp_left fun hq ↦ ⟨hq, hmap _ hq⟩
  have ro : ∀ {q}, CallByte (ProverX64V3Clmul.Shim.frameSize + b.S) 1 (InMem R b.m0.dmem) b.buf b.cap b.m0 q → ¬ ProverAsm.Statement.Commit.X64.InRegions execOnly.readOnly q := fun hq ⟨r, hr, hx⟩ ↦ ((hO.held r hr).2 _ hx).2.2 hq
  have kept : ∀ {q}, KeptByte b.σ₀ tb M t q ∨ ProverAsm.Statement.Commit.X64.InRegions execOnly.readOnly q → ¬ scratchRet b.m0 (ProverX64V3Clmul.Shim.frameSize + b.S) q := fun hq hx ↦
    hq.elim (kept_off hI (.inr (.inr (.inr hx)))) (ro (.inr (.inr (.inr hx))))
  have C : CallerInput b' x R := ⟨J.input, J.output, J.align, J.df, hr'.1, hr'.2.2.2.1, hr'.2.2.2.2.2, J.areas, J.out, J.buf, J.outWrap, J.empty, J.got, J.live⟩
  refine ⟨retOf_word (wordAt_of_digits (BitVec.isLt _) fun i hi ↦ ?_), K.laterCalls hI hO hr.2.2.1 hr.2.2.2.2.1 b' x R rfl
    ⟨⟨⟨rfl, rfl⟩, hr'.2.2.1, fun q hq ↦ same q (kept hq), fun q hq ↦ (K.kept hr.2.2.1 hq).2, fun _ h _ ↦ h, fun _ h ↦ .inl h⟩, J.hole, hr'.2.1, hr'.2.2.1, hr'.2.2.2.2.1⟩ hk C
    fun q hq ↦ ⟨kept_off hI (mapped hq), ro (mapped hq)⟩⟩
  have hb : ∀ i < 8, some (0xFF : UInt8) = some (UInt8.ofNat ((BitVec.allOnes 64).toNat / 256 ^ i)) := by decide
  show (retWritten b.m0).dmem.get? (rspOf b.m0 + BitVec.ofNat 64 i) = _
  rw [retWritten_get, ite_eq_left (by bv_omega)]
  exact hb i hi

/-- The later call of the model, with the library's stack as at the first one. -/
private noncomputable def warmB [ProverAsm.Runtime.LibcWitness.Two.End] (k : Nat) : ProverX64V3Clmul.Shim.Ctx := { LaterCall.bL k Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt) with rt := wrt (400 + 1312) }

/-- **There is a legal later call of C5.08 with an execution of it**: the process has a pool of two threads. -/
theorem packetCall_runs_warm : ∃ c : PacketCall, c.Legal ∧ ¬ PoolUninit c.b.m0.dmem ∧ TopologyAt 2 c.b.m0.dmem ∧ ∃ e r, c.Runs e r := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨b0, _, _, Sw, S, Sc, ke, kp, k, ks, kw, T, h, -, -, k0, rfl⟩ := cold_entry (Sl := 400) (by decide)
  obtain ⟨⟨_, _, _, _⟩, _, _, _, _, -, -, -, -, -, -, -, w7, -, -, -, -, -, -, e1, e2, e3, -, -⟩ := written_call 0 0 0 0 0
  dsimp only at e1 e2 e3
  subst e1 e2 e3
  have hX : LaterCall.InWindows := fun l hl ↦ windows2 l hl
  obtain ⟨K, hTop, hU, -, -, -, hIn, -, hI, hO, -, -⟩ := LaterCall.premisesL hostFacts2 threads2 hX h.prove
  obtain ⟨hret, t', hI2, hO2, hM2⟩ := later_ret (b := warmB k0) K { hIn with rt := hIn.rt }
    (fun p hp ↦ LaterCall.dL_some (by
      unfold LaterCall.inputR at hp
      omega)) h.prove { hI with hyp := { hI.hyp with rt := hI.hyp.rt } } hO
  have far : ∀ l ∈ LaterCall.windowLabels, ∀ i < 64, (retWritten (LaterCall.mL Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt))).dmem.get? (addrOf l + BitVec.ofNat 64 i) = (LaterCall.mL Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)).dmem.get? (addrOf l + BitVec.ofNat 64 i) := fun l hm i hi ↦ (retWritten_get _ _).trans (ite_eq_right fun hw ↦ by
    have e := hX l hm
    have h1 := LaterCall.few_windows
    have h2 := List.idxOf_lt_length_of_mem hm
    have h3 : rspOf (LaterCall.mL Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)) = 0x40000008#64 := rfl
    unfold ImageWindows.idxAddr at e
    rw [e, h3] at hw
    bv_omega)
  obtain ⟨c, h1, e, h2⟩ := runs_of (b := retB (warmB k0)) h rfl rfl h.prove hI2 hO2 hM2 hret fun r hr ↦ (w7 r hr).imp fun _ h ↦ h.2
  refine ⟨c, h1, e ▸ fun hu ↦ hU (hu.of_agree fun i hi ↦ ?_), e ▸ ProverX64V3Clmul.Runtime.TopologyAt.of_agree hTop fun i hi ↦ far topologyLabel (by decide +kernel) i (Nat.lt_of_lt_of_le hi (by decide)), h2⟩
  have hf := far poolLabel (by decide +kernel) (8 + i) (by omega)
  rw [← ProverAsm.Runtime.add_ofNat_add] at hf
  exact hf.symm

/-- **There is a legal call of C5.08.** -/
theorem packetCall_legal : ∃ c : PacketCall, c.Legal := let ⟨c, h, _⟩ := packetCall_runs; ⟨c, h⟩

end ProverEnd

#guard_axioms ProverEnd.packetCall_runs
#guard_axioms ProverEnd.packetCall_runs_warm
#guard_axioms ProverEnd.packetCall_legal
