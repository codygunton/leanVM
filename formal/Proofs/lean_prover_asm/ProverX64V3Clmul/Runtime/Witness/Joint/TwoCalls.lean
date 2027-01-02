import ProverAsm.Witness.ColdRandom
import ProverAsm.Witness.LaterCall
import ProverAsm.Witness.ModelLibrary
import ProverX64V3Clmul.Execute.ExecOnce.LaterCalls
import ProverX64V3Clmul.Execute.Frozen.P06.SeedAtProve
import ProverX64V3Clmul.Runtime.Witness.Joint.Detected
import ProverX64V3Clmul.Runtime.Witness.Joint.FillTwo
import ProverX64V3Clmul.Shim.C12.NextCallTarget
import ProverX64V3Clmul.Shim.ExecuteJoin.Example
import ProverAsm.Heavy

/-!
# Two calls of the prover on the model host with two threads (x86-64)

Each theorem has no premise. The host is `ColdLib.host2`, where the C library is the model's code, with the contracts of `cold_holds`; for C11.11 it is `hostE`, the same program with a C library beside it (`Witness/ModelLibrary.lean`). The input is one on which the executor halts.

- **`warm_entry`**: the premises of Prove's entry (`EntryPremises`) hold together at a call that finds a ready pool of two threads, whose second worker is there;
- **`detected_entry`**: the same at a call that finds no pool, where `TOPOLOGY` says two threads. So the setup of the pool that this call makes is one for two;
- **`seed_start_warm`**, **`seed_start_detected`** (P.06, the clause on `start`): each of these calls comes to `start` with the premises of that clause, beside the text's outer premises;
- **`next_call_two`** (C12.19): the premises of `nextWarmEntryAfterLate`, with a pool of two threads;
- **`execute_warm`**, **`execute_detected`** (C11.11): the premises of `ExecuteCorrect` at a call of `leanvm_prover_execute` in a state that has the invariant with which the theorem is proved.

**What they do not show.** The states are built, not reached. The library is a model on one thread: the second thread is in the runtime's state and in the pool's memory, and no step of it is shown. That a setup of the pool succeeds is not shown: on this host
`pthread_attr_init` refuses, which its contract allows.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Witness ProverAsm.Witness.ColdLib ProverAsm.Witness.ColdCall ProverAsm.Witness.EntryProve
open ProverAsm.Witness.EntryLoaded (argR wInput)
open ProverX64V3Clmul.DispKit (LibDf Trace stopLabels trace_exists)
open ProverX64V3Clmul.Execute.ExecOnce ProverX64V3Clmul.Shim.ExecuteJoin
open ProverAsm.Statement.Closed (Args Bytes CodeLoaded Inv KeepsOff Library Placement Proper Started inv_step inv_start pinnedImage)
open Frozen.P06 (SeedLinked SeedStacks StartMeets pinnedFns seedLinked_of seedStacks_of_library start_at_prove)

attribute [local instance high] instLabelsOfHost
attribute [local instance high] host2

public section

/-- The place of `SCRATCH` in a thread's block. -/
noncomputable def offT : Nat := PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel

/-! ## Another return address -/

/-- **The input's premises with other bytes in the caller's stack**: the same bytes are mapped, and off the call's stack nothing changes. -/
theorem input_stack {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {d : DataMem} (I : ProveInput b x R) (hs : ∀ p, (d.get? p).isSome = (b.m0.dmem.get? p).isSome)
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
  got := I.got
  live := I.live

/-- **The objects of a legal call are off the bytes that the process keeps.** -/
theorem kept_off {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R M : BitVec 64 → Prop} {tb cell : BitVec 64} {off : Nat} {t : Option ProverX64V3Clmul.Hints.GPowHdr} (I : LegalCall b x R tb cell off M t) {q : BitVec 64}
    (hq : CallByte (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0 q) : ¬ KeptByte b.σ₀ tb M t q := by
  rintro (h | ⟨r, hr, hx⟩)
  · have up : ∀ p, M p ∨ ProverX64V3Clmul.Hints.TableMem t p → sharedMem tb M t p := fun _ h ↦ h.imp_left .inl
    exact I.apart q (h.elim (fun h ↦ .inl (up q h)) fun ⟨c, hc, ⟨p, hp, hi⟩, hx⟩ ↦ .inr ⟨c, hc, ⟨p, up p hp, hi⟩, hx⟩) hq
  · exact (List.mem_append.1 hr).elim (fun hr ↦ ((I.image.held.held r hr).2 q hx).2.2 hq) fun hr ↦ ((I.image.held.cells r hr).2 q hx).2.2 hq

/-- The memory of the state `m` with the bytes `0xFF` at the return address. -/
def retWritten (m : MachineData) : MachineData := { m with dmem := writeBytes m.dmem (rspOf m) (fun _ ↦ 0xFF) 8 }

theorem retWritten_get (m : MachineData) (p : BitVec 64) : (retWritten m).dmem.get? p = if (p - rspOf m).toNat < 8 then some 0xFF else m.dmem.get? p := get?_writeBytes _ _ _ _ _ (by decide)

/-- The call `b` with that return address. -/
def retB (b : ProverX64V3Clmul.Shim.Ctx) : ProverX64V3Clmul.Shim.Ctx := { b with m0 := retWritten b.m0 }

/-- **A legal later call stays legal with another return address**, one that is at no code. `hmap`: the input's bytes are data memory. -/
theorem later_ret {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R M : BitVec 64 → Prop} {tb : BitVec 64} {off : Nat} {t : Option ProverX64V3Clmul.Hints.GPowHdr} (K : KeptState b.σ₀ tb off M t b.m0) (I : ProveInput b x R)
    (hmap : ∀ p, R p → (b.m0.dmem.get? p).isSome) (hk : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hI : LegalCall b x (InMem R b.m0.dmem) tb (tb + addrOf workerIdDtpoffLabel) off M t)
    (hO : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 (InMem R b.m0.dmem) b.buf b.cap b.m0) :
    retOf (retB b).m0 = noCode ∧ ProveInput (retB b) x R ∧ (∃ t', KeptState (retB b).σ₀ tb off M t' (retB b).m0) ∧ ∃ t', LegalCall (retB b) x (InMem R (retB b).m0.dmem) tb (tb + addrOf workerIdDtpoffLabel) off M t' ∧ ExecOnlyAt (retB b).σ₀ tb (ProverX64V3Clmul.Shim.frameSize + (retB b).S) 1 (InMem R (retB b).m0.dmem) (retB b).buf (retB b).cap (retB b).m0 ∧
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
  have C : CallerInput b' x R := ⟨J.input, J.output, J.align, J.df, hr'.1, hr'.2.2.2.1, hr'.2.2.2.2.2, J.areas, J.out, J.buf, J.outWrap, J.got, J.live⟩
  have ck : CallerKeeps b.rt b.σ₀ tb M t b.m0 b'.σ₀ b'.m0 := ⟨⟨⟨rfl, rfl⟩, hr'.2.2.1, fun q hq ↦ same q (kept hq), fun q hq ↦ (K.kept hr.2.2.1 hq).2, fun _ h _ ↦ h, fun _ h ↦ .inl h⟩, J.hole, hr'.2.1, hr'.2.2.1, hr'.2.2.2.2.1⟩
  refine ⟨retOf_word (wordAt_of_digits (BitVec.isLt _) fun i hi ↦ ?_), J, (K.keep hr.2.2.1 hr.2.2.2.2.1 ck).imp fun _ h ↦ h.1, K.laterCalls hI hO hr.2.2.1 hr.2.2.2.2.1 b' x R rfl
    ck hk C
    fun q hq ↦ ⟨kept_off hI (mapped hq), ro (mapped hq)⟩⟩
  have hb : ∀ i < 8, some (0xFF : UInt8) = some (UInt8.ofNat ((BitVec.allOnes 64).toNat / 256 ^ i)) := by decide
  show (retWritten b.m0).dmem.get? (rspOf b.m0 + BitVec.ofNat 64 i) = _
  rw [retWritten_get, ite_eq_left (by bv_omega)]
  exact hb i hi

/-- The later call of the model, with the library's stack as at the first one. -/
noncomputable def warmB [ProverAsm.Runtime.LibcWitness.Two.End] (k : Nat) : ProverX64V3Clmul.Shim.Ctx := { LaterCall.bL k Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt) with rt := wrt (400 + 1312) }
/-! ## The two calls -/

/-- **The linker's placement** of the pinned data on the host. -/
theorem link_two : ImageLink proveImageAll tbP := by
  obtain ⟨_, _, _, _, w2, -⟩ := written_state 0 0 0 0 0
  exact w2.link.of_sub (Image.sub_add_left proveImageAll execOnly)

/-- **A call from the state between two calls**, with its return address at no code: what the premises of the rows at an entry take from the state. -/
structure TwoCall (b : ProverX64V3Clmul.Shim.Ctx) (R M : BitVec 64 → Prop) (t : Option ProverX64V3Clmul.Hints.GPowHdr) : Prop where
  rt : b.rt = wrt (400 + 1312)
  stack : b.S = 130160
  code : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k
  state : KeptState b.σ₀ tbP offT M t b.m0
  input : ProveInput b wInput R
  mapped : ∀ p, R p → (b.m0.dmem.get? p).isSome
  legal : LegalCall b wInput (InMem R b.m0.dmem) tbP (tbP + addrOf workerIdDtpoffLabel) offT M t
  objects : ExecOnlyAt b.σ₀ tbP (ProverX64V3Clmul.Shim.frameSize + b.S) 1 (InMem R b.m0.dmem) b.buf b.cap b.m0
  ret : retOf b.m0 = noCode
  out : b.buf = 0 ∧ b.cap = 0
  base : b.m0.fsBase = Host.tp

/-- `TABLE` whose `Once` word is the image's is not built. -/
theorem table_none {σ : RtState} {d : DataMem} {t : Option ProverX64V3Clmul.Hints.GPowHdr} (h : ProverX64V3Clmul.Hints.DlogTableAt σ d t)
    (h0 : ProverAsm.Runtime.WordAt d (addrOf ProverX64V3Clmul.Hints.tableLabel + BitVec.ofNat 64 ProverX64V3Clmul.Hints.onceOff) 4 3) : t = none := by
  cases t with
  | none => rfl
  | some _ => exact absurd (h.2.2.2.2.1.2.symm.trans h0.2) (by decide)

/-- The later call, with a ready pool of two threads. -/
theorem warm_call_at [ProverAsm.Runtime.LibcWitness.Two.End] : ∃ b R M, TwoCall b R M none ∧ ¬ PoolUninit b.m0.dmem ∧ TopologyAt 2 b.m0.dmem ∧ b.σ₀.tls 1 ≠ 0 ∧ b.σ₀ = LaterCall.σL ∧
    ∀ q : BitVec 64, q.toNat < 0x40000008 → b.m0.dmem.get? q = (LaterCall.dL Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)).get? q := by
  obtain ⟨k0, hk⟩ := prove2
  have hX : LaterCall.InWindows := fun l hl ↦ windows2 l hl
  obtain ⟨K, hTop, hU, h1, -, -, hIn, -, hI, hO, -, -⟩ := LaterCall.premisesL hostFacts2 ColdFill.threads2 hX hk
  have hmap : ∀ p, LaterCall.inputR p → ((LaterCall.bL k0 Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)).m0.dmem.get? p).isSome := fun p hp ↦ LaterCall.dL_some (by
    unfold LaterCall.inputR at hp
    omega)
  obtain ⟨hret, J, ⟨_, K2⟩, t', hI2, hO2, -⟩ := later_ret (b := warmB k0) K { hIn with rt := hIn.rt } hmap hk { hI with hyp := { hI.hyp with rt := hI.hyp.rt } } hO
  have far : ∀ l ∈ LaterCall.windowLabels, ∀ i < 1024, (retWritten (LaterCall.mL Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt))).dmem.get? (addrOf l + BitVec.ofNat 64 i) = (LaterCall.mL Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)).dmem.get? (addrOf l + BitVec.ofNat 64 i) := fun l hm i hi ↦ (retWritten_get _ _).trans (ite_eq_right fun hw ↦ by
    have e := hX l hm
    have h1 := LaterCall.few_windows
    have h2 := List.idxOf_lt_length_of_mem hm
    have h3 : rspOf (LaterCall.mL Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)) = 0x40000008#64 := rfl
    unfold ImageWindows.idxAddr at e
    rw [e, h3] at hw
    bv_omega)
  have tab : ProverAsm.Runtime.WordAt (retWritten (LaterCall.mL Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt))).dmem (addrOf ProverX64V3Clmul.Hints.tableLabel + BitVec.ofNat 64 ProverX64V3Clmul.Hints.onceOff) 4 3 :=
    (id K.table).2.2.2.2.of_agree fun i hi ↦ by
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact far ProverX64V3Clmul.Hints.tableLabel (by decide +kernel) _ (by unfold ProverX64V3Clmul.Hints.onceOff; omega)
  obtain rfl := table_none hI2.ready.table tab
  refine ⟨retB (warmB k0), LaterCall.inputR, _, ⟨rfl, rfl, hk, { K2 with table := hI2.ready.table, tableApart := hI2.ready.tableApart }, J, fun p hp ↦ ?_, hI2, hO2, hret, ⟨rfl, rfl⟩, rfl⟩, fun hu ↦ hU (hu.of_agree fun i hi ↦ ?_),
    ProverX64V3Clmul.Runtime.TopologyAt.of_agree hTop fun i hi ↦ far topologyLabel (by decide +kernel) i (Nat.lt_of_lt_of_le hi (by decide)), h1, rfl, fun q hq ↦ ?_⟩
  · show ((retWritten _).dmem.get? p).isSome
    rw [retWritten_get]
    split
    · rfl
    · exact hmap p hp
  · have hf := far poolLabel (by decide +kernel) (8 + i) (by omega)
    rw [← ProverAsm.Runtime.add_ofNat_add] at hf
    exact hf.symm
  · refine (retWritten_get _ q).trans (ite_eq_right fun h ↦ ?_)
    have h3 : rspOf (LaterCall.mL Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)) = 0x40000008#64 := rfl
    have h : (q - rspOf (LaterCall.mL Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt))).toNat < 8 := h
    rw [h3] at h
    bv_omega

/-- `warm_call_at`, without the memory. -/
theorem warm_call : ∃ b R M, TwoCall b R M none ∧ ¬ PoolUninit b.m0.dmem ∧ TopologyAt 2 b.m0.dmem ∧ b.σ₀.tls 1 ≠ 0 := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨b, R, M, h, h1, h2, h3, -⟩ := warm_call_at
  exact ⟨b, R, M, h, h1, h2, h3⟩

private theorem only_sub : execOnly.Sub pinnedImage where
  tables _ h := List.mem_append_right _ h
  parts _ h := List.mem_append_right _ h
  aligns _ h := List.mem_append_right _ h
  slots _ h := List.mem_append_right _ h
  jumps _ h := List.mem_append_right _ h
  reads _ h := List.mem_append_right _ h
  got _ h := List.mem_append_right _ h
  weak _ h := List.mem_append_right _ h
  tls _ h := List.mem_append_right _ h
  statics _ h := List.mem_append_right _ h
  onces _ h := List.mem_append_right _ h
  locals _ h := List.mem_append_right _ h
  groups _ h := List.mem_append_right _ h

/-- The call that finds no pool, and two processors counted. -/
theorem detected_call : ∃ b R M t, TwoCall b R M t ∧ PoolUninit b.m0.dmem ∧ TopologyAt 2 b.m0.dmem := by
  obtain ⟨k0, hk⟩ := prove2
  obtain ⟨_, _, B, Sw, -, hB, hSw, -, hR, -⟩ := cold_holds (Sl := 400) (lib := 0) (by omega) offT
  have hX : LaterCall.InWindows := fun l hl ↦ windows2 l hl
  obtain ⟨hI0, hO0, hM0⟩ := premisesF (B := B) hostFacts2 hX hk
  obtain ⟨σ, m0, m, ⟨_, _, _, _, _⟩, w2, w4, w5, w6, hret, w8, ax, aR, ab, ac, hm, e4, e5⟩ := written_state 0 0 0 0 0
  dsimp only at ax aR ab ac e4 e5
  subst ax aR ab ac e4 e5
  obtain ⟨hr, M', t', hk', hK⟩ := inv_step (inv_start w2 w4) w5
  have topo_reg : (addrOf topologyLabel, 24) ∈ imageRegions pinnedImage tbP := List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨(topologyLabel, 24), by decide +kernel, rfl⟩))
  have hc : ProverAsm.Runtime.WordAt m.dmem (addrOf topologyLabel + BitVec.ofNat 64 16) 4 3 :=
    (w4.fresh.once (topologyLabel, 16) (by decide +kernel)).of_agree fun i hi ↦ w5.quiet.same _ (.inl ⟨_, topo_reg, by
      show InRange (addrOf topologyLabel) 24 _
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact ProverAsm.Runtime.inRange_add (by omega)⟩)
  have hx : ∀ r ∈ execOnly.readOnly, ∀ q, InRange r.1 r.2 q → ¬ InRange (addrOf topologyLabel) 24 q := fun r h q hq ↦
    w2.link.link.off r (only_sub.fixed (List.mem_append_left _ h)) _ (List.mem_map.2 ⟨(topologyLabel, 24), by decide +kernel, rfl⟩) q hq
  obtain ⟨K, hr2, hU⟩ := hk'.detected hr (w2.link.of_sub (Image.sub_add_left proveImageAll execOnly)) hx hc
  let b : ProverX64V3Clmul.Shim.Ctx := { bF k0 (400 + 1312) Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt) with m0 := m }
  have offT' : ∀ {q}, CallByte (ProverX64V3Clmul.Shim.frameSize + 130160) 8 argR 0#64 0 m q → ¬ InRange (addrOf topologyLabel) 24 q := fun hq ht ↦ (w6.own _ hq).2 (.inl ⟨_, topo_reg, ht⟩)
  have same : ∀ {q}, CallByte (ProverX64V3Clmul.Shim.frameSize + 130160) 8 argR 0#64 0 m q → (detect m).dmem.get? q = m.dmem.get? q := fun hq ↦ detect_same m _ (offT' hq)
  have got : ∀ {q}, CallByte (ProverX64V3Clmul.Shim.frameSize + 130160) 8 argR 0#64 0 m q → GotApart q 1 := fun hq ↦ Classical.not_not.1 fun hn ↦ (w6.own _ hq).2 (.inr hn)
  have C : CallerInput { b with m0 := detect m } wInput argR := {
    input := ProverX64V3Clmul.Shim.InputAt.congr w6.input fun p hp ↦ same (.inl hp)
    output := ProverX64V3Clmul.Shim.OutputAt.congr w6.output (fun p hp ↦ detect_kept m p hp) fun i hi ↦ same (.inr (.inl (ProverAsm.Runtime.inRange_add (by omega))))
    align := w6.align
    df := w6.flag
    stack := ⟨w6.stack.1, w6.stack.2.1, fun i hi ↦ detect_kept m _ (w6.stack.2.2 i hi)⟩
    stackOwn := fun q hq ↦ (w6.own q (.inr (.inr (.inr hq)))).1
    stackGot := fun l hl i hi hs ↦ got (.inr (.inr (.inr hs))) l hl i hi (by unfold InRange; simp)
    areas := fun q hq ↦ ⟨(w6.apart.1 q hq).1, (w6.apart.1 q hq).2.1, (w6.apart.1 q hq).2.2, (w6.own q (.inl hq)).1⟩
    out := fun q hq ↦ ⟨(w6.apart.2.1 q hq).1, (w6.apart.2.1 q hq).2, (w6.own q (.inr (.inl hq))).1⟩
    buf := fun q hq ↦ ⟨w6.apart.2.2 q hq, (w6.own q (.inr (.inr (.inl hq)))).1⟩
    outWrap := w6.wrap
    got := fun q hq ↦ got (hq.elim .inl fun hq ↦ hq.elim (fun hq ↦ .inr (.inl hq)) fun hq ↦ .inr (.inr (.inl hq)))
    live := fun _ h ↦ nomatch h }
  obtain ⟨t'', hI, hO, -⟩ := K.laterCalls (b := bF k0 B Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)) hI0 hO0 hr2.2.1 hr2.2.2 { b with m0 := detect m } wInput argR (congrArg wrt hB.symm)
    (K.here (hB ▸ hr2)) hk C fun q hq ↦ ⟨fun hx ↦ (w6.own q hq).2 (hK q (.inl hx)), fun hx ↦ (w6.own q hq).2 (hK q (.inr (.inl hx)))⟩
  refine ⟨{ b with m0 := detect m }, argR, M', t'', ⟨rfl, rfl, hk, { K with table := hI.ready.table, tableApart := hI.ready.tableApart }, C.toProve hr2 K.hole, fun p hp ↦ ?_, hI, hO, ?_, ⟨rfl, rfl⟩, w6.thread⟩, hU w8, detect_topology m⟩
  · refine detect_kept m p ?_
    rw [hm]
    show ((wrote (FirstCall.dX _ _) 0 0).get? p).isSome
    unfold argR at hp
    rw [wrote_some, FirstCall.dX_get, ite_eq_left (by omega)]
    rfl
  · refine (ProverX64V3Clmul.Runtime.retOf_congr (m := m) (m' := detect m) rfl fun i hi ↦ same (.inr (.inr (.inr ?_)))).trans hret
    have h1 := w6.stack.1
    have h2 := w6.stack.2.1
    have e : rspOf m + BitVec.ofNat 64 i = rspOf m - BitVec.ofNat 64 (ProverX64V3Clmul.Shim.frameSize + 130160) + BitVec.ofNat 64 (ProverX64V3Clmul.Shim.frameSize + 130160 + i) := by bv_omega
    exact e ▸ ProverAsm.Runtime.inRange_add (by omega)

/-! ## The premises at the entries -/

section
variable {b : ProverX64V3Clmul.Shim.Ctx} {R M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr}

/-- **All premises at Prove's entry**, on an execution from there. -/
theorem TwoCall.entry (h : TwoCall b R M t) : ∃ Sw S Sc ke kp k ks kw T, EntryPremises b wInput (InMem R b.m0.dmem) M tbP offT Sw S Sc ke kp k ks kw t T bumpW seenE := by
  obtain ⟨b0, _, _, Sw, S, Sc, ke, kp, k, ks, kw, _, h0, -, -, k0, rfl⟩ := cold_entry (Sl := 400) (by decide)
  obtain ⟨T, hT, hT0⟩ := trace_exists (fun _ h ↦ False.elim h) ⟨b.m0, Host.addrOf b.k⟩
  have hl := h0.library
  have hg := h0.getenv
  have hs := h0.claimStack
  refine ⟨Sw, S, Sc, ke, kp, k, ks, kw, T, { h0 with
    prove := h.code
    objects := h.objects
    library := ?_
    getenv := ?_
    claimStack := ?_
    legal := h.legal
    kept := h.state.mem_off
    trace := hT
    base := by rw [hT0]; exact h.base
    entry := hT0
    random := ?_
    mask := pathMask_of_legal h.legal }⟩
  · rw [h.rt, h.stack]
    exact hl
  · rw [h.rt]
    exact hg
  · rw [h.rt]
    exact hs
  · rw [h.rt]
    exact (hrkCalls_of_lib dfKept2 entropy2 libc_in _ _).on hT (by rw [hT0]; exact h.base)

/-- **P.06, the clause on `start`**: the execution from the entry comes to the call of `start`, with the premises of this clause, where `TOPOLOGY` and `POOL` are as at the entry. -/
theorem TwoCall.seed_start (h : TwoCall b R M t) : ∃ (Sw : Nat) (T : Nat → MachineState) (i : Nat),
    (RuntimeContracts b.rt b.rt.budget Sw tbP (tbP + addrOf workerIdDtpoffLabel) offT ∧ GetenvDbgProfSpec b.rt b.rt.budget ∧ SeedLinked pinnedFns ∧ LibDf b.rt b.rt.budget tbP offT ∧ SeedStacks b.S b.rt.budget Sw) ∧
      StartMeets b.rt b.S b.rt.budget tbP wInput seenE bumpW T i ∧ ∀ l ∈ [(topologyLabel, 24), (poolLabel, 16)], ∀ q, InRange (addrOf l.1) l.2 q → (T i).data.dmem.get? q = b.m0.dmem.get? q := by
  obtain ⟨Sw, S, Sc, ke, kp, k, ks, kw, T, E⟩ := h.entry
  have I := E.legal
  obtain ⟨hst, -⟩ := seedStacks_of_library E.library E.claimStack E.workerStack E.callerStack
  obtain ⟨i, -, m, hi, hat, hpre, -⟩ := (ProverAsm.Contract.Prove.to_start (PR := ProverAsm.Model.End.Repr.shimRepr) I.hyp I.image E.prove E.link.path I.hole I.ready.random I.live fun q hq hx ↦
    I.apart q (.inl (.inl (.inl (I.ready.tablesMem q hq)))) (.inr (.inl hx))).along_trace E.trace E.base E.entry
  obtain ⟨kt, hkt⟩ : ∃ k, Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code k :=
    E.list (_, _) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 9) (a := ProverAsm.Statement.X64.proveFns) rfl, List.mem_of_getElem? (i := 8) rfl⟩)
  refine ⟨Sw, T, i, ⟨E.library.contracts, E.getenv, seedLinked_of E.list E.more E.tables, E.library.df, hst⟩, ⟨⟨kt, hkt, by rw [hi]; exact hkt.label (j := 0) rfl⟩, E.trace, E.base, E.random,
    ⟨b.σ₀, _, b.buf, b.cap, I.ready.toReadyState.poolSt.elim fun _ h ↦ h.1.tls, by rw [hi]; exact Frozen.P06.startPre_fixed hpre⟩, by
      rw [hi]; exact ProverX64V3Clmul.Shim.StartK.pathMask_start I.image (ProverX64V3Clmul.Shim.StartK.pathMaskImage_iff.2 E.mask) hat⟩, fun l hl q hq ↦ ?_⟩
  rw [hi]
  refine hat.same q fun hx ↦ ?_
  have hm : l ∈ proveImageAll.statics := (by decide +kernel : ∀ l ∈ [(topologyLabel, 24), (poolLabel, 16)], l ∈ proveImageAll.statics) l hl
  exact ((I.image.held.held (addrOf l.1, l.2) (List.mem_append_right _ (List.mem_map.2 ⟨l, hm, rfl⟩))).2 q hq).2.2 (.inr (.inr (.inr (ProverAsm.Contract.Prove.stack_call.mp hx))))

/-- A byte of the call's objects is data memory. -/
private theorem TwoCall.objs (h : TwoCall b R M t) {q : BitVec 64} (hq : CallByte (ProverX64V3Clmul.Shim.frameSize + b.S) 8 R b.buf b.cap b.m0 q) :
    CallByte (ProverX64V3Clmul.Shim.frameSize + b.S) 1 (InMem R b.m0.dmem) b.buf b.cap b.m0 q := by
  rcases hq with hq | hq | hq | hq
  · exact .inl ⟨hq, h.mapped q hq⟩
  · exact .inr (.inl hq)
  · rw [h.out.2] at hq
    exact absurd hq (Nat.not_lt_zero _)
  · exact .inr (.inr (.inr hq))

/-- **C11.11: the premises of `ExecuteCorrect` on the data** at a call of `leanvm_prover_execute` from the same state, which has the invariant `Inv`. That invariant is the `Ready` with which the text is proved (`executeCorrect_of`): the state at a process's start has it, and the
caller's own steps keep it. -/
theorem TwoCall.executeAt (h : TwoCall b R M t) : ∃ (K : BitVec 64 → Prop) (a : Args), Placement thrE ∧ Inv thrE b.σ₀ K b.m0 ∧ Proper thrE K b.σ₀ a b.m0 ∧ ∃ ex, a.x.execution = .ok ex := by
  obtain ⟨σ, m0, m, a, c2, -, -, c4, -, -, ex, -, -, -, -, -, en⟩ := written_state 0 0 0 0 0
  have J := h.input
  have hr := J.rt
  have rng : ∀ q, ¬ InRange b.buf (8 * b.cap) q := fun q hq ↦ by
    rw [h.out.2] at hq
    exact absurd hq (Nat.not_lt_zero _)
  have room := c4.room
  rw [en] at room
  have got : ∀ {q}, CallByte (ProverX64V3Clmul.Shim.frameSize + b.S) 8 R b.buf b.cap b.m0 q → GotApart q 1 := fun hq ↦ by
    rcases hq with hq | hq | hq | hq
    · exact J.got _ (.inl hq)
    · exact J.got _ (.inr (.inl hq))
    · exact absurd hq (rng _)
    · exact fun l hl i hi hx ↦ hr.2.2.2.2.2 l hl i hi (by
        rw [ProverAsm.Runtime.BarFix.one hx] at *
        exact hq)
  refine ⟨Bytes tbP b.σ₀ M t, ⟨wInput, R, b.buf, b.cap, ProverX64V3Clmul.Shim.frameSize + b.S⟩, c2, ⟨?_, M, t, ?_, ?_⟩, {
    valid := CallInput.valid_input
    hints := (by decide +kernel : ProverAsm.Model.Segments.eventsFit wInput.adv = true)
    input := J.input
    output := ⟨J.output.1, J.output.2.1, J.output.2.2.1, J.output.2.2.2.1, fun hc ↦ absurd h.out.2 hc⟩
    width := by
      show b.cap < 2 ^ 32
      rw [h.out.2]
      decide
    wrap := J.outWrap
    align := J.align
    flag := J.df
    thread := h.base
    back := fun h ↦ h
    outside := fun f _ k _ i _ ↦ by
      rw [h.ret]
      exact noCode_ne _
    stack := hr.1
    room := by
      rw [h.stack]
      exact room
    apart := ⟨fun q hq ↦ ⟨(J.areas q hq).1, rng q, (J.areas q hq).2.2.1⟩, fun q hq ↦ ⟨rng q, (J.out q hq).2.1⟩, fun q hq ↦ absurd hq (rng q)⟩
    own := fun q hq ↦ by
      refine ⟨?_, fun hK ↦ ?_⟩
      · rcases hq with hq | hq | hq | hq
        · exact (J.areas q hq).2.2.2
        · exact (J.out q hq).2.2
        · exact absurd hq (rng q)
        · exact hr.2.2.2.1 q hq
      · rcases hK with hK | ⟨r, hr', hx⟩ | hK
        · exact kept_off h.legal (h.objs hq) hK
        · exact ((h.objects.held r hr').2 q hx).2.2 (h.objs hq)
        · exact hK (got hq)
    heap := fun c hc ↦ ?_ }, CallInput.executes⟩
  · show RtAt (wrt (400 + 1312)) _ _
    rw [← h.rt]
    exact ⟨hr.2.1, hr.2.2.1, hr.2.2.2.2.1⟩
  · exact h.state
  · exact fun _ h ↦ h
  · have hl := J.live c hc
    have e : b.base - BitVec.ofNat 64 b.S = rspOf b.m0 - BitVec.ofNat 64 (ProverX64V3Clmul.Shim.frameSize + b.S) := by
      rw [h.stack]
      show rspOf b.m0 - _ - _ = _
      unfold ProverX64V3Clmul.Shim.frameSize
      bv_omega
    rw [e, show b.S + ProverX64V3Clmul.Shim.frameSize + 8 = ProverX64V3Clmul.Shim.frameSize + b.S + 8 by omega] at hl
    exact hl

/-- **The same call beside the library**: on the host with a C library beside the program all premises of `ExecuteCorrect` hold together at this call, on one execution; and no other label of the program is at a stop entry. -/
theorem TwoCall.execute (h : TwoCall b R M t) : ∃ (K : BitVec 64 → Prop) (a : Args) (r : Nat → MachineState), (letI : Host := hostE; LabelsAlone stopLabels ∧ CodeLoaded ∧ Placement thrE ∧ Library thrE ∧ Inv thrE b.σ₀ K b.m0 ∧ Proper thrE K b.σ₀ a b.m0 ∧
    Trace r ∧ r 0 = ⟨b.m0, Kraken.label! ProverAsm.Statement.executeLabel⟩ ∧ KeepsOff thrE (retOf b.m0) r bumpW) ∧ ∃ ex, a.x.execution = .ok ex := by
  obtain ⟨K, a, h1, h2, h3, h4⟩ := h.executeAt
  have hr : 2 ^ 31 ≤ (retOf b.m0).toBitVec.toNat := by rw [h.ret]; exact noCode_high
  obtain ⟨r, hT, hT0⟩ := traceG (tb := tbP) (B := 400 + 1312) ⟨b.m0, @Kraken.Labels.label! (@instLabelsOfHost hostE) ProverAsm.Statement.executeLabel⟩
  refine ⟨K, a, r, ⟨aloneM, loadedM, ?_, library_E, ?_, proper_M h3 hr, hT, hT0, keepsOffM library_E hr hT⟩, h4⟩
  · rw [ProverAsm.Statement.Closed.Placement.hostSame _ _ sameM]; exact h1
  · rw [ProverAsm.Statement.Closed.Inv.hostSame _ _ sameM]; exact h2

end

/-- **P.09, P.10 and the rows at Prove's entry, a call with a ready pool of two threads**: all premises on the code, the library and the state hold together. -/
theorem warm_entry : ∃ b R M Sw S Sc ke kp k ks kw T, EntryPremises b wInput R M tbP offT Sw S Sc ke kp k ks kw none T bumpW seenE ∧ ¬ PoolUninit b.m0.dmem ∧ TopologyAt 2 b.m0.dmem ∧ b.σ₀.tls 1 ≠ 0 := by
  obtain ⟨b, R, M, h, h1, h2, h3⟩ := warm_call
  obtain ⟨Sw, S, Sc, ke, kp, k, ks, kw, T, E⟩ := h.entry
  exact ⟨b, _, M, Sw, S, Sc, ke, kp, k, ks, kw, T, E, h1, h2, h3⟩

/-- **The same at a call that finds no pool and two processors counted.** -/
theorem detected_entry : ∃ b R M Sw S Sc ke kp k ks kw t T, EntryPremises b wInput R M tbP offT Sw S Sc ke kp k ks kw t T bumpW seenE ∧ PoolUninit b.m0.dmem ∧ TopologyAt 2 b.m0.dmem := by
  obtain ⟨b, R, M, t, h, h1, h2⟩ := detected_call
  obtain ⟨Sw, S, Sc, ke, kp, k, ks, kw, T, E⟩ := h.entry
  exact ⟨b, _, M, Sw, S, Sc, ke, kp, k, ks, kw, t, T, E, h1, h2⟩

private theorem topo_kept {d d' : DataMem} (h : ∀ l ∈ [(topologyLabel, 24), (poolLabel, 16)], ∀ q, InRange (addrOf l.1) l.2 q → d'.get? q = d.get? q) :
    (TopologyAt 2 d → TopologyAt 2 d') ∧ (PoolUninit d ↔ PoolUninit d') := by
  have hp : ∀ i < 4, d'.get? (addrOf poolLabel + 8#64 + BitVec.ofNat 64 i) = d.get? (addrOf poolLabel + 8#64 + BitVec.ofNat 64 i) := fun i hi ↦ h (poolLabel, 16) (by simp) _ (by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ProverAsm.Runtime.add_ofNat_add]
    exact ProverAsm.Runtime.inRange_add (by omega))
  exact ⟨fun ht ↦ ProverX64V3Clmul.Runtime.TopologyAt.of_agree ht fun i hi ↦ h (topologyLabel, 24) (by simp) _ (ProverAsm.Runtime.inRange_add (Nat.lt_of_lt_of_le hi (by decide))),
    fun hu ↦ hu.of_agree hp, fun hu ↦ hu.of_agree fun i hi ↦ (hp i hi).symm⟩

/-- **P.06, the clause on `start`, with a ready pool of two threads.** -/
theorem seed_start_warm : ∃ (rt : Runtime) (Sb L Sw : Nat) (T : Nat → MachineState) (i : Nat),
    (RuntimeContracts rt L Sw tbP (tbP + addrOf workerIdDtpoffLabel) offT ∧ GetenvDbgProfSpec rt L ∧ SeedLinked pinnedFns ∧ LibDf rt L tbP offT ∧ SeedStacks Sb L Sw) ∧
      StartMeets rt Sb L tbP wInput seenE bumpW T i ∧ TopologyAt 2 (T i).data.dmem ∧ ¬ PoolUninit (T i).data.dmem := by
  obtain ⟨b, R, M, h, h1, h2, -⟩ := warm_call
  obtain ⟨Sw, T, i, g1, g2, g3⟩ := h.seed_start
  exact ⟨b.rt, b.S, _, Sw, T, i, g1, g2, (topo_kept g3).1 h2, fun hu ↦ h1 ((topo_kept g3).2.2 hu)⟩

/-- **P.06, the clause on `start`, with no pool and two processors counted.** -/
theorem seed_start_detected : ∃ (rt : Runtime) (Sb L Sw : Nat) (T : Nat → MachineState) (i : Nat),
    (RuntimeContracts rt L Sw tbP (tbP + addrOf workerIdDtpoffLabel) offT ∧ GetenvDbgProfSpec rt L ∧ SeedLinked pinnedFns ∧ LibDf rt L tbP offT ∧ SeedStacks Sb L Sw) ∧
      StartMeets rt Sb L tbP wInput seenE bumpW T i ∧ TopologyAt 2 (T i).data.dmem ∧ PoolUninit (T i).data.dmem := by
  obtain ⟨b, R, M, t, h, h1, h2⟩ := detected_call
  obtain ⟨Sw, T, i, g1, g2, g3⟩ := h.seed_start
  exact ⟨b.rt, b.S, _, Sw, T, i, g1, g2, (topo_kept g3).1 h2, (topo_kept g3).2.1 h1⟩

/-- **C12.19, the next call**: all premises of `nextWarmEntryAfterLate` hold together, for the call `b` and the same call once more, where the caller did nothing between the two. The state `b.m0` has a pool of two threads. -/
theorem next_call_two : ∃ (b : ProverX64V3Clmul.Shim.Ctx) (R M : BitVec 64 → Prop),
    (LegalCall b wInput (InMem R b.m0.dmem) tbP (tbP + addrOf workerIdDtpoffLabel) offT M none ∧ ExecOnlyAt b.σ₀ tbP (ProverX64V3Clmul.Shim.frameSize + b.S) 1 (InMem R b.m0.dmem) b.buf b.cap b.m0 ∧
      KeptState b.σ₀ tbP offT M none b.m0 ∧ RtAt b.rt b.σ₀ b.m0.dmem ∧ Between b.rt tbP offT M b.σ₀ b.m0 b.σ₀ b.m0 ∧ Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k ∧ CallerInput b wInput R ∧
      ∀ t', KeptState b.σ₀ tbP offT M t' b.m0 → ∀ q, CallByte (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0 q → ¬ KeptByte b.σ₀ tbP M t' q ∧ ¬ ProverAsm.Statement.Commit.X64.InRegions execOnly.readOnly q) ∧
      ¬ PoolUninit b.m0.dmem ∧ TopologyAt 2 b.m0.dmem ∧ b.σ₀.tls 1 ≠ 0 := by
  obtain ⟨b, R, M, h, h1, h2, h3⟩ := warm_call
  have J := h.input
  have hr := J.rt
  have mem : ∀ {q}, CallByte (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0 q → CallByte (ProverX64V3Clmul.Shim.frameSize + b.S) 1 (InMem R b.m0.dmem) b.buf b.cap b.m0 q := fun hq ↦ hq.imp_left fun hq ↦ ⟨hq, h.mapped _ hq⟩
  refine ⟨b, R, M, ⟨h.legal, h.objects, h.state, ⟨hr.2.1, hr.2.2.1, hr.2.2.2.2.1⟩, .refl, h.code,
    ⟨J.input, J.output, J.align, J.df, hr.1, hr.2.2.2.1, hr.2.2.2.2.2, J.areas, J.out, J.buf, J.outWrap, J.got, J.live⟩, fun t' K q hq ↦ ?_⟩, h1, h2, h3⟩
  obtain rfl := table_none K.table (id h.state.table).2.2.2.2
  exact ⟨kept_off h.legal (mem hq), fun ⟨r, hr', hx⟩ ↦ ((h.objects.held r hr').2 q hx).2.2 (mem hq)⟩

/-- **C11.11 at a call with a ready pool of two threads**, on the host with a C library beside the program: all premises of `ExecuteCorrect` hold together, and `LabelsAlone stopLabels` beside them. -/
theorem execute_warm : ∃ (σ : RtState) (K : BitVec 64 → Prop) (m : MachineData) (a : Args) (r : Nat → MachineState), (letI : Host := hostE; LabelsAlone stopLabels ∧ CodeLoaded ∧ Placement thrE ∧ Library thrE ∧ Inv thrE σ K m ∧ Proper thrE K σ a m ∧ Trace r ∧
      r 0 = ⟨m, Kraken.label! ProverAsm.Statement.executeLabel⟩ ∧ KeepsOff thrE (retOf m) r bumpW ∧ ¬ PoolUninit m.dmem ∧ TopologyAt 2 m.dmem) ∧ (∃ ex, a.x.execution = .ok ex) ∧ σ.tls 1 ≠ 0 := by
  obtain ⟨b, R, M, h, h1, h2, h3⟩ := warm_call
  obtain ⟨K, a, r, ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩, g⟩ := h.execute
  refine ⟨b.σ₀, K, b.m0, a, r, ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, ?_, ?_⟩, g, h3⟩ <;> rw [labelsM]
  exacts [h1, h2]

/-- **C11.11 at a call that finds no pool and two processors counted**, on the same host. -/
theorem execute_detected : ∃ (σ : RtState) (K : BitVec 64 → Prop) (m : MachineData) (a : Args) (r : Nat → MachineState), (letI : Host := hostE; LabelsAlone stopLabels ∧ CodeLoaded ∧ Placement thrE ∧ Library thrE ∧ Inv thrE σ K m ∧ Proper thrE K σ a m ∧ Trace r ∧
      r 0 = ⟨m, Kraken.label! ProverAsm.Statement.executeLabel⟩ ∧ KeepsOff thrE (retOf m) r bumpW ∧ PoolUninit m.dmem ∧ TopologyAt 2 m.dmem) ∧ ∃ ex, a.x.execution = .ok ex := by
  obtain ⟨b, R, M, t, h, h1, h2⟩ := detected_call
  obtain ⟨K, a, r, ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩, g⟩ := h.execute
  refine ⟨b.σ₀, K, b.m0, a, r, ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, ?_, ?_⟩, g⟩ <;> rw [labelsM]
  exacts [h1, h2]

end

#guard_axioms warm_entry
#guard_axioms detected_entry
#guard_axioms seed_start_warm
#guard_axioms seed_start_detected
#guard_axioms next_call_two
#guard_axioms execute_warm
#guard_axioms execute_detected

end ProverX64V3Clmul.Runtime.Witness.Joint
