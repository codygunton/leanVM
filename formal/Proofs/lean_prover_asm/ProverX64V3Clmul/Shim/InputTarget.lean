import ProverAsm.Model.Shim.Main
import ProverAsm.Witness.ColdRandom
import ProverX64V3Clmul.Execute.Frozen.P06.ExecutionSeedTarget
import ProverX64V3Clmul.Execute.Frozen.P06.SeedAtProve
import ProverAsm.Heavy

/-!
# C11.01 and C11.02: the input's records, and their decoder

- **`AdmitInput`** (C11.01), **`admitInput`**: which records spell a valid input.
- **`DecodeMappedRecords`** (C11.02, the decoder), **`decodeMappedRecords`**: `start` on records that spell an input.

**Not said.** Records that spell no input: what the code does with them is not proved (`formal/LIMITATIONS.md`). That the exporter of a guest writes such records: no Lean program stands for it.

The examples at the end: an input whose records meet the premises of `AdmitInput`, and one execution of the prover that meets all premises of `DecodeMappedRecords`.
-/

namespace Deployment.C11.Target

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Statement ProverAsm.Runtime
open ProverAsm.Model
open ProverX64V3Clmul.DispKit (LibDf)

/-! ## C11.01 -/

/-- `count` rows of `width` words are in memory at `ptr`, one after the other. -/
def wordArrayAt (R : BitVec 64 → Prop) (d : DataMem) (ptr count width : Nat)
    (rows : List (List Nat)) : Prop :=
  rows.length = count ∧ (∀ r ∈ rows, r.length = width) ∧
    (count ≠ 0 → ptr ≠ 0 ∧ ptr % 8 = 0 ∧
      WordsAt R d (BitVec.ofNat 64 ptr) rows.flatten)

/-- **The records of the header `h` and its contents `c` are in memory at `ptr`**, as the C structs lay them out. Each record is readable in `R`; it may spell no input. An area of length zero may have any pointer. -/
def RawAt (R : BitVec 64 → Prop) (m : MachineData) (ptr : BitVec 64)
    (h : Shim.Header) (c : Shim.Contents) : Prop :=
  ptr ≠ 0 ∧ ptr.toNat % 8 = 0 ∧ h.publicInput.length = 6 ∧
  WordsAt R m.dmem ptr
    ([h.instructions, h.instructionCount, h.hints, h.hintCount, h.armSizes, h.armSizeCount,
      h.nameBytes, h.nameByteCount, h.nameLengths, h.nameCount, h.streams, h.streamCount,
      h.entries, h.entryCount, h.values, h.valueCount, h.mainFrame] ++ h.publicInput ++ [h.logInvRate]) ∧
  wordArrayAt R m.dmem h.instructions h.instructionCount 12 c.instructions ∧
  wordArrayAt R m.dmem h.hints h.hintCount 11 c.hints ∧
  wordArrayAt R m.dmem h.armSizes h.armSizeCount 1 (c.armSizes.map (fun a ↦ [a])) ∧
  c.nameBytes.length = h.nameByteCount ∧
  (h.nameByteCount ≠ 0 → h.nameBytes ≠ 0 ∧ h.nameBytes + h.nameByteCount ≤ 2 ^ 64 ∧
    BytesIn R m.dmem (BitVec.ofNat 64 h.nameBytes) c.nameBytes) ∧
  wordArrayAt R m.dmem h.nameLengths h.nameCount 1 (c.nameLengths.map (fun a ↦ [a])) ∧
  wordArrayAt R m.dmem h.streams h.streamCount 2 (c.streams.map (fun a ↦ [a.1, a.2])) ∧
  wordArrayAt R m.dmem h.entries h.entryCount 1 (c.entries.map (fun a ↦ [a])) ∧
  wordArrayAt R m.dmem h.values h.valueCount 3 c.values

/-- **C11.01: the records that the prover takes as an input.** Two parts.

- Records that spell an input `x`, with the facts that the exporter owes, make `x` a valid input (`ValidInput`). These facts are: fewer than `2 ^ 30` instructions, each of which decodes; no empty list of hints, and each hint of a shape that the compiler makes; each
  hint at a place inside the program; no name two times, neither in the table of names nor among the streams.
- Records in memory (`RawAt`) whose numbers fit their words are an input in memory (`InputAt`), as the entry's statement asks.

The rate is not one of the facts: the prover itself refuses an invalid one. -/
def AdmitInput : Prop :=
  (∀ (x : Input) (A : Areas), Encodes x A → A.instructions.length < 2 ^ 30 →
    (∀ rec ∈ A.instructions, ∃ op, Shim.decodeOp rec = .ok op ∧ op.Fits) →
    (∀ e ∈ x.adv.hints, e.2 ≠ [] ∧ ∀ h ∈ e.2, ProverAsm.Statement.Hint.Shaped h) →
    (∀ rec ∈ A.hints, rec.getD 0 0 < A.instructions.length) →
    A.names.Nodup → (A.streams.map (·.1)).Nodup → ValidInput x) ∧
  (∀ (x : Input) (A : Areas) (R : BitVec 64 → Prop) (m : MachineData) (p : BitVec 64)
      (i h a nb nl s e v : Nat),
    Encodes x A → x.adv.mainFrame < 2 ^ 32 →
    A.instructions.length < 2 ^ 32 → A.hints.length < 2 ^ 32 → A.armSizes.length < 2 ^ 32 →
    (nameBytes A.names).length < 2 ^ 32 → A.names.length < 2 ^ 32 → A.streams.length < 2 ^ 32 →
    A.entries.length < 2 ^ 32 → A.values.length < 2 ^ 32 →
    RawAt R m p (Shim.Header.ofInput x A i h a nb nl s e v) (Shim.Contents.ofAreas A) →
    InputAt R m.dmem p x)

/-! ## C11.02, the decoder -/

/-- **C11.02, the decoder: `start` on records in memory that spell an input.** It is the first part of `Deployment.P06.Target.executionSeed`. In each execution `start` returns with the program and with `TABLES` built, or an allocation fails, or a request for
random bytes does not give them. -/
def DecodeMappedRecords [Host] (fns : List (Kraken.Label × List Directive)) (rt : Runtime) (startStack libcStack workerStack : Nat) (tls cell : BitVec 64) (off : Nat) : Prop :=
  RuntimeContracts rt libcStack workerStack tls cell off → GetenvDbgProfSpec rt libcStack → Frozen.P06.SeedLinked fns → LibDf rt libcStack tls off →
    Frozen.P06.SeedStacks startStack libcStack workerStack →
    ∀ k, Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code k →
    ∀ (r : Nat → MachineState) (i : Nat) (V : Hrk.Seen) (e : BitVec 64), ProverX64V3Clmul.DispKit.Trace r → (r 0).data.fsBase = Host.tp → Hrk.HrkCallsOn r rt libcStack e V →
    ∀ σ x R buf cap m, r i = ⟨m, Host.addrOf k⟩ → σ.tls 0 = tls →
      ProverX64V3Clmul.Shim.StartK.StartPreK rt startStack (Frozen.P06.StartWrites tls) tls σ x R buf cap m → Hrk.PathMaskAt m.dmem →
      ∃ j, i ≤ j ∧ ((r j).pc = retOf m ∧ rspOf (r j).data = rspOf m + 8#64 ∧ Frozen.P06.StartPostTables rt startStack σ x m (r j).data ∨
        Frozen.P06.AllocationAbort (r j) ∨ Frozen.P06.RandomBytesEnd r V e i j)

/-! ## The texts hold -/

private theorem flat1 (l : List Nat) : (l.map fun a ↦ [a]).flatten = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa using ih

/-- **`AdmitInput` holds**, with no premise. -/
theorem admitInput : AdmitInput := by
  refine ⟨fun x A he hlen hops hne hpc hnm hst ↦ ?_, fun x A R m p i h a nb nl s e v he hmf c1 c2 c3 c4 c5 c6 c7 c8 hr ↦ ?_⟩
  · obtain ⟨⟨hl, hall⟩, ⟨hs, hperm, hpw, ⟨hhl, hhall⟩, -⟩, -, ⟨hsl, hsall⟩, -, -⟩ := he
    have hl' : A.instructions.length = 2 ^ x.prog.logSize := by simpa using hl
    have hfil : x.adv.hints.filter (!·.2.isEmpty) = x.adv.hints :=
      List.filter_eq_self.2 fun e h ↦ by simp [(hne e h).1]
    rw [hfil] at hperm
    refine ⟨(Nat.pow_lt_pow_iff_right (by decide)).1 (hl' ▸ hlen), fun j ↦ ?_, fun e he ↦ ⟨?_, (hne e he).2⟩, ?_, ?_⟩
    · have hj : j.val < A.instructions.length := by rw [hl']; exact j.isLt
      have h := hall j.val hj (by simp)
      obtain ⟨op, h1, h2, -⟩ := Shim.decodeOp_opRec Execute.gInj h
      obtain ⟨op', h3, h4⟩ := hops _ (List.getElem_mem hj)
      rw [h1] at h3
      obtain rfl := Except.ok.inj h3
      obtain ⟨y, hy, -⟩ := Execute.decode_toIsa Execute.gInj h4
      rw [h2] at hy
      simpa using Option.isSome_iff_exists.2 ⟨_, hy⟩
    · obtain ⟨h0, hh0⟩ := List.exists_mem_of_ne_nil _ (hne e he).1
      have hm : (e.1, h0) ∈ hintList hs := List.mem_flatMap.2 ⟨e, hperm.mem_iff.2 he, List.mem_map.2 ⟨h0, hh0, rfl⟩⟩
      obtain ⟨k, hk, hk'⟩ := List.getElem_of_mem hm
      obtain ⟨q, -, -, -, hq⟩ := hhall k (hhl ▸ hk) hk
      have := hpc _ (List.getElem_mem (hhl ▸ hk : k < A.hints.length))
      rw [hq, hk', hl'] at this
      simpa using this
    · have hn : (hs.map (·.1)).Nodup := hpw.imp fun h ↦ Nat.ne_of_lt h
      exact (hperm.map (·.1)).nodup_iff.1 hn
    · rw [List.nodup_iff_getElem?_ne_getElem?]
      intro u w huw hw h
      have hw : w < x.adv.streams.length := by simpa using hw
      have hu : u < x.adv.streams.length := by omega
      have e1 := (hsall u (hsl ▸ hu) hu).1
      have e2 := (hsall w (hsl ▸ hw) hw).1
      simp only [List.getElem?_map, List.getElem?_eq_getElem hu, List.getElem?_eq_getElem hw, Option.map_some, Option.some.injEq] at h
      rw [← h] at e2
      obtain ⟨b1, -⟩ := List.getElem?_eq_some_iff.1 e1
      have := (hnm.getElem?_inj b1).1 (e1.trans e2.symm)
      rw [List.nodup_iff_getElem?_ne_getElem?] at hst
      refine hst u w huw (by simpa [hsl] using hw) ?_
      simp [List.getElem?_eq_getElem (hsl ▸ hu : u < A.streams.length), List.getElem?_eq_getElem (hsl ▸ hw : w < A.streams.length), this]
  · obtain ⟨r1, r2, -, r3, ⟨-, -, r4⟩, ⟨-, -, r5⟩, ⟨-, -, r6⟩, -, r7, ⟨-, -, r8⟩, ⟨-, -, r9⟩, ⟨-, -, r10⟩, ⟨-, -, r11⟩⟩ := hr
    simp only [Shim.Header.ofInput, Shim.Contents.ofAreas, flat1] at r3 r4 r5 r6 r7 r8 r9 r10 r11
    exact ⟨r1, r2, hmf, A, i, h, a, nb, nl, s, e, v, he, r3, ⟨c1, r4⟩, ⟨c2, r5⟩, ⟨c3, r6⟩, ⟨c4, fun h ↦ r7 (by simpa using h)⟩,
      ⟨c5, r8⟩, ⟨c6, r9⟩, ⟨c7, r10⟩, ⟨c8, r11⟩⟩


/-- **`DecodeMappedRecords` holds**, with no premise. -/
theorem decodeMappedRecords [Host] {fns rt startStack libcStack workerStack tls cell off} :
    DecodeMappedRecords fns rt startStack libcStack workerStack tls cell off :=
  fun h1 h2 h3 h4 h5 ↦ (Deployment.P06.Target.executionSeed_holds fns rt startStack libcStack workerStack tls cell off h1 h2 h3 h4 h5).1

/-! ## The premises hold together -/

section Input
open ProverAsm.Witness.EntryLoaded

/-- The records of a program of one instruction meet the premises of the first part of `AdmitInput`. -/
example : Encodes wInput wAreas ∧ wAreas.instructions.length < 2 ^ 30 ∧ (∀ rec ∈ wAreas.instructions, ∃ op, Shim.decodeOp rec = .ok op ∧ op.Fits) ∧
    (∀ e ∈ wInput.adv.hints, e.2 ≠ [] ∧ ∀ h ∈ e.2, ProverAsm.Statement.Hint.Shaped h) ∧ (∀ rec ∈ wAreas.hints, rec.getD 0 0 < wAreas.instructions.length) ∧ wAreas.names.Nodup ∧ (wAreas.streams.map (·.1)).Nodup := by
  refine ⟨encodes, by decide, fun rec h ↦ ?_, fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil, List.nodup_nil, List.nodup_nil⟩
  obtain rfl := List.mem_singleton.1 h
  exact ⟨_, rfl, by unfold Execute.Op.Fits; decide +kernel⟩

/-- These records in the memory `dm` meet the premises of the second part. -/
example : ∃ i, RawAt argR { mE with dmem := dm } (BitVec.ofNat 64 0x28000000) (Shim.Header.ofInput wInput wAreas i 0 0 0 0 0 0 0) (Shim.Contents.ofAreas wAreas) := by
  refine ⟨0x28000200, by decide, by decide, rfl, ?_, ⟨rfl, by decide, fun _ ↦ ⟨by decide, by decide, ?_⟩⟩, ⟨rfl, nofun, fun h ↦ absurd rfl h⟩, ⟨rfl, nofun, fun h ↦ absurd rfl h⟩, by decide +kernel, fun h ↦ absurd (by decide +kernel) h, ⟨rfl, nofun, fun h ↦ absurd rfl h⟩,
    ⟨rfl, nofun, fun h ↦ absurd rfl h⟩, ⟨rfl, nofun, fun h ↦ absurd rfl h⟩, ⟨rfl, nofun, fun h ↦ absurd rfl h⟩⟩
  · exact args_at 0 _ _ (by decide +kernel) (by decide +kernel) fun _ h1 h2 ↦ ⟨h1, Nat.lt_of_lt_of_le h2 (by decide +kernel)⟩
  · exact args_at 0x200 _ _ (by decide +kernel) (by decide +kernel) fun _ h1 h2 ↦ ⟨Nat.le_trans (by decide) h1, Nat.lt_of_lt_of_le h2 (by decide +kernel)⟩

end Input

section Decoder
open ProverAsm.Witness.ColdCall ProverAsm.Witness.EntryProve
open Frozen.P06

attribute [local instance high] ProverAsm.Witness.ColdLib.host2
attribute [local instance high] instLabelsOfHost

/-- **All premises of `DecodeMappedRecords` hold together** in one execution of the prover from its entry, at its call of `start`. The host is a model with a model library, not glibc; the program has one instruction. What the execution comes to is not said. -/
example : ∃ (rt : Runtime) (S L Sw off : Nat) (tls : BitVec 64) (x : Input) (r : Nat → MachineState) (i : Nat) (V : Hrk.Seen) (e : BitVec 64),
    RuntimeContracts rt L Sw tls (tls + addrOf workerIdDtpoffLabel) off ∧ GetenvDbgProfSpec rt L ∧ SeedLinked pinnedFns ∧ LibDf rt L tls off ∧ SeedStacks S L Sw ∧ StartMeets rt S L tls x V e r i := by
  obtain ⟨b, R, M, Sw, S, Sc, ke, kp, k, ks, kw, T, P, -, -⟩ := cold_entry (Sl := 0) (by decide)
  have B := P.library
  have b1 := B.build
  have b2 := B.worker
  obtain ⟨i, h⟩ := start_at_prove P.list P.prove P.link ⟨P.legal.hyp.align, P.legal.hyp.df⟩ P.legal P.trace P.base P.entry P.random P.mask
  have hf : ProverX64V3Clmul.Shim.Start.fsz = 976 := rfl
  exact ⟨b.rt, b.S, b.rt.budget, Sw, _, _, _, T, i, _, _, B.contracts, P.getenv, seedLinked_of P.list P.more P.tables, B.df, ⟨by omega, by omega⟩, h⟩

end Decoder

end Deployment.C11.Target

#guard_axioms Deployment.C11.Target.admitInput
#guard_axioms Deployment.C11.Target.decodeMappedRecords
