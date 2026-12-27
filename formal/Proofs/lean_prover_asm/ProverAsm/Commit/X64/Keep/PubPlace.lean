module

public import ProverAsm.Commit.X64.Keep.PubOff
public import ProverAsm.Commit.X64.Keep.PubRet
public import ProverAsm.Runtime.SegKept
import ProverAsm.Heavy

/-!
# The place of the model's flags at the boundaries of a sink call

`segs_excl_hole` needs two facts that the boundaries `SinkAt0`, `SinkAt1`, `SinkAt2`, `SinkAt3` and `SinkRet` do not
hold: the call's stack is off the hole, and the model's flags are at `a` or in the machine's block (`FlagsPlace`).
`HoleAt` is a boundary with these two facts. Its representation is `readPRepAt`.

- `sinkAt0_startH`, `HoleAt.rep`, `HoleAt.stable`: the fields `start`, `rep` and `stable`, from those of the boundary.
- `HoleAt.run`: the field `seg`, from that of the boundary, if the segment writes no byte of the builder's header. The
  header names the machine's block. So each block at the segment's start is still one at its end, and the model's steps
  allocate at `a` only (`FlagsPlace.run`). `segStep_kept` gives the frame, so no code is walked again.
- `sinkAt0_segH`: the segment `0` writes the header's `OnceLock`. For a cold call no block is there at its start. A warm
  call has no step.
- `sinkAt1_segH`, `sinkAt2_segH`, `sinkAt3_segH_done`, `sinkRet_segH`: the later segments.
- `pubAt`: the boundaries as one predicate, and `pubAt_stable`, its field `stable` at each boundary.

Not here: the segments from boundary `3` with the block's task at a node.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Statement.Keccak
open ProverAsm.Keccak.X64 (HashManySpecIn)

@[expose] public section

/-- **The boundary `B` of the call entered at `m`, with the call's stack off the hole and the model's flags at `a` or in
the machine's block.** -/
structure HoleAt (m0 : MachineData) (a : BitVec 64) (Ss : Nat) (m : MachineData)
    (B : MachineState → DataMem × (Claim → MLoc) → Prop) (st : MachineState) (s : DataMem × (Claim → MLoc)) :
    Prop where
  base : B st s
  off : ∀ q, scratchRet m Ss q → ¬ InHole q
  place : FlagsPlace (frameAt m0 1344) a st.data.dmem s

section
variable [Host]

/-- The model's state after segment `b` of block `i`'s call. -/
noncomputable abbrev segTo (cx : Ctx) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData)
    (pin : JPins) (a : BitVec 64) (w : Nat) (c : Claim) (i b : Nat) (s : DataMem × (Claim → MLoc)) :
    DataMem × (Claim → MLoc) :=
  runSteps (((pSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
    (builder0 lanes m0).cut (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) (winTask cx pin w) c i).getD b []).map
      (liftStep c)) s

/-- The number of segments of block `i`'s call. -/
noncomputable abbrev segCount (cx : Ctx) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData)
    (pin : JPins) (a : BitVec 64) (w : Nat) (c : Claim) (i : Nat) : Nat :=
  (pSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
    (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) (winTask cx pin w) c i).length

end

/-! ## The segments' steps are the claim's -/

theorem mem_flatten_getD {α : Type} {L : List (List α)} {b : Nat} {f : α} (h : f ∈ L.getD b []) : f ∈ L.flatten := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hb : L[b]? with
  | none => rw [hb] at h; exact absurd h List.not_mem_nil
  | some l => rw [hb] at h; exact List.mem_flatten.mpr ⟨l, List.mem_of_getElem? hb, h⟩

theorem pSegs_sub {cx : Ctx} {p base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {Arena : BitVec 64 → Prop}
    {fa : DataMem → BitVec 64} {first0 : Nat} {c : Claim} {i b : Nat} (hlo : c.start ≤ i) (hhi : i < c.stop)
    {f : DataMem × MLoc → DataMem × MLoc}
    (hf : f ∈ (pSegs cx p base uptr N cut Arena fa first0 c i).getD b []) :
    f ∈ pSteps cx p base uptr N cut Arena fa first0 c := by
  rw [pSplit cx p base uptr N cut Arena fa first0 c]
  refine List.mem_flatMap.mpr ⟨i, List.mem_range'_1.mpr ⟨hlo, by omega⟩, ?_⟩
  rw [← pFlat cx p base uptr N cut Arena fa first0 c i]
  exact mem_flatten_getD hf

section
variable [Host] {rt : Runtime} {S Ss Sc S0 : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-! ## The header -/

/-- The nodes' buffer has no byte of the header. -/
theorem nodes_not_hdr (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) {q : BitVec 64}
    (hq : InRange pin.np (32 * ((2 * 2 ^ codeLogOf m0) >>> (builder0 lanes m0).cut - 1)) q) :
    ¬ Hdr (frameAt m0 1344) q := by
  rintro ⟨j, hj, rfl⟩
  obtain ⟨-, -, -, -, hnw, hap⟩ := inv_of_pin h hS hps
  unfold merkleRegions at hnw hap
  have hw0 := hnw _ List.mem_cons_self
  have hw1 := hnw _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨h0r, -⟩ := List.pairwise_cons.mp hap
  exact not_inRange_both (h0r _ List.mem_cons_self) hw0 hw1 (ProverAsm.Runtime.inRange_add hj) hq

/-- Each byte of the header is data memory, if the memory represents a state of the model. -/
theorem hdr_mapped (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i)) {M : DataMem}
    {s : DataMem × (Claim → MLoc)} (hrep : readPRep cx σ0 T sc lanes m0 pin w M s) {j : Nat} (hj : j < mbBytes) :
    (M.get? (frameAt m0 1344 + BitVec.ofNat 64 j)).isSome := by
  obtain ⟨⟨hi, -⟩, d, hd, -, ha⟩ := hrep
  have hC := readHeap_composes (msg := msg) h hS hps hfa
  have hs : (readJobP cx σ0 T sc lanes m0 msg pin a).Same s.1 d := hC.symm d s.1 hd
  rw [ha _ (Or.inl (readJ_header j hj))]
  exact hC.mapped _ _ (hC.invSame _ _ hs hi) (readJ_header j hj)

/-- The words `sinkL` of a memory with the header of `D` have no byte of the header, once `D` has the flags. -/
theorem sinkL_not_hdr (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    {C : List (BitVec 64 × Nat)}
    (hC : ∀ q, InWords C q →
      InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut q) {D d : DataMem}
    {s : DataMem × (Claim → MLoc)} (hrep : readPRep cx σ0 T sc lanes m0 pin w D s)
    (hd : ∀ q, Hdr (frameAt m0 1344) q → d.get? q = D.get? q) {x : BitVec 64 × Nat} (hx : x ∈ sinkL m0 C d)
    {q : BitVec 64} (hq : InRange x.1 x.2 q) : ¬ Hdr (frameAt m0 1344) q := by
  rintro ⟨j, hj, e⟩
  have hL := layout_of_pin h hS hps
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨b, hb, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    rw [merkleHeap_hdr D d hd] at hb
    obtain ⟨ho, rfl⟩ := mem_merkleHeap_iff.mp hb
    have hf := (samePRep_flags hL hrep ho).1.2 t (List.mem_range.mp ht)
    have e1 : q = flagsPtr (frameAt m0 1344) D + BitVec.ofNat 64 t := eq_of_sub_lt_one hq
    rw [← e1, e] at hf
    exact (hL.hdr j hj).2.1 hf
  · have hb := hC q ⟨x, hx, hq⟩
    rw [e] at hb
    exact (hL.hdr j hj).1 hb

/-! ## The fields for a boundary with the two facts -/

variable {m : MachineData} {B B' : MachineState → DataMem × (Claim → MLoc) → Prop} {st : MachineState}
  {s : DataMem × (Claim → MLoc)}

/-- **The field `rep`** with the place. -/
theorem HoleAt.rep (hH : HoleAt m0 a Ss m B st s)
    (hrep : readPRep cx σ0 T sc lanes m0 pin w st.data.dmem s) :
    readPRepAt cx σ0 T sc lanes m0 pin a w st.data.dmem s :=
  ⟨hrep, hH.place⟩

/-- **The field `stable`** with the place, from the boundary's: the new memory's representation has the place. -/
theorem HoleAt.stable (hH : HoleAt m0 a Ss m B st s) {M' : DataMem} {s' : DataMem × (Claim → MLoc)}
    (hM : readPRepAt cx σ0 T sc lanes m0 pin a w M' s')
    (hB : readPRep cx σ0 T sc lanes m0 pin w M' s' → B ⟨{ st.data with dmem := M' }, st.pc⟩ s') :
    HoleAt m0 a Ss m B ⟨{ st.data with dmem := M' }, st.pc⟩ s' :=
  ⟨hB hM.1, hH.off, hM.2⟩

/-- **The field `seg` with the place**, from the boundary's run `hrun`: the segment writes no byte of the header
(`hWh`), and the atomic words `L` of a memory with the same header have none (`hLh`). `n` is the first clause of the
atomic end. -/
theorem HoleAt.run (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i)) {σ₀ : RtState}
    {Rd Wr : BitVec 64 → Prop} {L : DataMem → List (BitVec 64 × Nat)} {c : Claim} {i b : Nat} {n : Prop}
    (hH : HoleAt m0 a Ss m B st s) (hrep : readPRep cx σ0 T sc lanes m0 pin w st.data.dmem s) (hlo : c.start ≤ i)
    (hhi : i < c.stop) (hno : ∀ q, readJ m0 lanes pin q → ¬ σ₀.own q)
    (hWh : ∀ q, Hdr (frameAt m0 1344) q → ¬ Wr q)
    (hLh : ∀ d, (∀ q, Hdr (frameAt m0 1344) q → d.get? q = st.data.dmem.get? q) → ∀ x ∈ L d, ∀ q,
      InRange x.1 x.2 q → ¬ Hdr (frameAt m0 1344) q)
    (hrun : Eventually (SegStepIn Host.exe (rt.at σ₀) Rd Wr)
      (fun st₁ ↦ AtStop st₁ ∨ (n ∧ AtomicAt Host.exe (L st₁.data.dmem) st₁ ∧
        step1 Host.exe st₁ (B' · (segTo cx σ0 T sc lanes m0 pin a w c i b s))) ∨
        B' st₁ (segTo cx σ0 T sc lanes m0 pin a w c i b s)) st) :
    Eventually (SegStepIn Host.exe (rt.at σ₀) Rd Wr)
      (fun st₁ ↦ AtStop st₁ ∨ (n ∧ AtomicAt Host.exe (L st₁.data.dmem) st₁ ∧
        step1 Host.exe st₁ (HoleAt m0 a Ss m B' · (segTo cx σ0 T sc lanes m0 pin a w c i b s))) ∨
        HoleAt m0 a Ss m B' st₁ (segTo cx σ0 T sc lanes m0 pin a w c i b s)) st := by
  have hL := layout_of_pin h hS hps
  -- a memory with the same header has the place after the segment's steps
  have hpl : ∀ d : DataMem, (∀ q, Hdr (frameAt m0 1344) q → d.get? q = st.data.dmem.get? q) →
      FlagsPlace (frameAt m0 1344) a d (segTo cx σ0 T sc lanes m0 pin a w c i b s) := fun d hd ↦
    FlagsPlace.run hL hfa.2 (fun r hr ↦ by rw [merkleHeap_hdr st.data.dmem d hd]; exact hr) _
      (fun _ hf ↦ pSegs_sub hlo hhi hf) hH.place
  refine (segStep_kept hrun).monoR fun st₁ hs ↦ ?_
  rcases hs with hs | ⟨hs, hk⟩
  · exact .inl hs
  have hh : ∀ q, Hdr (frameAt m0 1344) q → st₁.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ by
    obtain ⟨j, hj, e⟩ := id hq
    refine hk q (by rw [e]; exact hdr_mapped (msg := msg) h hS hps hfa hrep hj) (hWh q hq) (hno q ?_)
    rw [e]
    exact readJ_header j hj
  rcases hs with hs | ⟨h1, h2, h3⟩ | hs
  · exact .inl hs
  · obtain ⟨x, hx, h4⟩ := atomicAt_word h2 h3
    exact .inr (.inl ⟨h1, h2, step1_mono h4 fun st₂ ⟨h5, h6⟩ ↦
      ⟨h5, hH.off, hpl _ fun q hq ↦ (h6 q fun hr ↦ hLh _ hh x hx q hr hq).trans (hh q hq)⟩⟩)
  · exact .inr (.inr ⟨hs, hH.off, hpl _ hh⟩)

end

section
variable [Host] {rt : Runtime} {S Ss Sc S0 : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-! ## Boundary 0 -/

/-- **The field `start` of `SinkCodeStepsOff InHole`**, with `readPRepAt`. Its premise on the call's stack is `off`. -/
theorem sinkAt0_startH : ∀ (c : Claim) (i : Nat) (σ : RtState) (m : MachineData) (s : DataMem × (Claim → MLoc)),
    ClaimOf T (2 ^ (cx.sh.h - cx.sh.b - pin.b)) c → c.start ≤ i → i < c.stop →
    SinkCallAt rt Ss (keepSink m0) (readJ m0 lanes pin) (readHeap lanes m0 pin) σ
      ((keepArgs m0 msg pin.b w pin.buf).firstRow + i * 2 ^ cx.sh.b)
      (blockRows (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0) cx.sh.b (keepArgs m0 msg pin.b w pin.buf).lane
        ((keepArgs m0 msg pin.b w pin.buf).firstRow + i * 2 ^ cx.sh.b)) m →
    RtFresh (readJobP cx σ0 T sc lanes m0 msg pin a) σ m.dmem →
    (∀ q, scratchRet m Ss q → ¬ InHole q) →
    readPRepAt cx σ0 T sc lanes m0 pin a w m.dmem s →
    mBl (2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1)) c i (s.2 c) →
    (readJobP cx σ0 T sc lanes m0 msg pin a).Inv s.1 →
    (readJobP cx σ0 T sc lanes m0 msg pin a).Pre ((keepArgs m0 msg pin.b w pin.buf).firstRow + i * 2 ^ cx.sh.b)
      (blockRows (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0) cx.sh.b (keepArgs m0 msg pin.b w pin.buf).lane
        ((keepArgs m0 msg pin.b w pin.buf).firstRow + i * 2 ^ cx.sh.b)) s.1 →
    ¬ (readJobP cx σ0 T sc lanes m0 msg pin a).Done s.1
      ((keepArgs m0 msg pin.b w pin.buf).firstRow + i * 2 ^ cx.sh.b) →
    (readJobP cx σ0 T sc lanes m0 msg pin a).Fits cx.sh.b
      ((keepArgs m0 msg pin.b w pin.buf).firstRow + i * 2 ^ cx.sh.b)
      (blockRows (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0) cx.sh.b (keepArgs m0 msg pin.b w pin.buf).lane
        ((keepArgs m0 msg pin.b w pin.buf).firstRow + i * 2 ^ cx.sh.b)).length s.1 →
    HoleAt m0 a Ss m (SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i m) ⟨m, (keepSink m0).entry⟩ s :=
  fun c i σ m s h1 h2 h3 h4 h5 hoff hM h6 h7 h8 h9 h10 ↦
    ⟨sinkAt0_start c i σ m s h1 h2 h3 h4 h5 hM.1 h6 h7 h8 h9 h10, hoff, hM.2⟩

/-- **The field `seg` at boundary `0`** with the place: `sinkAt0_seg`. A warm call has no step. For a cold call the
machine has no block at the segment's start, so the model's flags are at `a` after it. -/
theorem sinkAt0_segH {kc ka ki kf : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i))
    (hb : rt.budget ≤ Sc) (hSs : OnceInit.initStack Sc + Absorb.fsz ≤ Ss) {σ₀ : RtState} {Rd Wr : BitVec 64 → Prop}
    {L : DataMem → List (BitVec 64 × Nat)} {c : Claim} {i : Nat} {m : MachineData} {st : MachineState}
    {s : DataMem × (Claim → MLoc)}
    (hH : HoleAt m0 a Ss m (SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i m) st s)
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin) (readHeap lanes m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m st.data.dmem)
    (hRd : ∀ q, callRd Ss st.data q → Rd q) (hWr : ∀ q, callWr Ss st.data q → Wr q) :
    Eventually (SegStepIn Host.exe (rt.at σ₀) Rd Wr)
      (fun st₁ ↦ AtStop st₁ ∨
        (0 + 1 < segCount cx σ0 T sc lanes m0 pin a w c i ∧ AtomicAt Host.exe (L st₁.data.dmem) st₁ ∧
          step1 Host.exe st₁ (HoleAt m0 a Ss m (SinkAt1 rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w c i m) ·
            (segTo cx σ0 T sc lanes m0 pin a w c i 0 s))) ∨
        HoleAt m0 a Ss m (SinkAt1 rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w c i m) st₁
          (segTo cx σ0 T sc lanes m0 pin a w c i 0 s)) st := by
  by_cases ho : OnceDone (frameAt m0 1344) st.data.dmem
  · exact seg0_warm (J := readJ m0 lanes pin)
      (At := fun _ st s ↦ HoleAt m0 a Ss m (SinkAt1 rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w c i m) st s)
      readJ_header hH.base.rep ho ⟨Or.inl ⟨hH.base, ho⟩, hH.off, hH.place⟩ (fun _ ↦ a) (winTask cx pin w) c i
  · have hw : ∀ st₁ : MachineState, SinkAt1 rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w c i m st₁
          (segTo cx σ0 T sc lanes m0 pin a w c i 0 s) →
        HoleAt m0 a Ss m (SinkAt1 rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w c i m) st₁
          (segTo cx σ0 T sc lanes m0 pin a w c i 0 s) := fun st₁ h1 ↦
      ⟨h1, hH.off, FlagsPlace.run (layout_of_pin h hS hps) hfa.2
        (fun r hr ↦ absurd (mem_merkleHeap_iff.mp hr).1 ho) _
        (fun _ hf ↦ pSegs_sub hH.base.lo hH.base.hi hf) hH.place⟩
    exact Eventually.monoR (sinkAt0_seg (L := L) hpc hpa hpi hpf h hS hRI hps hcx hfa hb hSs hH.base hsees hRd hWr)
      fun st₁ hs ↦
      hs.imp_right (Or.imp (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, step1_mono h3 hw⟩) (hw st₁))

/-! ## The later boundaries -/

/-- A call's stack off the job's bytes has no byte of the header. -/
theorem hdr_not_stack {m : MachineData} (hsJ : ∀ q, scratchRet m Ss q → ¬ readJ m0 lanes pin q) {q : BitVec 64}
    (hq : Hdr (frameAt m0 1344) q) : ¬ scratchRet m Ss q := fun hs ↦ by
  obtain ⟨j, hj, rfl⟩ := hq
  exact hsJ _ hs (readJ_header j hj)

/-- Boundary `1` has the call's stack off the job's bytes, and the block in the claim. -/
theorem SinkAt1.stack {ka ki : Nat} {c : Claim} {i : Nat} {m : MachineData} {st : MachineState}
    {s : DataMem × (Claim → MLoc)} (h1 : SinkAt1 rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w c i m st s) :
    (∀ q, scratchRet m Ss q → ¬ readJ m0 lanes pin q) ∧ c.start ≤ i ∧ i < c.stop := by
  have h0 : SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i { m with dmem := st.data.dmem }
      ⟨{ m with dmem := st.data.dmem }, (keepSink m0).entry⟩ s := Or.elim h1 (fun h ↦ h.1.here) fun h ↦ h.entry
  obtain ⟨σ, ⟨-, -, -, -, -, -, -, hsJ, -⟩, -⟩ := h0.call
  exact ⟨hsJ, h0.lo, h0.hi⟩

/-- Boundary `2` has them too. -/
theorem SinkAt2.stack {ka : Nat} {c : Claim} {i : Nat} {m : MachineData} {st : MachineState}
    {s : DataMem × (Claim → MLoc)} (h2 : SinkAt2 rt Ss σ0 T sc lanes m0 msg pin cx a ka w c i m st s) :
    (∀ q, scratchRet m Ss q → ¬ readJ m0 lanes pin q) ∧ c.start ≤ i ∧ i < c.stop := by
  obtain ⟨s₁, h0, -⟩ := h2.claimed
  obtain ⟨σ, ⟨-, -, -, -, -, -, -, hsJ, -⟩, -⟩ := h0.call
  exact ⟨hsJ, h0.lo, h0.hi⟩

/-- **The field `seg` at boundary `1`** with the place: `sinkAt1_seg`, the writes of the call's stack, the atomic words
`sinkL m0 C`. -/
theorem sinkAt1_segH {kc ka ki : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i))
    (hSs : Absorb.fsz ≤ Ss) {σ₀ : RtState} {Rd : BitVec 64 → Prop} {C : List (BitVec 64 × Nat)}
    (hC : ∀ q, InWords C q →
      InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut q) {c : Claim} {i : Nat}
    {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (hH : HoleAt m0 a Ss m (SinkAt1 rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w c i m) st s)
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin) (readHeap lanes m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m st.data.dmem)
    (hRd : ∀ q, callRd Ss { m with dmem := st.data.dmem } q → Rd q) :
    Eventually (SegStepIn Host.exe (rt.at σ₀) Rd (scratchRet m Ss))
      (fun st₁ ↦ AtStop st₁ ∨
        (1 + 1 < segCount cx σ0 T sc lanes m0 pin a w c i ∧ AtomicAt Host.exe (sinkL m0 C st₁.data.dmem) st₁ ∧
          step1 Host.exe st₁ (HoleAt m0 a Ss m (SinkAt2 rt Ss σ0 T sc lanes m0 msg pin cx a ka w c i m) ·
            (segTo cx σ0 T sc lanes m0 pin a w c i 1 s))) ∨
        HoleAt m0 a Ss m (SinkAt2 rt Ss σ0 T sc lanes m0 msg pin cx a ka w c i m) st₁
          (segTo cx σ0 T sc lanes m0 pin a w c i 1 s)) st := by
  obtain ⟨hsJ, hlo, hhi⟩ := hH.base.stack
  have hrep := sinkAt1_rep c i m st s hH.base
  exact HoleAt.run h hS hps hfa hH hrep hlo hhi (fun q hq ↦ hsees.2.2.2 q (.inr (.inr (.inl hq))))
    (fun _ hq ↦ hdr_not_stack hsJ hq) (fun _ hd _ hx _ hq ↦ sinkL_not_hdr h hS hps hC hrep hd hx hq)
    (sinkAt1_seg hpc hpa hpi h hS hRI hps hcx hfa hSs sinkL_flag hH.base hsees hRd fun _ hq ↦ hq)

/-- **The field `seg` at boundary `2`** with the place: `sinkAt2_seg`, the writes of the call's stack and the nodes'
buffer, the atomic words `sinkL m0 C` with each counter in `C`. -/
theorem sinkAt2_segH {ka kq : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    (hSs : Absorb.fsz ≤ Ss) {σ₀ : RtState} {Rd : BitVec 64 → Prop} {C : List (BitVec 64 × Nat)}
    (hC : ∀ q, InWords C q →
      InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut q)
    (hCc : ∀ j u, InUnits (2 ^ codeLogOf m0) j u → (unitAddr (fun j => pin.ups.getD j 0) j u, 8) ∈ C) {c : Claim}
    {i : Nat} {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (hH : HoleAt m0 a Ss m (SinkAt2 rt Ss σ0 T sc 4 m0 msg pin cx a ka w c i m) st s)
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin) (readHeap 4 m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m st.data.dmem) {Sl : Nat} (hbl : rt.budget ≤ Sl)
    (hleaf : LeafHash.LeafHashSpecIn Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss) (hSc : Sc + Absorb.fsz ≤ Ss)
    (hb : rt.budget ≤ S0) (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc)
    (hRd : ∀ q, arriveRd Ss m0 pin (callRows cx m0 msg pin w i).length m q → Rd q) :
    Eventually (SegStepIn Host.exe (rt.at σ₀) Rd (arriveWr Ss m0 pin m))
      (fun st₁ ↦ AtStop st₁ ∨
        (2 + 1 < segCount cx σ0 T sc 4 m0 pin a w c i ∧ AtomicAt Host.exe (sinkL m0 C st₁.data.dmem) st₁ ∧
          step1 Host.exe st₁ (HoleAt m0 a Ss m (SinkAt3 rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m) ·
            (segTo cx σ0 T sc 4 m0 pin a w c i 2 s))) ∨
        HoleAt m0 a Ss m (SinkAt3 rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m) st₁
          (segTo cx σ0 T sc 4 m0 pin a w c i 2 s)) st := by
  obtain ⟨hsJ, hlo, hhi⟩ := hH.base.stack
  exact HoleAt.run h hS hps hfa hH hH.base.rep hlo hhi (fun q hq ↦ hsees.2.2.2 q (.inr (.inr (.inl hq))))
    (fun _ hq hw ↦ hw.elim (hdr_not_stack hsJ hq) fun hn ↦ nodes_not_hdr h hS hps hn hq)
    (fun _ hd _ hx _ hq ↦ sinkL_not_hdr h hS hps hC hH.base.rep hd hx hq)
    (sinkAt2_seg (L := sinkL m0 C) hpa hpq h hS hRI hps hcx hfa hSs
      (fun _ j u hu ↦ List.mem_append_right _ (hCc j u hu)) hH.base hsees hbl hleaf hSl hSc hb hHM hS0 hRd
      fun _ hq ↦ hq)

/-- **The field `seg` from boundary `3` with the block's task done**, with the place: `sinkAt3_seg_done`. There is no
atomic step, so its clause is of each `n` and each `L` off the header. -/
theorem sinkAt3_segH_done {ka kq b : Nat} (hb : 1 ≤ b)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState} {dp : MachineData}
    (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    (hF : Absorb.fsz + Complete.fsz ≤ Ss) {σ₀ : RtState} {Rd : BitVec 64 → Prop} {C : List (BitVec 64 × Nat)}
    (hC : ∀ q, InWords C q →
      InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut q) {c : Claim} {i : Nat}
    {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)} {n : Prop}
    (hH : HoleAt m0 a Ss m (SinkAt3 rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m) st s)
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin) (readHeap 4 m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m st.data.dmem)
    (hdone : s.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) = some .done)
    (hRd : ∀ q, backRd Ss m0 m q → Rd q) :
    Eventually (SegStepIn Host.exe (rt.at σ₀) Rd (scratchRet m Ss))
      (fun st₁ ↦ AtStop st₁ ∨ (n ∧ AtomicAt Host.exe (sinkL m0 C st₁.data.dmem) st₁ ∧
        step1 Host.exe st₁ (HoleAt m0 a Ss m (SinkRet rt σ0 T sc m0 msg pin cx a w c i m) ·
          (segTo cx σ0 T sc 4 m0 pin a w c i b s))) ∨
        HoleAt m0 a Ss m (SinkRet rt σ0 T sc m0 msg pin cx a w c i m) st₁
          (segTo cx σ0 T sc 4 m0 pin a w c i b s)) st := by
  obtain ⟨σ, ⟨-, -, -, -, -, -, -, hsJ, -⟩, -⟩ := hH.base.call
  exact HoleAt.run h hS hps hfa hH hH.base.rep hH.base.lo hH.base.hi
    (fun q hq ↦ hsees.2.2.2 q (.inr (.inr (.inl hq)))) (fun _ hq ↦ hdr_not_stack hsJ hq)
    (fun _ hd _ hx _ hq ↦ sinkL_not_hdr h hS hps hC hH.base.rep hd hx hq)
    ((sinkAt3_seg_done hb hpa hpq h hS hps hcx hfa hF hH.base hdone hRd fun _ hq ↦ hq).monoR fun _ hs ↦ .inr (.inr hs))

/-- **The field `seg` after the return** with the place: no machine step, and the model's state is the same. -/
theorem sinkRet_segH {b : Nat} (hb : 1 ≤ b) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp)
    (hcx : KeepCtx cx T 4 m0 msg) {σ₀ : RtState} {Rd Wr : BitVec 64 → Prop} {L : DataMem → List (BitVec 64 × Nat)}
    {c : Claim} {i : Nat} {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)} {n : Prop}
    (hH : HoleAt m0 a Ss m (SinkRet rt σ0 T sc m0 msg pin cx a w c i m) st s) :
    Eventually (SegStepIn Host.exe (rt.at σ₀) Rd Wr)
      (fun st₁ ↦ AtStop st₁ ∨ (n ∧ AtomicAt Host.exe (L st₁.data.dmem) st₁ ∧
        step1 Host.exe st₁ (HoleAt m0 a Ss m (SinkRet rt σ0 T sc m0 msg pin cx a w c i m) ·
          (segTo cx σ0 T sc 4 m0 pin a w c i b s))) ∨
        HoleAt m0 a Ss m (SinkRet rt σ0 T sc m0 msg pin cx a w c i m) st₁
          (segTo cx σ0 T sc 4 m0 pin a w c i b s)) st := by
  have e : segTo cx σ0 T sc 4 m0 pin a w c i b s = s :=
    pSegs_held hb (by rw [← callRow_task h hps hcx w i]; exact hH.base.place)
  rw [e]
  exact .done _ (.inr (.inr hH))

/-! ## The boundaries as one predicate -/

/-- **The boundaries of block `i`'s call entered at `m`**: `0` to `2`, and from `3` on `SinkAt3` or the return. -/
def pubAt (rt : Runtime) (Ss Sc S0 : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (msg : List K)
    (pin : JPins) (cx : Ctx) (a : BitVec 64) (ka ki kq w : Nat) (c : Claim) (i : Nat) (m : MachineData) :
    Nat → MachineState → DataMem × (Claim → MLoc) → Prop
  | 0 => SinkAt0 rt Ss σ0 T sc 4 m0 msg pin cx a w c i m
  | 1 => SinkAt1 rt Ss Sc σ0 T sc 4 m0 msg pin cx a ka ki w c i m
  | 2 => SinkAt2 rt Ss σ0 T sc 4 m0 msg pin cx a ka w c i m
  | _ + 3 => fun st s ↦ SinkAt3 rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m st s ∨
      SinkRet rt σ0 T sc m0 msg pin cx a w c i m st s

/-- **The field `rep` of `SinkCodeStepsOff InHole`** at each boundary of `pubAt`. -/
theorem pubAt_rep {ka ki kq : Nat} (c : Claim) (i : Nat) (m : MachineData) (b : Nat) (st : MachineState)
    (s : DataMem × (Claim → MLoc))
    (hH : HoleAt m0 a Ss m (pubAt rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m b) st s) :
    readPRepAt cx σ0 T sc 4 m0 pin a w st.data.dmem s := by
  refine hH.rep ?_
  have h1 := hH.base
  match b, h1 with
  | 0, h1 => exact sinkAt0_rep c i m st s h1
  | 1, h1 => exact sinkAt1_rep c i m st s h1
  | 2, h1 => exact sinkAt2_rep c i m st s h1
  | _ + 3, h1 => exact Or.elim h1 (sinkAt3_rep c i m st s) fun h4 ↦ h4.rep

/-- **The field `stable` of `SinkCodeStepsOff InHole`** at each boundary of `pubAt`: another claim makes one step of the
model, and the new memory represents its result with the place. -/
theorem pubAt_stable (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp)
    (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i)) {ka ki kq : Nat}
    (c : Claim) (i : Nat) (σ : RtState) (m : MachineData) (b : Nat) (st : MachineState)
    (s s' : DataMem × (Claim → MLoc)) (M' : DataMem)
    (hH : HoleAt m0 a Ss m (pubAt rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m b) st s)
    (hstep : OtherStep T (2 ^ (cx.sh.h - cx.sh.b - pin.b))
      (pSteps cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
        (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w)) c s s')
    (hM : readPRepAt cx σ0 T sc 4 m0 pin a w M' s')
    (hkept : KeptOff (readJobP cx σ0 T sc 4 m0 msg pin a).Fresh st.data.dmem M')
    (hk : ∀ q, scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q →
      M'.get? q = st.data.dmem.get? q)
    (hrt : ∀ σ₀, RtAt rt σ₀ st.data.dmem → (∀ b ∈ readHeap 4 m0 pin st.data.dmem, b ∈ σ₀.live) →
      ∃ σ₁, RtAt rt σ₁ M' ∧ (∀ b ∈ readHeap 4 m0 pin M', b ∈ σ₁.live) ∧
        (∀ q, σ₁.own q → σ₀.own q ∨ ¬ (scratchRet m Ss q ∨
          InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q ∨
          JobByte (readJ m0 4 pin) (readHeap 4 m0 pin) st.data.dmem q)) ∧
        RtFresh (readJobP cx σ0 T sc 4 m0 msg pin a) σ₁ M' ∧
        ∀ b ∈ readHeap 4 m0 pin M', b ∈ readHeap 4 m0 pin st.data.dmem ∨
          ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m Ss q ∨
            InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q)) :
    HoleAt m0 a Ss m (pubAt rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m b)
      ⟨{ st.data with dmem := M' }, st.pc⟩ s' := by
  refine hH.stable hM fun hM ↦ ?_
  have h1 := hH.base
  match b, h1 with
  | 0, h1 => exact sinkAt0_stable h hS hps hcx hfa c i σ m st s s' M' h1 hstep hM hkept hk hrt
  | 1, h1 => exact sinkAt1_stable h hS hps hcx hfa c i σ m st s s' M' h1 hstep hM hkept hk hrt
  | 2, h1 => exact sinkAt2_stable h hS hps hcx hfa c i σ m st s s' M' h1 hstep hM hkept hk hrt
  | _ + 3, h1 =>
    exact Or.imp (fun h3 ↦ sinkAt3_stable h hS hps c i σ m st s s' M' h3 hstep hM hkept hk hrt)
      (fun h4 ↦ sinkRet_stable h hS hps c i σ m st s s' M' h4 hstep hM hkept hk hrt) h1

end

end

#guard_axioms HoleAt.run
#guard_axioms sinkAt0_startH
#guard_axioms sinkAt0_segH
#guard_axioms sinkAt1_segH
#guard_axioms sinkAt2_segH
#guard_axioms sinkAt3_segH_done
#guard_axioms sinkRet_segH
#guard_axioms pubAt_rep
#guard_axioms pubAt_stable

end ProverAsm.Commit.X64.Keep
