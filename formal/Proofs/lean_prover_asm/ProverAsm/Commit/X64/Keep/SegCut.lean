module

public import ProverAsm.Commit.X64.Absorb.OnceCut
public import ProverAsm.Commit.X64.Keep.SegXchg
import ProverAsm.Runtime.Mono

/-!
# A sink call's claim, cut after `Once::call`

The run of a sink call to its claim's `xchgb` in the segments that `SinkCodeSteps` asks for: `Once::call`, which uses
the runtime's memory, is the last step of a segment.

- `claim_seg1`: from the closure's entry, instructions only, to a stop, to `absorb`'s `cX` when the flags are there, or
  to the entry of `Once::call`; that one step ends in a stop or at the cut `ClaimCut`.
- `claim_seg2`: from the cut, instructions only, to `cX` or a stop. No state of the runtime is an input.
- `claimCut_sees`: at the cut the runtime is in a state `σ'` that the call returned, and `SinkSees` holds of it: the
  flags' new block is the job's heap and is live in `σ'`. The builder's blocks stay live.
- `claim_cut_read`: the two parts for a call with the read bytes in its job, with the flag's byte at both ends.

`claim_seg2` starts from the memory that `Once::call` returned. Between two segments other calls take steps, so to use
it in `SinkCodeSteps` the cut must first survive them (`stable`). `ClaimCut` as it is does not: it fixes the memory by
`OnceInitPost`, which names all changes since `initialize`'s entry, and the flags as clear. `Keep/SegBack.lean` has the
return in a changed memory.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn)
open ProverAsm.Commit.X64.Finish (AtF)

@[expose] public section

/-- **A sink call right after `Once::call` returned**, entered at `m`: `absorb`'s cut `InitBack`, `absorb` entered at
`m1` by the closure's tail jump. -/
def ClaimCut [Host] (rt : Runtime) (S Sc : Nat) (σ0 : RtState) (st : Builder) (np up : BitVec 64)
    (ups : List (BitVec 64)) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (first : Nat) (xs : List K)
    (ka ki : Nat) (m : MachineData) (s : MachineState) : Prop :=
  ∃ m1, Sink.Tail m m1 ∧
    Absorb.InitBack rt S Sc σ0 m1 (Xa m1 st np up ups fp) (Xn m1 st np up ups) st fp done first xs ka ki s

/-- **A sink call at its claim's `xchgb`** (`absorb`'s `cX`), entered at `m`. -/
def ClaimAt [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (st : Builder) (np up : BitVec 64)
    (ups : List (BitVec 64)) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (first : Nat) (xs : List K)
    (ka : Nat) (m : MachineData) (s : MachineState) : Prop :=
  ∃ m1, Sink.Tail m m1 ∧ ∃ g, AtF ka m1 Absorb.fsz σ0 S (Xa m1 st np up ups fp) Absorb.cX
    (Absorb.PX rt S σ0 m1 (Xa m1 st np up ups fp) (Xn m1 st np up ups) st fp done first xs) g s (rtRel σ0.own)

section
variable [Host] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
  {Rd Wr : BitVec 64 → Prop} {m : MachineData}

/-- **The first segment**: from the closure's entry `m`, each step one instruction within `Rd` and `Wr`, which hold
`callRd` and `callWr`, to a stop, to the claim's `xchgb`, or to a state from which one `Once::call`, within them too,
ends in a stop or at the cut. The runtime's state at that call is `σ0`, which `rt` allows. -/
theorem claim_seg1 {kc ka ki kf Sc : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hkc : Kraken.label! Sink.closureLabel = Host.addrOf kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf)
    (hst : StackOk m S) (hdm : Mapped m.dmem (reg m .rdi) 8) (hdnw : NoWrap (reg m .rdi) 8)
    (hpre : ∀ m1, Sink.Tail m m1 → AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m1)
    (hb : rt.budget ≤ Sc) (hσ : rt.pre σ0) (hS : OnceInit.initStack Sc + Absorb.fsz ≤ S)
    (hRd : ∀ q, callRd S m q → Rd q) (hWr : ∀ q, callWr S m q → Wr q) :
    Eventually (step1In Host.exe Rd Wr) (fun s ↦ AtStop s ∨ ClaimAt rt S σ0 st np up ups fp done first xs ka m s ∨
      OnceCallIn Host.exe rt Rd Wr s fun s' ↦ AtStop s' ∨
        ClaimCut rt S Sc σ0 st np up ups fp done first xs ka ki m s') ⟨m, Kraken.label! Sink.closureLabel⟩ := by
  refine (claim_prefixR (Rd := Rd) (Wr := Wr) (fun _ _ h ↦ step1Acc_iff.mp h) hpc hkc hpa hst hdm hdnw hpre
    (Nat.le_trans (Nat.le_add_left _ _) hS) (fun q hq ↦ hRd q (.inr (.inl hq))) fun q hq ↦ hWr q (.inl hq)).bindR
    fun s hs ↦ ?_
  rcases hs with hs | ⟨m1, ht, g, hA⟩
  · exact .done _ (.inl hs)
  obtain ⟨hW, hR⟩ := first_call (S := S) ht
  refine (Absorb.claim_segIn hpa (hpre m1 ht) hpi hpf hb hσ hS (fun q hq ↦ hRd q (hR q hq))
    (fun q hq ↦ hWr q (hW q hq)) hA).monoR fun s hs ↦ ?_
  rcases hs with hs | hs | hs
  · exact .inl hs
  · exact .inr (.inl ⟨m1, ht, hs⟩)
  · exact .inr (.inr (Absorb.onceCallIn_mono (fun _ h ↦ h) (fun _ h ↦ h)
      (fun _ h ↦ h.imp_right fun h ↦ ⟨m1, ht, h⟩) hs))

/-- **The second segment, without a wait before it**: from the cut, each step one instruction within `Rd` and `Wr`, to
the claim's `xchgb` or a stop. -/
theorem claim_seg2 {ka ki Sc : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpre : ∀ m1, Sink.Tail m m1 → AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m1)
    (hS : OnceInit.initStack Sc + Absorb.fsz ≤ S)
    (hRd : ∀ q, callRd S m q → Rd q) (hWr : ∀ q, callWr S m q → Wr q) {s : MachineState}
    (hs : ClaimCut rt S Sc σ0 st np up ups fp done first xs ka ki m s) :
    Eventually (step1In Host.exe Rd Wr)
      (fun s ↦ AtStop s ∨ ClaimAt rt S σ0 st np up ups fp done first xs ka m s) s := by
  obtain ⟨m1, ht, hs⟩ := hs
  obtain ⟨hW, hR⟩ := first_call (S := S) ht
  exact (Absorb.init_tail (fun _ _ h ↦ step1Acc_iff.mp (Kraken.Effects.AllAcc.mono (fun q hq ↦ hRd q (hR q hq))
    (fun q hq ↦ hWr q (hW q hq)) h)) hpa (hpre m1 ht) hpi hS hs).monoR fun _ h ↦ h.imp_right fun h ↦ ⟨m1, ht, h⟩

variable {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {m0 : MachineData} {pin : JPins}

omit [Host] in
/-- The rows' bytes are data memory. -/
theorem rows_mapped {d : DataMem} {a : BitVec 64} (h : KsAt d a xs) {q : BitVec 64} (hq : InRange a (8 * xs.length) q) :
    (d.get? q).isSome := by
  have hlen : ∀ l : List K, (l.flatMap K.toBytes).length = 8 * l.length := fun l ↦ by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      simp only [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes, List.length_map, List.length_range]
      omega
  have hv := h.2 (q - a).toNat (by rw [hlen]; exact hq)
  rw [← eq_add_of_inRange hq] at hv
  rw [hv]; rfl

/-- **The state of the runtime at the cut** (`Absorb.InitBack.runtime`), for a call with the read bytes in its job that
started at `σ₀`: `SinkSees` holds of a state `σ'` that the call returned, in the memory there; the job's heap is one
block, the flags, clear, live in `σ'` and new; the blocks and threads of `σ₀` stay. -/
theorem claimCut_sees {cx : Ctx} {a : BitVec 64} {Ss Sc ka ki : Nat} {σ₀ : RtState} {k first : Nat} {xs : List K}
    (hR : reg m .rdi = frameAt m0 296 ∧ word m.dmem (frameAt m0 296) = frameAt m0 1344)
    (hpre : Sink.SinkCallPre rt Ss (keepSink m0) (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) σ₀ k first xs m) {s : MachineState}
    (hs : ClaimCut rt Ss Sc σ₀ st np up ups fp done first xs ka ki m s) :
    ∃ σ' f n, SinkSees rt Ss (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
        (merkleHeap (frameAt m0 1344)) xs σ' m s.data.dmem ∧ KeepsLive σ₀ σ' ∧ SameThreads σ₀ σ' ∧
      merkleHeap (frameAt m0 1344) s.data.dmem = [(f, n)] ∧ (f, n) ∈ σ'.live ∧ (f, n) ∉ σ₀.live ∧
      ∀ i < n, s.data.dmem.get? (f + BitVec.ofNat 64 i) = some 0 := by
  obtain ⟨m1, ht, hs⟩ := hs
  obtain ⟨σ', f, n, hrt', hkl, hth, hown, hunm, hol, hl, hnl, hflags⟩ := hs.runtime
  obtain ⟨hrt, -, -, -, hks, hInv, -, -, -, -, -, -, hJo, -, -, hrown, -, -, -, hfr, -⟩ := hpre
  have hp : reg m1 .rdi = frameAt m0 1344 := by rw [ht.2.2.1, hR.1]; exact hR.2
  have hum : ∀ q, Unm m1 q → (m.dmem.get? q).isNone := fun q hq ↦ by unfold Unm at hq; rwa [ht.1] at hq
  -- a byte that was data memory and not the runtime's is not the runtime's now
  have hno : ∀ q, ¬ σ₀.own q → (m.dmem.get? q).isSome → ¬ σ'.own q := fun q h1 h2 h3 ↦ by
    rcases hown q h3 with h | h
    · exact h1 h
    · rw [Option.isNone_iff_eq_none.mp (hum q h)] at h2; cases h2
  have hheap : merkleHeap (frameAt m0 1344) s.data.dmem = [(f, n)] := by
    obtain ⟨hw, hu, hu8, -⟩ := hol
    rw [hp] at hw hu hu8
    have h304 : wordOf s.data.dmem (frameAt m0 1344 + BitVec.ofNat 64 mbOnce) 4 = 0 := by
      have := hw.2
      unfold off at this
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
    have hf : flagsPtr (frameAt m0 1344) s.data.dmem = f := by
      show BitVec.ofNat 64 (wordOf s.data.dmem (off (frameAt m0 1344) 288) 8) = _
      rw [wordOf_of_usizeAt hu, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hn : flagsLen (frameAt m0 1344) s.data.dmem = n := by
      unfold off at hu8
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hu8
      exact wordOf_of_usizeAt hu8
    unfold merkleHeap
    rw [ite_eq_left h304, hf, hn]
  have hJm : ∀ q, readJ m0 lanes pin q → (m.dmem.get? q).isSome := fun q hq ↦ by
    rcases hq with hq | hq
    · exact (hInv.1 q hq).2.2.2
    · by_cases hw : PtrWord (frameAt m0 1344) q
      swap
      · exact (hInv.1 q (.inl ⟨hdrW_slot hq, hw⟩)).2.2.2
      have := hInv.2.2.1 _ hw
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, ← eq_add_of_inRange hw] at this
  refine ⟨σ', f, n, ⟨hrt', fun b hb ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩, hkl, hth, hheap, hl, hnl,
    fun i hi ↦ (hflags i hi).1⟩
  · rw [hheap, List.mem_singleton] at hb; rw [hb]; exact hl
  · rcases hq with hq | hq | ⟨w, hw, -⟩
    · exact (hown q hq).elim (fun h ↦ hfr q (.inl h)) fun h ↦ hfr q (.inr (.inl (hum q h)))
    · exact (hunm q hq).elim (fun h ↦ hfr q (.inl h)) fun h ↦ hfr q (.inr (.inl (hum q h)))
    · exact absurd hw (Nat.not_lt_zero _)
  · rcases hq with hq | hq | hq | ⟨b, hb, hq⟩
    · exact hno q (hrt.2.2.2.1 q hq) (mapped_of_scratchRet hrt.1 hq)
    · refine hno q ?_ (rows_mapped hks hq)
      have := hrown _ hq
      unfold off at this
      rwa [← eq_add_of_inRange hq] at this
    · exact hno q (hJo q hq).1 (hJm q hq)
    · rw [hheap, List.mem_singleton] at hb
      subst hb
      have := (hflags _ hq).2
      rwa [← eq_add_of_inRange hq] at this

/-- **The claim of a call of the sink in two segments**, the call's read bytes in its job, its `Once::call` from a
state `σ₀` of the pool's machine (`hsees`, `hlive` as in `claim_first_read`): `claim_seg1`, and `claim_seg2` from each
state at the cut; at both ends the `xchgb` is at the flag of block `first / 2 ^ b`. The `xchgb` is not run. -/
theorem claim_cut_read {kc ka ki kf Sc : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hR : ReadImage m0)
    {σp : RtState} {d : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp d)
    {cx : Ctx} (hcx : KeepCtx cx T lanes m0 msg) {a : BitVec 64} {Ss : Nat} (hb : rt.budget ≤ Sc)
    (hSs : OnceInit.initStack Sc + Absorb.fsz ≤ Ss) {σ σ₀ : RtState} {k first : Nat} {xs : List K}
    (hpre : Sink.SinkCallPre rt Ss (keepSink m0) (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) σ k first xs m)
    (hsees : SinkSees rt Ss (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) xs σ₀ m m.dmem)
    (hlive : ∀ r ∈ (pinRegions lanes m0 pin).tail, r ∈ σ₀.live)
    (hRd : ∀ q, callRd Ss m q → Rd q) (hWr : ∀ q, callWr Ss m q → Wr q) :
    ∃ d0 x, Rep cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut d0
        (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) 0 (m.dmem, canonLs x.2) x ∧
      AtStart (x.2 (first / 2 ^ cx.sh.b)) ∧
      let p := frameAt m0 1344
      let t := first / 2 ^ cx.sh.b
      let AtX := fun s : MachineState ↦
        ClaimAt rt Ss σ₀ x.1 pin.np pin.up pin.ups (flagsOf p m.dmem) (flagsDone p m.dmem) first xs ka m s ∧
          OnceDone p s.data.dmem ∧ t < flagsLen p s.data.dmem ∧
          AtomicAt Host.exe [(flagsPtr p s.data.dmem + BitVec.ofNat 64 t, 1)] s
      let Cut := ClaimCut rt Ss Sc σ₀ x.1 pin.np pin.up pin.ups (flagsOf p m.dmem) (flagsDone p m.dmem) first xs ka ki m
      Eventually (step1In Host.exe Rd Wr) (fun s ↦ AtStop s ∨ AtX s ∨
          OnceCallIn Host.exe (rt.at σ₀) Rd Wr s fun s' ↦ AtStop s' ∨ Cut s') ⟨m, (keepSink m0).entry⟩ ∧
        ∀ s, Cut s → Eventually (step1In Host.exe Rd Wr) (fun s ↦ AtStop s ∨ AtX s) s ∧
          ∃ σ' f n, SinkSees rt Ss (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin) (merkleHeap p) xs σ' m
              s.data.dmem ∧ (∀ r ∈ (pinRegions lanes m0 pin).tail, r ∈ σ'.live) ∧ SameThreads σ₀ σ' ∧
            merkleHeap p s.data.dmem = [(f, n)] ∧ (f, n) ∉ σ₀.live ∧
            ∀ i < n, s.data.dmem.get? (f + BitVec.ofNat 64 i) = some 0 := by
  have hpre := sinkCallPre_sees hpre hsees
  have hI := claimImage_of_read h hR hpre hlive
  obtain ⟨d0, x, hRep, hst, hA⟩ := apreW_of_sinkCall h hS hps hcx (sinkCallPre_keep hpre) hI
  have hrdi : reg m .rdi = frameAt m0 296 := hpre.2.1
  have hX : ∀ s, ClaimAt rt Ss σ₀ x.1 pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) m.dmem)
      (flagsDone (frameAt m0 1344) m.dmem) first xs ka m s → _ := fun s ⟨m1, ht, g, hX⟩ ↦
    xchg_flag_read h hcx hRep hpre.2.2.2.2.2.2.1.1 hpa (p := frameAt m0 1344)
      (by rw [ht.2.2.1, hrdi]; exact hI.env) hX
  refine ⟨d0, x, hRep, hst, ?_, fun s hs ↦ ⟨?_, ?_⟩⟩
  · refine (claim_seg1 (rt := rt.at σ₀) hpc (hpc.label (j := 0) rfl) hpa hpi hpf hpre.1.1 (by rw [hrdi]; exact hI.envm)
      (by rw [hrdi]; exact noWrap_slot h (by decide) (by decide)) hA hb rfl hSs hRd hWr).monoR fun s hs ↦ ?_
    exact hs.imp_right (Or.imp_left fun hs ↦ ⟨hs, hX s hs⟩)
  · exact (claim_seg2 hpa hpi hA hSs hRd hWr hs).monoR fun s hs ↦ hs.imp_right fun hs ↦ ⟨hs, hX s hs⟩
  · obtain ⟨σ', f, n, h1, h2, h3, h4, -, h5, h6⟩ := claimCut_sees ⟨hrdi, hI.env⟩ hpre hs
    exact ⟨σ', f, n, h1, fun r hr ↦ h2 r (hlive r hr), h3, h4, h5, h6⟩

end

end

#guard_axioms claim_seg1
#guard_axioms claim_seg2
#guard_axioms claimCut_sees
#guard_axioms claim_cut_read

end ProverAsm.Commit.X64.Keep
