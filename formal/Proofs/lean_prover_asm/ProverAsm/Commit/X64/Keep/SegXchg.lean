module

public import ProverAsm.Commit.X64.Keep.SegOnce
public import ProverAsm.Commit.X64.Absorb.AX

/-!
# A sink call's run to its claim's `xchgb`, its accesses confined

The part after the flags' `OnceLock` (`Keep/SegOnce.lean`): from `absorb`'s cut `cO` or `c13`, through the checks of the
flags' count and of the block's index, to the `xchgb` on the block's flag (`Absorb.cX`), or a stop. The `xchgb` is not
run.

- `claim_tail`: this part alone. It is `absorb`'s own code: it writes the stack only, and reads the stack, the builder's
  header and `memcpy`'s GOT slot (`prefixRd`). It adds no access to those of the run before it.
- `xchg_flag`: at `cX` the flags are allocated, and the machine is at an atomic access (`AtomicAt`) to one byte: the
  builder's flags' pointer, in the machine's memory there, plus the block's index, below the flags' count.
- `claim_xchg_read`: the run from the closure's entry to there for a call with the read bytes in its job, within
  `callRd` and `callWr`. The flag is that of block `first / 2 ^ b`, the model's.

The run is of one call, without steps of other calls. `callRd` and `callWr` bound its own accesses; the allocator's
effects are not in them. That they are apart from the flags, or from another call's accesses, is not stated.

When this call initializes the flags, the run is not one segment of `SinkCodeSteps`: there `Once::call` ends its
segment. `Keep/SegCut.lean` cuts it there.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn PO)
open ProverAsm.Commit.X64.Finish (AtF)

@[expose] public section

section
variable [Host] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}

/-- **From the claim's checks to the `xchgb`, confined**: from `cO` or `c13` in a call whose closure was entered at `m`,
each step within `Rd` and `Wr`, which hold `prefixRd` and the stack. -/
theorem claim_tail {Rd Wr : BitVec 64 → Prop} {ka : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka) {m m1 : MachineData}
    (ht : Sink.Tail m m1) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m1) (hS : Absorb.fsz ≤ S)
    (hRd : ∀ q, prefixRd S m q → Rd q) (hWr : ∀ q, scratchRet m S q → Wr q) {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtF ka m1 Absorb.fsz σ0 S (Xa m1 st np up ups fp) Absorb.cO
        (PO rt S σ0 m1 (Xa m1 st np up ups fp) (Xn m1 st np up ups) st fp done first xs) g s (rtRel σ0.own) ∨
      AtF ka m1 Absorb.fsz σ0 S (Xa m1 st np up ups fp) Absorb.c13
        (PO rt S σ0 m1 (Xa m1 st np up ups fp) (Xn m1 st np up ups) st fp done first xs) g s (rtRel σ0.own)) :
    Eventually (SegStepIn Host.exe rt Rd Wr) (fun s ↦ AtStop s ∨ ∃ g',
      AtF ka m1 Absorb.fsz σ0 S (Xa m1 st np up ups fp) Absorb.cX
        (Absorb.PX rt S σ0 m1 (Xa m1 st np up ups fp) (Xn m1 st np up ups) st fp done first xs) g' s
          (rtRel σ0.own)) s := by
  have hsr : ∀ q, scratchRet m1 S q → scratchRet m S q := fun q hq ↦ by
    unfold scratchRet at hq ⊢; rwa [Sink.rspOf_tail ht] at hq
  refine Absorb.claim_tailR (Absorb.liftL_seg (fun q hq ↦ hRd q ?_) fun q hq ↦ hWr q (hsr q hq)) hpa h hS hA
  rcases hq with hq | hq | hq
  · exact .inl (hsr q hq)
  · rw [ht.2.2.1] at hq; exact .inr (.inr (.inl hq))
  · exact .inr (.inr (.inr hq))

/-- **The byte of the claim's `xchgb`**: at `cX` in a call of `absorb` entered at `m1`, the builder at `p` (its RDI),
the flags are allocated, the block's index is below their count, and the machine is at an atomic access to the flag of
that index, at the flags' pointer that the machine's memory holds. -/
theorem xchg_flag {ka : Nat} (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    {m1 : MachineData} {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtF ka m1 Absorb.fsz σ0 S (Xa m1 st np up ups fp) Absorb.cX
      (Absorb.PX rt S σ0 m1 (Xa m1 st np up ups fp) (Xn m1 st np up ups) st fp done first xs) g s (rtRel σ0.own)) :
    let p := reg m1 .rdi
    let t := first / 2 ^ (g 25).toNat
    OnceDone p s.data.dmem ∧ t < flagsLen p s.data.dmem ∧
      AtomicAt Host.exe [(flagsPtr p s.data.dmem + BitVec.ofNat 64 t, 1)] s := by
  intro p t
  obtain ⟨⟨-, -, -, hon, -⟩, hidx, hlt, hu288, hu296, -⟩ := hA.p
  obtain ⟨σ, ⟨f, nf⟩, -, -, ⟨hw, -, -, -⟩, -, -, -, -⟩ := hon
  replace hidx : (g 27).toNat = t := hidx.trans (Nat.shiftRight_eq_div_pow _ _)
  have hptr : flagsPtr p s.data.dmem = g 26 := by
    show BitVec.ofNat 64 (wordOf s.data.dmem (off p 288) 8) = _
    rw [wordOf_of_usizeAt hu288, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hlen : flagsLen p s.data.dmem = (g 24).toNat := wordOf_of_usizeAt hu296
  have hbase : g 29 = g 26 + BitVec.ofNat 64 (g 27).toNat := by
    have hal := hA.m.aliases (.bin .add .W64 (.var 26) (.var 27)) 3 0 rfl
    rw [Env.base_eq (show (Absorb.cX.envAt ka g s.data).regions[3]? = some (g 29, 1) from rfl),
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at hal
    rw [← hal]
    show BinOp.apply .add .W64 (g 26) (g 27) = _
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨?_, by rw [hlen, ← hidx]; exact hlt, ?_⟩
  · have hw := hw.2
    unfold off at hw
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hw
    exact hw
  · obtain ⟨k', sz, e, r, h1, h2, h3, h4⟩ := xchg_atomic hpa hA
    refine ⟨k', _, sz, h1, h2, h3, _, List.mem_singleton_self _, rfl, h4.trans ?_⟩
    rw [hbase, hptr, hidx]

omit [Host] in
/-- The block's log in `absorb`: a block of `2 ^ b` rows of the builder's row bytes. -/
theorem blockLog_of {g : Nat → BitVec 64} {b : Nat} (hs : Absorb.Shape st xs g) (hb : Absorb.Block st first g)
    (h0 : 0 < st.leaves.rowBytes) (hlen : 8 * xs.length = 2 ^ b * st.leaves.rowBytes) : (g 25).toNat = b := by
  refine Nat.pow_right_injective (Nat.le_refl 2) ?_
  show 2 ^ (g 25).toNat = 2 ^ b
  rw [← hb.1, hs.2.2.1, hlen, Nat.mul_div_cancel _ h0]

variable {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {m0 : MachineData} {pin : JPins}

/-- **The byte of the claim's `xchgb` in a call of the sink** (`xchg_flag`), the builder at `p`, for the configuration
`x` that memory represents and a block of the codeword's rows: the flag of block `first / 2 ^ b`. -/
theorem xchg_flag_read (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {cx : Ctx}
    (hcx : KeepCtx cx T lanes m0 msg) {p' np' : BitVec 64} {uptr : Nat → BitVec 64} {N cut f0 : Nat}
    {Arena Free : BitVec 64 → Prop} {d0 : DataMem} {M : DataMem × (Claim → MLoc)} {x : MerkleConf}
    (hRep : Rep cx p' np' uptr N cut d0 Arena Free f0 M x) (hxs : xs = keepBlk T m0 msg first) {rt' : Runtime}
    {Ss ka : Nat} {σ₀ : RtState}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka) {m1 : MachineData}
    {p : BitVec 64} (hp : reg m1 .rdi = p) {g : Nat → BitVec 64} {s : MachineState}
    (hX : AtF ka m1 Absorb.fsz σ₀ Ss (Xa m1 x.1 np up ups fp) Absorb.cX
      (Absorb.PX rt' Ss σ₀ m1 (Xa m1 x.1 np up ups fp) (Xn m1 x.1 np up ups) x.1 fp done first xs) g s
        (rtRel σ₀.own)) :
    OnceDone p s.data.dmem ∧ first / 2 ^ cx.sh.b < flagsLen p s.data.dmem ∧
      AtomicAt Host.exe [(flagsPtr p s.data.dmem + BitVec.ofNat 64 (first / 2 ^ cx.sh.b), 1)] s := by
  -- the block's rows: `2 ^ b` of the builder's
  have hrb : x.1.leaves.rowBytes = 8 * rwOf m0 := by
    obtain ⟨B0, C, B, φ, hrun⟩ := hRep.2.2.2.2.2
    rw [hrun.inv.leaves, hcx.hlh]
    rfl
  have hxs : xs.length = 2 ^ keepLog T m0 * rwOf m0 := by
    rw [hxs]; simp [keepBlk, blockRows]
  have hlen : 8 * xs.length = 2 ^ cx.sh.b * x.1.leaves.rowBytes := by
    rw [hxs, hrb, hcx.hb, Nat.mul_left_comm]
  have h0 : 0 < x.1.leaves.rowBytes := by
    obtain ⟨-, -, -, h8, -⟩ := plan_vals h
    omega
  have hf := xchg_flag hpa hX
  rwa [hp, blockLog_of hX.p.1.2.1 hX.p.1.2.2.1 h0 hlen] at hf

/-- **The run of a call of the sink to its claim's `xchgb`**, the call's read bytes in its job, the calls of the C
library from a state `σ₀` of the pool's machine: `claim_first_read` and `claim_tail`, in any sets that hold `callRd` and
`callWr`. The machine reaches a stop, or `absorb`'s `cX`, at an atomic access to the flag of block
`first / 2 ^ b` of the builder. The `xchgb` is not run. `hlive` is as in `claim_first_read`. -/
theorem claim_xchg_read {Rd Wr : BitVec 64 → Prop} {kc ka ki kf Sc : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hR : ReadImage m0)
    {σp : RtState} {d : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp d)
    {cx : Ctx} (hcx : KeepCtx cx T lanes m0 msg) {a : BitVec 64} {Ss : Nat} (hb : rt.budget ≤ Sc)
    (hSs : OnceInit.initStack Sc + Absorb.fsz ≤ Ss) {σ σ₀ : RtState} {k first : Nat} {xs : List K} {m : MachineData}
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
      let fp := flagsOf p m.dmem
      let done := flagsDone p m.dmem
      Eventually (SegStepIn Host.exe (rt.at σ₀) Rd Wr) (fun s ↦ AtStop s ∨
        (∃ m1, Sink.Tail m m1 ∧ ∃ g, AtF ka m1 Absorb.fsz σ₀ Ss (Xa m1 x.1 pin.np pin.up pin.ups fp) Absorb.cX
          (Absorb.PX rt Ss σ₀ m1 (Xa m1 x.1 pin.np pin.up pin.ups fp) (Xn m1 x.1 pin.np pin.up pin.ups) x.1 fp done
            first xs) g s (rtRel σ₀.own)) ∧
        OnceDone p s.data.dmem ∧ t < flagsLen p s.data.dmem ∧
          AtomicAt Host.exe [(flagsPtr p s.data.dmem + BitVec.ofNat 64 t, 1)] s)
        ⟨m, (keepSink m0).entry⟩ := by
  have hpre := sinkCallPre_sees hpre hsees
  have hI := claimImage_of_read h hR hpre hlive
  have hpk := sinkCallPre_keep hpre
  obtain ⟨d0, x, hRep, hst, hA⟩ := apreW_of_sinkCall h hS hps hcx hpk hI
  have hrdi : reg m .rdi = frameAt m0 296 := hpre.2.1
  have hS' : Absorb.fsz ≤ Ss := Nat.le_trans (Nat.le_add_left _ _) hSs
  refine ⟨d0, x, hRep, hst, ?_⟩
  refine (claim_first (rt := rt.at σ₀) hpc (hpc.label (j := 0) rfl) hpa hpi hpf hpre.1.1
    (by rw [hrdi]; exact hI.envm) (by rw [hrdi]; exact noWrap_slot h (by decide) (by decide)) hA hb rfl hSs hRd
    hWr).bindR fun s hs ↦ ?_
  rcases hs with hs | ⟨m1, ht, g, hs⟩
  · exact .done _ (.inl hs)
  refine (claim_tail (rt := rt.at σ₀) hpa ht (hA m1 ht) hS' (fun q hq ↦ hRd q (.inr (.inl hq)))
    (fun q hq ↦ hWr q (.inl hq)) hs).monoR fun s hs ↦ hs.imp_right fun ⟨g, hX⟩ ↦ ⟨⟨m1, ht, g, hX⟩, ?_⟩
  have hp : reg m1 .rdi = frameAt m0 1344 := by rw [ht.2.2.1, hrdi]; exact hI.env
  exact xchg_flag_read h hcx hRep hpk.2.2.2.2.2.2.1.1 hpa hp hX

end

end

#guard_axioms claim_tail
#guard_axioms xchg_flag
#guard_axioms xchg_flag_read
#guard_axioms claim_xchg_read

end ProverAsm.Commit.X64.Keep
