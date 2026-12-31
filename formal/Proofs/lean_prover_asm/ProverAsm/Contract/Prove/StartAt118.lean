module

public import ProverAsm.Contract.Prove.WarmEntry
public import ProverAsm.Contract.Prove.BuildEnds
public import ProverAsm.Contract.Prove.LateLink
import ProverAsm.Contract.Prove.ImageHere
import ProverAsm.Heavy

/-! # What the build's stages ask at 118, from the entry of `prove_execution`

`At118At.start_of` gives the start itself. Here are the other premises of `WarmStart.stage` and `WarmStartAt.stage`:

- `At118At.coldAt`: the process has no pool at 118 if it has none at the entry (`ColdAt`);
- `At118At.seedIn`: the transcript's seed (`SeedIn`);
- `At118At.layout_new`: no block of the layout is one of the trace's.

`ColdCaller` is what a first call of the process asks of the caller besides: its data are off the image. -/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverAsm.Contract.Transcript (piBytes)
open ProverAsm.Model.End (HeapBlock fieldOf)
open ProverAsm.Commit.X64.Keep (OffHeap)
open ProverX64V3Clmul.Shim.ProveExec (hF HeadRepr LayoutPre headPre_of headRepr_run)
open LeanVM.Prover LeanVM.Parameters LeanVM.Semantics LeanVM.Extraction LeanVM

@[expose] public section

/-- **What a call with no pool asks of the caller**: what the build reads through its arguments is off the image, and
the bytes that are read late are off the statics and the thread-locals that the code writes. -/
structure ColdCaller [Kraken.Labels] (tb : BitVec 64) (bl : List HeapBlock) (mx : MachineData) : Prop where
  reads : RegionsApart (imageList tb)
    (([(reg mx .rdx, 296), (reg mx .rcx, 24), (reg mx .rsi, 216)] : List (BitVec 64 × Nat)) ++ bl)
  late : RegionsApart (proveImage.writable ++ proveImage.cells tb) (lateObjs mx)

/-- **What is asked of a pool that is not set up at the entry** `mx`, beside `WarmBaseAt`: the process has none
(`ColdAt`), and the caller's data are off the image (`ColdCaller`). A pool that is ready asks nothing. -/
def PoolGiven [Kraken.Labels] (rt : Runtime) (σ : RtState) (tb : BitVec 64) (off : Nat) (bl : List HeapBlock)
    (mx : MachineData) (sc : Scratches) : Option Nat → Prop
  | none => True
  | some n => n < 2 ^ 64 ∧ ∃ line, sc = coldScratch tb off line ∧ ColdAt proveImage rt σ tb off line mx ∧
      ColdCaller tb bl mx

end

public section

private theorem prove_sub_list [Kraken.Labels] {tb : BitVec 64} : imageRegions proveImage tb ⊆ imageList tb :=
  fun _ hr ↦ (List.mem_append.mp hr).elim (fun h ↦ List.mem_append_left _ (prove_sub_all.all h))
    fun h ↦ List.mem_append_right _ (prove_sub_all.cells tb h)

/-- The addresses of the image's part that the build uses, from those of the whole image. -/
theorem ImageLink.prove [Kraken.Labels] {tb : BitVec 64} (h : ImageLink proveImageAll tb) :
    ImageLink proveImage tb where
  link := h.link.of_sub prove_sub_all
  cellsNoWrap r hr := h.cellsNoWrap r (prove_sub_all.cells tb hr)
  cellsGot r hr := h.cellsGot r (prove_sub_all.cells tb hr)
  cellsOff r hr c hc := h.cellsOff r (prove_sub_all.all hr) c (prove_sub_all.cells tb hc)
  cellsApart a ha b hb := h.cellsApart a (prove_sub_all.locals ha) b (prove_sub_all.locals hb)
  path := h.path

/-- The bytes that are read late do not wrap around: the program's IV is inside the program. -/
theorem lateObjs_noWrap [Kraken.Labels] {mx : MachineData} {σ : RtState} {S : Nat}
    (hobj : ∀ b ∈ ([(reg mx .rdi, 296), (reg mx .rsi, 216), (reg mx .rdx, 296), (reg mx .rcx, 24),
      (reg mx .r8, 48)] : List (BitVec 64 × Nat)), Mapped mx.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧
      ∀ i < b.2, ¬ σ.own (b.1 + BitVec.ofNat 64 i) ∧ ¬ scratchRet mx S (b.1 + BitVec.ofNat 64 i)) :
    ∀ r ∈ lateObjs mx, NoWrap r.1 r.2 := fun r hr ↦ by
  simp only [lateObjs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · have hn := (hobj (reg mx .rsi, 216) (by simp)).2.1
    unfold NoWrap at hn ⊢
    dsimp only at hn ⊢
    rw [ProverAsm.Statement.Commit.off, num_add (by omega)]
    omega
  · exact (hobj (reg mx .r8, 48) (by simp)).2.1

variable {cold : Option Nat} [Host] {Trace Block : Type} {XR : ExecRepr Trace Block} {rt : Runtime}
  {S T n nn unit cap off : Nat} {σ σ1 : RtState} {pool wp cell tb buf : BitVec 64} {R : BitVec 64 → Prop}
  {sc : Scratches} {mx d m1 : MachineData} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program}
  {bl ebl kbl : List HeapBlock} {ρ : Nat} {line : BitVec 64 × Nat}
  {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes Trace Block)} {ks : ProverAsm.Model.Orch.Blocks}

local notation "Hw" => warmHold σ tb T pool wp sc mx.dmem

/-- **A process with no pool at the entry has none at 118.** -/
theorem At118At.coldAt [CallShape]
    (hX : HeadRepr XR)
    (h : ProveExecutionHeldPre (warmHold σ tb 1 pool wp (coldScratch tb off line) mx.dmem) callRepr XR rt
      (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (himg : ∀ r ∈ imageList tb, ∀ q, InRange r.1 r.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (h1 : At118At (some n) rt (warmHold σ tb 1 pool wp (coldScratch tb off line) mx.dmem) mx (S + 8) σ 1 pool wp cell
      tb (coldScratch tb off line) mx d σ1 m1)
    (hc : ColdAt proveImage rt σ tb off line mx) (hl : ImageLink proveImage tb) :
    ColdAt proveImage rt σ1 tb off line m1 := by
  obtain ⟨a, B, hh, -, -⟩ := headPre_of hX h.1
  have key : ∀ q, InRegions (imageRegions proveImage tb) q → (mx.dmem.get? q).isSome ∧ ¬ σ.own q ∧
      (∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) ∧ ¬ scratchRet mx (S + hF.P + 8) q := fun q ⟨r, hr, hq⟩ ↦
    let ⟨h1, h2⟩ := hc.image r hr
    ⟨BarFix.mapped h1 hq, (h2 q hq).1, (h2 q hq).2, himg r (prove_sub_list hr) q hq⟩
  obtain ⟨bs, ⟨-, hat, -⟩, -⟩ := id h1.layout
  refine hc.later hl hat h1.held.threads.1 h1.warm.hole h1.warm.ready.tls (fun q hq ↦ ?_) fun q hq _ _ ↦ ?_
  · obtain ⟨k1, k2, k3, k4⟩ := key q hq
    obtain ⟨g1, g2, g3⟩ := h1.kept_off hX h k1 k2 k4
    exact ⟨g1, g2, g3 k3⟩
  · obtain ⟨k1, k2, -, k4⟩ := key q hq
    exact h1.kept_byte hh k1 k2 k4

/-- The seed's regions at 118 are the entry's bytes that are read late. -/
theorem At118At.seedRegions_eq {H : HoldSet} {me : MachineData}
    (h1 : At118At cold rt H me (S + 8) σ T pool wp cell tb sc mx d σ1 m1) :
    seedRegions (reg mx .r8) m1 = lateObjs mx := by
  obtain ⟨bs, -, -, -, hregs, -⟩ := id h1.layout
  have h12 : reg m1 .r12 = reg mx .rsi := (hregs (.r12, fun m ↦ reg m .rsi) (by simp [proveLayoutOfLoc])).trans
    (h1.head.args .rsi (by simp))
  unfold seedRegions lateObjs
  rw [h12]

/-- **The transcript's seed at 118**: the program's IV and the public input's bytes, as at the entry. -/
theorem At118At.seedIn [CallShape] (W : WarmBaseAt cold σ mx tb off nn unit R buf cap T pool wp cell sc)
    (h1 : At118At cold rt Hw mx (S + 8) σ T pool wp cell tb sc mx d σ1 m1) (hM : LateCaller σ mx)
    (hprog : callRepr.programAt mx.dmem (reg mx .rsi) program bl) {xi : PublicInput}
    (hpi : ∀ j < 6, fieldOf mx.dmem (reg mx .r8) j = (ProverAsm.Statement.publicInputWords xi).getD j 0)
    (hnw : ∀ r ∈ lateObjs mx, NoWrap r.1 r.2) :
    SeedIn (S + 8) σ1 T pool wp tb sc
      (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
      (publicInputDigest xi) (reg mx .r8) m1 := by
  obtain ⟨bs, hrt, -, -, hregs, hslots, -⟩ := id h1.layout
  have h12 : reg m1 .r12 = reg mx .rsi := (hregs (.r12, fun m ↦ reg m .rsi) (by simp [proveLayoutOfLoc])).trans
    (h1.head.args .rsi (by simp))
  have h8 : reg d .r8 = reg mx .r8 := h1.head.args .r8 (by simp)
  have e := h1.seedRegions_eq
  have m0 : (Statement.Commit.off (reg mx .rsi) 184, 32) ∈ lateObjs mx := List.mem_cons_self
  have m8 : (reg mx .r8, 48) ∈ lateObjs mx := List.mem_cons_of_mem _ List.mem_cons_self
  exact {
    slot := by
      have := hslots (frameAt d 472, 8, (reg d .r8).toNat) (by simp [proveLayoutOfLoc])
      rw [h8, show frameAt d 472 = frameAt m1 472 by unfold frameAt; rw [hrt.1]] at this
      exact this.2
    iv := by
      rw [h12]
      exact fun i hi ↦ (h1.late _ ⟨_, m0, inRange_offset
        (Nat.lt_of_lt_of_eq hi (ProverAsm.Commit.X64.Finish.length_digestBytes _))⟩).1.trans
          (iv_bytes hprog i hi)
    pi := fun i hi ↦ (h1.late _ ⟨_, m8, inRange_offset
      (ProverAsm.Commit.X64.Ood.Entry.piBytes_len _ ▸ hi)⟩).1.trans (pi_bytes (hM _ m8).1 hpi i hi)
    noWrap := by rw [e]; exact hnw
    off := by
      rw [e]
      intro q hq
      obtain ⟨-, k1, k2, k3, k4⟩ := h1.late q hq
      exact ⟨k1, fun hx ↦ (frameRegion_cases hx).elim k2 k3, fun hx ↦ k4 (h1.flat q (.inr (.inr (.inl hx))))⟩
    scratch := by
      rw [e]
      exact fun q hs hq ↦ (h1.late q hq).2.2.2.2 (regions_held W hs)
    offPool := by
      rw [e]
      exact fun b hb q hq hx ↦ (h1.late q ⟨b, hb, hq⟩).2.2.2.2 (shared_held W h1.held (late_shared hx)).1 }

/-- **No block of the layout is one of the trace's**, which were live at the entry. -/
theorem At118At.layout_new {a : BuildArgs}
    (h1 : At118At cold rt Hw mx (S + 8) σ T pool wp cell tb sc mx d σ1 m1)
    (hlay : a.layout = proveLayoutOfLoc.layoutRs d) (hla : LiveApart σ mx.dmem)
    (hold : ∀ b ∈ traceBlocks m1.dmem (Statement.Commit.off (proveBuildLoc.exec m1) 56), b ∈ σ.live) :
    ∀ b ∈ layoutBlocks a.layout m1.dmem (proveBuildLoc.layout m1),
      b ∉ traceBlocks m1.dmem (Statement.Commit.off (proveBuildLoc.exec m1) 56) := fun b hb ht ↦ by
  rw [hlay] at hb
  have h0 := inRange_self (a := b.1) (hla.2.2 b (hold b ht)).2.2.2.2.1
  exact h1.layout_old hold b.1 ⟨b, hb, h0⟩ ⟨b, ht, h0⟩

end

#guard_axioms At118At.coldAt
#guard_axioms At118At.seedIn
#guard_axioms At118At.layout_new

end ProverAsm.Contract.Prove.EntryImage
