module

public import ProverAsm.Commit.X64.Keep.PubHeap
public import ProverAsm.Commit.X64.Keep.SegBack
public import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# A sink call's precondition in a changed memory

A sink call waits while its memory changes: other calls take steps, or its own `Once::call` allocates the flags. This
module gives the call's precondition in the changed memory. The boundaries are in `Keep/PubBound.lean`.

- `mqP_ready`: a block at its first step in a state with the run invariant has its `MerklePreP`, is not done, and fits.
- `repP_shape`: the leaves' hasher, the cut and the size of the builder are the same in all configurations.
- `sinkCallAt_change`: the machine's part of the precondition in a changed memory.
- `claimCut_ret`: at the return of `Once::call` the call's own return address is as at the entry.
- `claimCut_call`: there the flags are allocated, only `Fresh` bytes were unmapped, and the machine's part of the
  precondition holds of the memory, for the runtime state that `Once::call` returned.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Bus.X64.Coarsen (usize_known)

@[expose] public section

/-! ## The model -/

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {first0 wt : Nat}
  {s s' : DataMem × (Claim → MLoc)}

/-- **A block at its first step is ready**: block `i` of the window of `wt` tasks from `first0`, its first row `fr`,
in a state `s'` with the run invariant. It has its precondition, is not done, and fits as in any memory `s.1` with the
sink's invariant. -/
theorem mqP_ready (hL : Layout p base uptr N cut Arena Free) (hN : N = 2 ^ cx.sh.h) (hw0 : 0 < wt) (hw : wt ∣ first0)
    (hI : MerkleInv p base units uptr N cut lh tabs Arena Free s.1)
    (hQ : MQP cx p base units uptr N cut lh tabs Arena Free first0 wt s') {i fr : Nat} (hi : i < wt)
    (hfr : fr / 2 ^ cx.sh.b = first0 + i) {blk : Nat → List K} {xs : List K} (hxs : xs = blk fr) {d1 : DataMem}
    {f1 : Nat} {y : MerkleConf} (hRy : RepP cx p base uptr N cut d1 Arena Free f1 s' y)
    (hy : AtStart (y.2 (fr / 2 ^ cx.sh.b))) :
    MerklePreP cx p base uptr N cut Arena Free wt blk fr xs s'.1 ∧ ¬ MerkleDone p s'.1 fr ∧
      ∀ n, MerkleFits p cx.sh.b fr n s.1 → MerkleFits p cx.sh.b fr n s'.1 := by
  obtain ⟨hI', d0, x, hR, hout, -⟩ := hQ
  have hst : AtStart (x.2 (fr / 2 ^ cx.sh.b)) :=
    (atStart_detP (d := s'.1) (ls := s'.2) (ls' := s'.2) hL hRy hR (lt_of_atStartP hRy hy)).mp hy
  have hiw : fr / 2 ^ cx.sh.b / wt = first0 / wt := by
    rw [hfr]; exact div_window hw0 hw (by omega) (by omega)
  have hlv := (inv_leaves hI').trans hN
  refine ⟨⟨hxs, d0, x, repP_canon (d := s'.1) (ls := s'.2) hR, hst, fun t ht ↦ hout t (by rwa [hiw] at ht)⟩,
    fun hdn ↦ ((merkleDoneP_iff_at hL hR hlv fr).mp hdn).2 hst, fun n hfit ↦ ?_⟩
  obtain ⟨a1, a2, a3, -, a5⟩ := hfit
  refine ⟨?_, a2, ?_, fun ho ↦ ?_, ?_⟩
  · rw [inv_rows hI']; rwa [inv_rows hI] at a1
  · rw [inv_leaves hI']; rwa [inv_leaves hI] at a3
  · rw [(len_of_onceP hL hR ho).2, hlv, ← G0_mul cx, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  · rw [inv_cut hI']; rwa [inv_cut hI] at a5

/-- **The builder's shape is the context's** in each configuration that memory represents. -/
theorem repP_shape {d0 : DataMem} {f0 : Nat} {x : MerkleConf}
    (hR : RepP cx p base uptr N cut d0 Arena Free f0 s x) :
    x.1.leaves = cx.lh ∧ x.1.cut = cx.sh.c ∧ x.1.numLeaves = 2 ^ cx.sh.h := by
  obtain ⟨-, _, _, _, _, hrun⟩ := repP_run hR
  exact ⟨hrun.inv.leaves, hrun.inv.cut, hrun.inv.numLeaves⟩

end

/-! ## The machine -/

/-- A word reads the same where two memories agree. -/
theorem word_same {d d' : DataMem} {q : BitVec 64}
    (h : ∀ i < 8, d'.get? (q + BitVec.ofNat 64 i) = d.get? (q + BitVec.ofNat 64 i)) : word d' q = word d q := by
  unfold word
  rw [loadInt_congr h]

/-- **The machine's part of a call's precondition in a changed memory `M'`**, for the runtime state `σ₁` there. The
call's stack stays data memory (`hs`), and its rows are the same (`hr`). `σ₁` has the heap's blocks live (`hl`) and owns
no byte of the stack, the rows or the job (`hown`). A block that the heap gained is off the stack and the rows
(`hb`). -/
theorem sinkCallAt_change [Kraken.Labels] {rt : Runtime} {S : Nat} {sink : Sink} {J : BitVec 64 → Prop}
    {H : DataMem → List (BitVec 64 × Nat)} {σ σ₁ : RtState} {first : Nat} {xs : List K} {m : MachineData}
    {M' : DataMem} (hc : SinkCallAt rt S sink J H σ first xs m)
    (hs : ∀ q, scratchRet m S q → (M'.get? q).isSome)
    (hr : ∀ q, InRange (reg m .rdx) (8 * xs.length) q → M'.get? q = m.dmem.get? q)
    (hrt : RtAt rt σ₁ M') (hl : ∀ b ∈ H M', b ∈ σ₁.live)
    (hown : ∀ q, scratchRet m S q ∨ InRange (reg m .rdx) (8 * xs.length) q ∨ J q → ¬ σ₁.own q)
    (hb : ∀ b ∈ H M', b ∈ H m.dmem ∨
      ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m S q ∨ InRange (reg m .rdx) (8 * xs.length) q)) :
    SinkCallAt rt S sink J H σ₁ first xs { m with dmem := M' } := by
  obtain ⟨⟨hst, -, -, -, -, hgo⟩, hrdi, hrsi, hrcx, hks, hdf, hal, hsJ, hJo, -, hoff, -, hrgot, hrJ, hrH, hHS⟩ := hc
  obtain ⟨hinv, hla, hgs⟩ := hrt
  have hrow : ∀ i < 8 * xs.length, InRange (reg m .rdx) (8 * xs.length) (off (reg m .rdx) i) :=
    fun _ hi ↦ ProverAsm.Runtime.inRange_add hi
  have hst' : StackOk { m with dmem := M' } S := by
    obtain ⟨h1, h2, -⟩ := hst
    refine ⟨h1, h2, fun i hi ↦ ?_⟩
    have hq : scratchRet m S (rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add hi
    exact hs _ hq
  have hks' : KsAt M' (reg m .rdx) xs := ⟨hks.1, ProverAsm.Runtime.bytesAt_congr hks.2 fun i hi ↦
    hr _ (hrow i (by rwa [ProverAsm.Contract.Commit.length_flatMap_toBytes] at hi))⟩
  exact ⟨⟨hst', hinv, hla, fun q hq ↦ hown q (.inl hq), hgs, hgo⟩, hrdi, hrsi, hrcx, hks', hdf, hal, hsJ,
    fun q hq ↦ ⟨hown q (.inr (.inr hq)), (hJo q hq).2⟩, hl, hoff, fun i hi ↦ hown _ (.inr (.inl (hrow i hi))), hrgot,
    hrJ, fun i hi b hbm hq ↦ (hb b hbm).elim (fun h ↦ hrH i hi b h hq) fun hn ↦ hn _ hq (.inr (hrow i hi)),
    fun b hbm q hq hs ↦ (hb b hbm).elim (fun h ↦ hHS b h q hq hs) fun hn ↦ hn q hq (.inl hs)⟩

/-! ## The return of `Once::call` -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
  {m : MachineData}

/-- **At the return of `Once::call`, the sink call's own return address is as at its entry `m`**: `absorb`'s frame at
its cut `cO`, after the return of `initialize`, holds it. -/
theorem claimCut_ret {ka ki Sc : Nat} {s : MachineState}
    (hs : ClaimCut rt S Sc σ0 st np up ups fp done first xs ka ki m s) :
    word s.data.dmem (rspOf m) = word m.dmem (rspOf m) := by
  obtain ⟨m1, ht, n, mi, -, -, hbk, hres⟩ := hs
  -- the return of `initialize` in the memory of the cut
  obtain ⟨g, hA⟩ := hres ⟨{ s.data with regs := s.data.regs.set64 .rsp (rspOf mi + 8#64) }, retOf mi⟩
    (hbk.ret_of rfl (by
      show (s.data.regs.set64 .rsp (rspOf mi + 8#64)).get64 .rsp = _
      rw [get64_set64_self]) (fun r hr ↦ get64_set64_ne _ _ (by rintro rfl; cases hr)) rfl rfl)
  have hreg := cO_regions hA
  have hE : (Absorb.cO.envAt ka g { s.data with regs := s.data.regs.set64 .rsp (rspOf mi + 8#64) }).regions =
      Absorb.cO.regions g := rfl
  have hb0 : (Absorb.cO.envAt ka g { s.data with regs := s.data.regs.set64 .rsp (rspOf mi + 8#64) }).regions[0]? =
      some (rspOf m1 - BitVec.ofNat 64 Absorb.fsz, Absorb.fsz + 8) := by rw [hE, hreg]; rfl
  have hu := usize_known hA.m hA.m hb0 (off := Absorb.fsz) (v := .var 16) (by decide) (by decide) (fun _ _ ↦ rfl)
  have hu' := ProverAsm.Bus.X64.UsizeAt.of_eq (d' := s.data.dmem) hu fun _ _ ↦ rfl
  rw [BitVec.sub_add_cancel] at hu'
  have hw : word s.data.dmem (rspOf m1) = g 16 := by
    rw [ProverAsm.Bus.X64.word_of_usizeAt hu', BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  have hr : g 16 = word m1.dmem (rspOf m1) := hA.fixed.ret
  rw [Sink.rspOf_tail ht] at hw hr
  rw [ht.1] at hr
  exact hw.trans hr

end

section
variable [Host] {rt : Runtime} {S Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx}

/-- **A sink call's precondition in the memory at the return of its `Once::call`**, entered at `m` from the runtime
state `σ₀`:

- the closure's environment word names the builder, at the entry;
- the flags are allocated, and each byte off the job's `Fresh` is still data memory;
- the machine's part of the precondition holds of the memory, for the state that `Once::call` returned. The call's rows
  are the same (`KeptCut`). The new block's bytes were the runtime's or not data memory (`cut_flags`), so the block is
  off the call's stack and its rows. -/
theorem claimCut_call (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hRI : ReadImage m0) {σp : RtState} {dp : MachineData}
    (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) {a : BitVec 64} {σ₀ : RtState} {k first : Nat}
    {xs : List K} {m : MachineData}
    (hpre : Sink.SinkCallPre rt Ss (keepSink m0) (readJobP cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (readHeap lanes m0 pin) σ₀ k first xs m)
    (hlive : ∀ r ∈ (pinRegions lanes m0 pin).tail, r ∈ σ₀.live) {b : Builder} {done : Nat → Bool} {Sc ka ki : Nat}
    {s : MachineState}
    (hcut : ClaimCut rt Ss Sc σ₀ b pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) m.dmem) done first xs ka ki m s)
    (hk : KeptCut (frameAt m0 1344) Ss σ₀ m s.data.dmem) :
    word m.dmem (reg m .rdi) = frameAt m0 1344 ∧ OnceDone (frameAt m0 1344) s.data.dmem ∧
      KeptOff (readJobP cx σ0 T sc lanes m0 msg pin a).Fresh m.dmem s.data.dmem ∧
      ∃ σ', SinkCallAt rt Ss (keepSink m0) (readJ m0 lanes pin) (readHeap lanes m0 pin) σ' first xs
          { m with dmem := s.data.dmem } ∧
        RtFresh (readJobP cx σ0 T sc lanes m0 msg pin a) σ' s.data.dmem := by
  have hpM := sinkCallPre_sub (readHeap_sub (lanes := lanes) (m0 := m0) (pin := pin)) hpre
  have hI := claimImage_of_readP h hRI hpM hlive
  obtain ⟨hrt, hrdi, hrsi, hrcx, hks, -, -, -, -, hdf, hal, hsJ, hJo, hHl, hoff, hrown, hrgot, hrJ, hrH, hfr, hHS⟩ :=
    id hpre
  have hrdi' : reg m .rdi = frameAt m0 296 := hrdi
  have hword : word m.dmem (reg m .rdi) = frameAt m0 1344 := by rw [hrdi']; exact hI.env
  -- no flags at the entry, so the call is one of `readJob`
  have hpre1 : Sink.SinkCallPre rt Ss (keepSink m0) (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) σ₀ k first xs m := by
    obtain ⟨g1, g2, g3, g4, g5, g6, ⟨hxs, d1, x1, hR1, hst1, hout⟩, g8⟩ := id hpM
    rcases hR1 with hR1 | hP1
    · exact ⟨g1, g2, g3, g4, g5, g6, ⟨hxs, d1, x1, hR1, hst1, hout⟩, g8⟩
    · exact absurd (pub_facts (layout_of_pin h hS hps) hP1).1 hk.1
  obtain ⟨σ', _, _, ⟨hrt', hl', hfr', hown'⟩, hkl, -⟩ := claimCut_sees ⟨hrdi', hI.env⟩ hpre1 hcut
  -- the flags' block, its bytes the runtime's or not data memory at the entry
  have hnone : flagsOf (frameAt m0 1344) m.dmem = none := by unfold flagsOf; exact ite_eq_right hk.1
  obtain ⟨f, _, n, hol, -, -, -, hnew⟩ := cut_flags hnone hcut
  rw [hword] at hol
  have hheap := heap_of_onceLock hol
  have ho : OnceDone (frameAt m0 1344) s.data.dmem := by
    have hmem : (f, n) ∈ merkleHeap (frameAt m0 1344) s.data.dmem := by
      rw [hheap]; exact List.mem_singleton_self _
    exact (mem_merkleHeap_iff.mp hmem).1
  -- a byte of data memory that is not the runtime's stays data memory
  have hmap : ∀ q, ¬ σ₀.own q → (m.dmem.get? q).isSome → (s.data.dmem.get? q).isSome := by
    obtain ⟨m1, ht, hb⟩ := id hcut
    obtain ⟨_, _, _, -, -, -, -, hunm, -⟩ := hb.runtime
    intro q h1 h2
    cases hd : s.data.dmem.get? q with
    | some _ => rfl
    | none =>
      rcases hunm q (by rw [hd]; rfl) with h3 | h3
      · exact absurd h3 h1
      · unfold Unm at h3
        rw [ht.1] at h3
        rw [Option.isNone_iff_eq_none.mp h3] at h2
        cases h2
  -- the call's stack and rows are data memory and not the runtime's
  have hstk : ∀ q, scratchRet m Ss q → ¬ σ₀.own q ∧ (m.dmem.get? q).isSome :=
    fun q hq ↦ ⟨hrt.2.2.2.1 q hq, mapped_of_scratchRet hrt.1 hq⟩
  have hrow : ∀ q, InRange (reg m .rdx) (8 * xs.length) q → ¬ σ₀.own q ∧ (m.dmem.get? q).isSome := fun q hq ↦ by
    refine ⟨?_, rows_mapped hks hq⟩
    have := hrown _ hq
    unfold off at this
    rwa [← eq_add_of_inRange hq] at this
  have hsame : ∀ q, InRange (reg m .rdx) (8 * xs.length) q → s.data.dmem.get? q = m.dmem.get? q := fun q hq ↦ by
    refine hk.2 q (ProverAsm.Runtime.Fragment.not_scratchRet_of_offStack hrt.1 hoff hq) (hrow q hq).1 (hrow q hq).2
      fun hl ↦ ?_
    have := hrJ _ hq
    unfold off at this
    rw [← eq_add_of_inRange hq] at this
    exact this (readJ_hdr (hdr_of_sub (o := mbFlagsPtr) (n := 20) (by decide) hl))
  refine ⟨hword, ho, fun q hq hm ↦ hmap q (fun hw ↦ hq (hfr q (.inl hw))) hm, σ', ?_, hfr'⟩
  have hc : SinkCallAt rt Ss (keepSink m0) (readJ m0 lanes pin) (readHeap lanes m0 pin) σ₀ first xs m :=
    ⟨hrt, hrdi, hrsi, hrcx, hks, hdf, hal, hsJ, hJo, hHl, hoff, hrown, hrgot, hrJ, hrH, hHS⟩
  refine sinkCallAt_change hc (fun q hq ↦ hmap q (hstk q hq).1 (hstk q hq).2) hsame hrt' (fun r hr ↦ ?_)
    (fun q hq ↦ hown' q (hq.imp_right fun hq ↦ hq.imp_right fun hq ↦ Or.inl hq)) fun r hr ↦ ?_
  · rcases List.mem_append.mp hr with hr | hr
    · exact hl' r hr
    · exact hkl r (hlive r hr)
  · rcases List.mem_append.mp hr with hr | hr
    · rw [hheap, List.mem_singleton] at hr
      subst hr
      refine Or.inr fun q hq hq' ↦ ?_
      have hq : InRange f n q := hq
      obtain ⟨h1, h2⟩ := hq'.elim (hstk q) (hrow q)
      have h3 := hnew _ hq
      rw [← eq_add_of_inRange hq] at h3
      rcases h3 with h3 | h3
      · exact h1 h3
      · rw [Option.isNone_iff_eq_none.mp h3] at h2; cases h2
    · exact Or.inl (List.mem_append_right _ hr)

end

end

#guard_axioms mqP_ready
#guard_axioms repP_shape
#guard_axioms sinkCallAt_change
#guard_axioms claimCut_ret
#guard_axioms claimCut_call

end ProverAsm.Commit.X64.Keep
