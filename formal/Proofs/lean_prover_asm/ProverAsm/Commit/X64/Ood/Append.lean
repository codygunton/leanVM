module

public import ProverAsm.Commit.X64.Ood.EvalCall
public meta import ProverAsm.Commit.X64.Ood.Walks

/-!
# `ood_sample`'s append and claim: from `cW` to the stop (3748)

The walk `wW` stores the value's limbs in the 24 bytes after the proof's (region 1), the proof's new length at
`1216(%rsp)`, the claim at `2360(%rsp)` (the point's `Vec`, the offset `0`, the value) and the frame's slots from
`2192` to `2432`, and stops at 3748 with RSP, RBP and R13 as at the start. There `OodEnd` holds (`cW_run`): the
runtime as after code that dispatches since the start, which may have freed the proof's old block; the sponge that
observed the value; the proof's bytes and the value's in the block `pv`, grown from the old one (`Regrown`); the
claim's point the challenges in their fresh block, its value the value's bytes. That is `OodPost`. `OodMore` has the
copy of the commitment's `ProverData` at `2192`, `log_n` and the rate after it, the clear direction flag, the hole left
alone, and the live block of the proof.
-/

namespace ProverAsm.Commit.X64.Ood

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier (ProverStateAt VecHdr)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {sponge : Sponge} {proof : List UInt8}
  {buf : BitVec 64} {cap0 : Nat} {stack : List K} {m0 : MachineData}

/-- **A frame byte is none the pool reads at the start**, and none its threads may write. -/
theorem frame_noPR (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0)
    (hS8 : 8 ≤ S) {q : BitVec 64} (hq : Fragment.InFrag m0 2888 q) :
    ¬ (PoolReads pool wp T cell sc.tbs sc.off m0.dmem q ∨
      2 ≤ T ∧ LateMem σ0 T sc.tbs q) := by
  have hF := h.2.2.1
  intro hr
  rcases hr with (hr | ⟨i, hi, hc⟩) | hl
  · exact (hF.sharedApart.2.2.2.1 q (.inl hr)).2.2.2 ⟨_, List.mem_append_right _ List.mem_cons_self, hq⟩
  · exact (frame_facts h hS8 hq).2.2.2.2
      ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hc⟩
  · exact (pool_facts h (.inr hl)).2.2.2.2 ⟨_, List.mem_append_right _ List.mem_cons_self, hq⟩

end

/-- `OodPost` with the runtime's state `σ'` at the stop named (`oodPost_iff`). -/
@[expose] def OodPostAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ σ' : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (loc : OodLoc) (sponge : Sponge) (proof : List UInt8) (buf : BitVec 64) (cap0 : Nat)
    (stack : List K) (m m' : MachineData) : Prop :=
  let z := (sampledN sponge (loc.logN m)).1
  let value := mleK (Array.ofFn (n := 2 ^ loc.logN m) fun i ↦ stack.getD i.val 0) z
  ∃ ptr cap zp zcap, rspOf m' = rspOf m ∧ RegsAt loc.regs m m' ∧
    (∃ lines', DispatchRt rt σ σ' pool wp cell T sc [(buf, cap0)] lines' m m') ∧
    KeptOff (fun p ↦ RtMem σ T sc.lines m.dmem p ∨ InRange buf cap0 p) m.dmem m'.dmem ∧
    SameOutside m.dmem m'.dmem (fun p ↦ DispatchMem S σ pool wp T sc m p ∨
      InRegions [(loc.ps m, 288), (buf, cap0), (loc.claim m, stackClaimBytes)] p ∨ InRegions (loc.frame m) p) ∧
    ProverAsm.Statement.Transcript.X64.StateAt m'.dmem (loc.ps m)
      (ProverAsm.Statement.Transcript.observed (sampledN sponge (loc.logN m)).2 value) ∧
    ProofBytesAt m'.dmem (loc.ps m) ptr (proof ++ value.toBytes) ∧ UsizeAt m'.dmem (off (loc.ps m) 240) cap ∧
    Regrown S σ σ' T sc.lines m m' (buf, cap0) (ptr, cap) ∧
    VecAt m'.dmem (loc.claim m) zp z.length ∧ BytesAt m'.dmem zp (z.flatMap E.toBytes) ∧
    UsizeAt m'.dmem (loc.claim m) zcap ∧ Fresh S σ σ' m m' zp (24 * zcap) ∧
    UsizeAt m'.dmem (off (loc.claim m) 24) 0 ∧ BytesAt m'.dmem (off (loc.claim m) 32) value.toBytes

theorem oodPost_iff [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64}
    {sc : Scratches} {loc : OodLoc} {sponge : Sponge} {proof : List UInt8} {buf : BitVec 64} {cap0 : Nat}
    {stack : List K} {m m' : MachineData} : OodPost rt S σ T pool wp cell sc loc sponge proof buf cap0 stack m m' ↔
      ∃ σ', OodPostAt rt S σ σ' T pool wp cell sc loc sponge proof buf cap0 stack m m' := .rfl

/-- **What `ood_sample` leaves for the code after it, and `OodPost` does not say**, from its start `m0` to its stop `d`,
the runtime there at `σ'`:

- `data`, `logN`, `rate`: `pcs::Committed` at `2192(%rsp)`: the 168 bytes of the `ProverData` at `2720`, `log_n` and
  `log_inv_rate`. The opening reads them there;
- `df`: the direction flag is clear;
- `hole`: the hole is left alone;
- `ps`: the `ProverState` with its heap: the proof's block is live, also if it did not move, and the openings' `Vec` is
  still empty. -/
structure OodMore (σ' : RtState) (sponge : Sponge) (proof : List UInt8) (stack : List K) (m0 d : MachineData) :
    Prop where
  data : ∀ i < 168,
    d.dmem.get? (frameAt m0 2192 + BitVec.ofNat 64 i) = m0.dmem.get? (frameAt m0 2720 + BitVec.ofNat 64 i)
  logN : WordAt d.dmem (frameAt m0 2416) 8 (frameWord m0 120)
  rate : WordAt d.dmem (frameAt m0 2424) 8 (frameWord m0 136)
  df : d.df = false
  hole : HoleKept m0 d
  ps : ∃ pv p, ProverStateAt σ' d.dmem (proveOodLoc.ps m0)
    (ProverAsm.Statement.Transcript.observed (zOf sponge m0).2 (valOf sponge stack m0))
    (proof ++ (valOf sponge stack m0).toBytes) [] ⟨pv, ⟨0, p⟩, []⟩

/-- **The proof's block at the stop**, by the words of its `Vec` in the `ProverState` at `960(%rsp)`. -/
@[expose] def proofBlockOf (m0 : MachineData) (d : DataMem) : BitVec 64 × Nat :=
  (BitVec.ofNat 64 (wordOf d (off (frameAt m0 960) 248) 8), wordOf d (off (frameAt m0 960) 240) 8)

/-- **The block of the claim's point at the stop**, by the words of its `Vec` in the claim at `2360(%rsp)`. -/
@[expose] def claimBlockOf (m0 : MachineData) (d : DataMem) : BitVec 64 × Nat :=
  (BitVec.ofNat 64 (wordOf d (off (frameAt m0 2360) 8) 8), 24 * wordOf d (frameAt m0 2360) 8)

/-- **The two blocks that `ood_sample` leaves are no scratch line of the end, and share no byte**: the runtime goes from
`σ` to `σ'` with the scratches' lines `lines'` at the end. -/
@[expose] def OodBlocks [Kraken.Labels] (rt : Runtime) (σ σ' : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (buf : BitVec 64) (cap0 : Nat) (m0 d : MachineData) : Prop :=
  ∃ lines', DispatchRt rt σ σ' pool wp cell T sc [(buf, cap0)] lines' m0 d ∧
    Keep.OffLines T lines' (claimBlockOf m0 d.dmem) ∧ Keep.OffLines T lines' (proofBlockOf m0 d.dmem) ∧
    ∀ q, InRange (proofBlockOf m0 d.dmem).1 (proofBlockOf m0 d.dmem).2 q →
      ¬ InRange (claimBlockOf m0 d.dmem).1 (claimBlockOf m0 d.dmem).2 q

/-- `OodPost`, `OodMore` and `OodBlocks` for one state of the runtime. -/
@[expose] def OodEnd [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (sponge : Sponge) (proof : List UInt8) (buf : BitVec 64) (cap0 : Nat) (stack : List K)
    (m m' : MachineData) : Prop :=
  ∃ σ', OodPostAt rt S σ σ' T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m m' ∧
    OodMore σ' sponge proof stack m m' ∧ OodBlocks rt σ σ' T pool wp cell sc buf cap0 m m'

theorem OodEnd.post [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64}
    {sc : Scratches} {sponge : Sponge} {proof : List UInt8} {buf : BitVec 64} {cap0 : Nat} {stack : List K}
    {m m' : MachineData} (h : OodEnd rt S σ T pool wp cell sc sponge proof buf cap0 stack m m') :
    OodPost rt S σ T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m m' :=
  oodPost_iff.mpr (h.imp fun _ h => h.1)

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {sponge : Sponge} {proof : List UInt8}
  {buf : BitVec 64} {cap0 : Nat} {stack : List K} {m0 : MachineData}

/-- **The copy at `wW`'s leaf.** -/
theorem cW_copy (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0)
    (hS8 : 8 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutO S σ0 pool wp T sc buf cap0 m0) (fun _ _ => False) cW
      (PW rt S σ0 T pool wp cell sc sponge proof buf cap0 stack m0) g st (rl1 σ0 T sc buf cap0))
    {d : MachineData} (hm : Match (cW.envAt k g st.data) wW.S0 d) : (∀ i < 168,
      d.dmem.get? (frameAt m0 2192 + BitVec.ofNat 64 i) = m0.dmem.get? (frameAt m0 2720 + BitVec.ofNat 64 i)) ∧
      WordAt d.dmem (frameAt m0 2416) 8 (frameWord m0 120) ∧ WordAt d.dmem (frameAt m0 2424) 8 (frameWord m0 136) := by
  obtain ⟨_, _, _, _, _, _, -, -, -, -, h26, -⟩ := hA.p
  obtain ⟨hw1, hw2, hw3⟩ := wW_copy
  have hF := h.2.2.1
  have hnwF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  have hfbN := Fragment.fragBase_toNat hF.1
  have h8 := hF.1
  set env := cW.envAt k g st.data with henv
  have h0 : env.regions[0]? = some (Fragment.fragBase m0, 2896) := Fragment.region0 hA (size := 2888) rfl st.data
  have hb0 : env.base 0 = Fragment.fragBase m0 := Env.base_eq h0
  have hN : ∀ o < 2888, (rspOf m0 + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat + o := fun o ho =>
    toNat_add_ofNat _ _ (by omega)
  have hfr : ∀ o < 2888, Fragment.InFrag m0 2888 (rspOf m0 + BitVec.ofNat 64 o) := fun o ho => by
    unfold Fragment.InFrag
    rw [inRange_iff (n := 2888 + 8) (x := Fragment.fragBase m0) hF.noWrap, hfbN, hN o ho]
    omega
  -- a frame byte that the way to the append did not write
  have hst : ∀ o < 2888, ((8 ≤ o ∧ o < 320) ∨ 2720 ≤ o) →
      st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 o) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 o) :=
    fun o ho hr => hA.frame _ fun hw => by
      rcases hw with ⟨q, hq, b, sz, hb, hlo, hhi⟩ | hw | hw | hw
      · simp only [cW, dirtyM, dirtyS, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;>
        · rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, -⟩ := hb
          rw [hN o ho, hfbN] at hlo hhi
          dsimp only at hlo hhi
          omega
      · exact hw
      · exact hw.2 ⟨_, List.mem_cons_self, hfr o ho⟩
      · exact not_none_of_some (frame_facts h hS8 (hfr o ho)).1 hw
  have hwr : ∀ {o : Nat} {v : Sym} (_ : o + 8 ≤ 2896), (∀ i < 8, findWrite 0 (o + i) wW.S0.mem = some (v, i)) →
      ∀ i < 8, d.dmem.get? (Fragment.fragBase m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
        some (byteOf (v.eval env) i) := fun hle hw i hi => by
    have := hm.bytesAt_write h0 hle hw i (by simpa using hi)
    simpa using this
  have hword : ∀ {o : Nat} {x : BitVec 64}, 8 ≤ o → o + 8 ≤ 2896 →
      (∀ i < 8, d.dmem.get? (Fragment.fragBase m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = some (byteOf x i)) →
      WordAt d.dmem (frameAt m0 (o - 8)) 8 x.toNat := fun {o x} h1 h2 hb => by
    refine ProverAsm.Transcript.X64Tier.wordAt_of_bytes fun i hi => ?_
    have := hb i hi
    rwa [Fragment.fragBase_add m0 h1] at this
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · have h1 := hwr (o := 2200 + 8 * (i / 8)) (by omega) (hw1 (i / 8) (by omega)) (i % 8) (Nat.mod_lt _ (by decide))
    have hsrc := hst (2720 + i) (by omega) (.inr (by omega))
    have hsome := (frame_facts h hS8 (hfr (2720 + i) (by omega))).1
    show d.dmem.get? (rspOf m0 + BitVec.ofNat 64 2192 + BitVec.ofNat 64 i) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 2720 + BitVec.ofNat 64 i)
    rw [Fragment.fragBase_add m0 (j := 2200 + 8 * (i / 8)) (by omega), addr_add,
      show 2200 + 8 * (i / 8) - 8 + i % 8 = 2192 + i by omega] at h1
    rw [addr_add, addr_add, h1]
    show some (byteOf (env.load 0 (2728 + 8 * (i / 8)) 8) (i % 8)) = _
    rw [byteOf_load (Nat.mod_lt _ (by decide)) (by decide), hb0, ← addr_add,
      Fragment.fragBase_add m0 (j := 2728 + 8 * (i / 8)) (by omega), addr_add,
      show 2728 + 8 * (i / 8) - 8 + i % 8 = 2720 + i by omega]
    show some ((st.data.dmem.get? _).getD 0) = _
    rw [hsrc]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
    rw [hx]
    rfl
  · have h1 := hword (o := 2424) (by decide) (by decide) (hwr (by decide) hw2)
    have h2 : WordAt m0.dmem (frameAt m0 120) 8 (g 18).toNat := by
      refine ProverAsm.Transcript.X64Tier.wordAt_of_bytes fun i hi => ?_
      have hk := hA.m.known ⟨0, 128, 8, .var 18⟩ List.mem_cons_self i hi
      rw [show (cW.envAt k g st.data).base 0 = Fragment.fragBase m0 from hb0, ← addr_add,
        Fragment.fragBase_add m0 (j := 128) (by decide), addr_add] at hk
      show m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 120 + BitVec.ofNat 64 i) = _
      rw [addr_add, ← hst (120 + i) (by omega) (.inl (by omega))]
      exact hk
    have e : (g 18).toNat = frameWord m0 120 := h2.2.symm
    rw [← e]
    exact h1
  · have h1 := hword (o := 2432) (by decide) (by decide) (hwr (by decide) hw3)
    have e : (g 26).toNat = frameWord m0 136 := by
      rw [h26, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (wordOf_lt_pow _ _ 8)
    rw [← e]
    exact h1

/-- **`wW` to the stop**: from the append `cW`, the run reaches directive 3748 with `OodEnd`. -/
theorem cW_run (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0)
    (hS8 : 8 ≤ S) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutO S σ0 pool wp T sc buf cap0 m0) (fun _ _ => False) cW
      (PW rt S σ0 T pool wp cell sc sponge proof buf cap0 stack m0) g st (rl1 σ0 T sc buf cap0)) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 3748) ∧
      OodEnd rt S σ0 T pool wp cell sc sponge proof buf cap0 stack m0 st'.data) st := by
  refine At2.walk (cuts := cuts) (jt := jt) hp hA wW ⟨trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => .done _ ⟨hpc, ?_⟩, trivial⟩
  obtain ⟨σ, lines, p, zcap, zp, pv, ⟨hD, hps, hroom, hrg, hbo, hpr, ⟨dz, hv, hzc, hzp, hag⟩, hfr, hll, hhole⟩, h24,
    h27, h25, h26, hlimbs, hdfW⟩ := hA.p
  obtain ⟨-, -, hF, hRt, -, -, -, -, -, -, -, -, -, -, -, -, hlive0, -, -, -, -, -, -, -, -, -, -⟩ := id h
  obtain ⟨hrbp, hr13, hrsp, hwW⟩ := wW_ok
  obtain ⟨hwV, hwL, hwC⟩ := wW_writes
  have hstk : StackOk m0 S := hRt.1
  have hnwF : NoWrap (rspOf m0) 2888 := hF.2.1
  have hrN := (rspOf m0).isLt
  have hfbN := Fragment.fragBase_toNat hF.1
  have hfa : ∀ o, o < 2888 → (frameAt m0 o).toNat = (rspOf m0).toNat + o := fun o ho =>
    toNat_add_ofNat _ _ (by unfold NoWrap at hnwF; omega)
  -- a frame slot by its addresses
  have hfr_iff : ∀ {o n : Nat} {a : BitVec 64}, o + n ≤ 2888 →
      (InRange (frameAt m0 o) n a ↔ (rspOf m0).toNat + o ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + o + n) :=
    fun {o n a} hon => by
      by_cases hn : n = 0
      · subst hn
        exact ⟨fun h => absurd h (Nat.not_lt_zero _), fun h => by omega⟩
      · rw [inRange_iff (by rw [hfa o (by omega)]; unfold NoWrap at hnwF; omega), hfa o (by omega)]
  set env := cW.envAt k g st.data with henv
  have h0 : env.regions[0]? = some (Fragment.fragBase m0, 2896) := Fragment.region0 hA (size := 2888) rfl st.data
  have hb0 : env.base 0 = Fragment.fragBase m0 := Env.base_eq h0
  have h1 : env.regions[1]? = some (g 27, 24) := by
    show (cW.regions g)[1]? = _
    rw [Cut.regions_get]
    rfl
  have hb1 : env.base 1 = pv.ptr + BitVec.ofNat 64 proof.length := (Env.base_eq h1).trans h27
  have hk : Kept st.data.dmem s.data.dmem := hm.kept_ro hA.wf
  have hs := hm.sameOutside_within hA.wf hwW
  -- the proof's block
  have hpvb : pv.block 1 = [(pv.ptr, 1 * pv.cap.toNat)] :=
    ProverAsm.Transcript.X64Tier.VecHdr.block_of_lt (n := 0) (by omega)
  have hbl := hps.2.1.2.1 _ (by rw [hpvb]; exact List.mem_singleton_self _)
  rw [Nat.one_mul] at hbl
  have hnwB : NoWrap pv.ptr pv.cap.toNat := hbl.2.2
  have hliveB := hD.1.2.1.2.2 _ hbl.1
  have hψ : ∀ a, InRange (pv.ptr + BitVec.ofNat 64 proof.length) 24 a → InRange pv.ptr pv.cap.toNat a := by
    intro a ha
    have hpN : (pv.ptr + BitVec.ofNat 64 proof.length).toNat = pv.ptr.toNat + proof.length :=
      toNat_add_ofNat _ _ (by unfold NoWrap at hnwB; omega)
    rw [inRange_iff (by rw [hpN]; unfold NoWrap at hnwB; omega), hpN] at ha
    rw [inRange_iff hnwB]
    omega
  have hBF : ∀ a, InRange pv.ptr pv.cap.toNat a → ¬ Fragment.InFrag m0 2888 a := fun a ha =>
    (byteOk_off h hS8 (hbo a ha).2).1
  -- the walk's writes
  have hWc : ∀ a, InLim env limW a → InRange (frameAt m0 1216) 8 a ∨ InRange (frameAt m0 2192) 240 a ∨
      InRange (pv.ptr + BitVec.ofNat 64 proof.length) 24 a := by
    rintro a ⟨q, hq, hrest⟩
    simp only [limW, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact .inl (slot_of_inLim (o := 1216) (n := 8) hF.1 hnwF h0 (by decide) ⟨_, List.mem_singleton_self _, hrest⟩)
    · exact .inr (.inl (slot_of_inLim (o := 2192) (n := 240) hF.1 hnwF h0 (by decide)
        ⟨_, List.mem_singleton_self _, hrest⟩))
    · obtain ⟨b, sz, hb, hlo, hhi⟩ := hrest
      rw [h1, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have hnw1 : NoWrap (g 27) 24 := hA.wf.noWrap 1 _ _ h1
      refine .inr (.inr ?_)
      rw [← h27, inRange_iff hnw1]
      exact ⟨by simpa using hlo, hhi⟩
  have hWF : ∀ a, InRange (frameAt m0 1216) 8 a ∨ InRange (frameAt m0 2192) 240 a →
      Fragment.InFrag m0 2888 a := by
    rintro a (ha | ha)
    · exact hF.inFrag_slot (o := 1216) (n := 8) (by decide) ha
    · exact hF.inFrag_slot (o := 2192) (n := 240) (by decide) ha
  -- a frame byte the walk does not write
  have hnotW : ∀ a, Fragment.InFrag m0 2888 a →
      ¬ ((rspOf m0).toNat + 1216 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 1224) →
      ¬ ((rspOf m0).toNat + 2192 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 2432) → ¬ InLim env limW a :=
    fun a hfr hn1 hn2 hw => by
      rcases hWc a hw with h' | h' | h'
      · exact hn1 ((hfr_iff (by decide)).mp h')
      · exact hn2 ((hfr_iff (by decide)).mp h')
      · exact hBF a (hψ a h') hfr
  have hfrA : ∀ {o n : Nat} {a : BitVec 64}, o + n ≤ 2888 → InRange (frameAt m0 o) n a →
      Fragment.InFrag m0 2888 a := fun hon ha => hF.inFrag_slot hon ha
  -- the bytes the walk writes, as the leaf gives them
  have hwr : ∀ {r o b sz} {v : Sym} (_ : env.regions[r]? = some (b, sz)) (_ : o + 8 ≤ sz),
      (∀ i < 8, findWrite r (o + i) wW.S0.mem = some (v, i)) →
      ∀ i < 8, s.data.dmem.get? (b + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = some (byteOf (v.eval env) i) :=
    fun hb hle hw i hi => by
      have := hm.bytesAt_write hb hle hw i (by simpa using hi)
      simpa using this
  -- the point's `Vec`, as at `cW`
  have hsdz : SameOutside dz st.data.dmem
      (fun q => ¬ (InRange (frameAt m0 320) 24 q ∨ InRange (BitVec.ofNat 64 zp) (24 * zcap) q)) :=
    fun q hq => hag q (Classical.not_not.mp hq)
  obtain ⟨cap', ptr', hcapZ, hptrZ, hlenZ, hleZ, h63Z, hp0Z, hpaZ, hnwZ, hbyZ⟩ := vecEAt_bytes hv
  have hcapE : cap' = zcap := (Bus.X64.wordAt_of_usizeAt hcapZ).2.symm.trans hzc.2
  have hptrE : ptr' = zp := (Bus.X64.wordAt_of_usizeAt hptrZ).2.symm.trans hzp.2
  subst hcapE hptrE
  have hw320 : ∀ {o v : Nat}, o + 8 ≤ 24 → WordAt dz (frameAt m0 320 + BitVec.ofNat 64 o) 8 v →
      WordAt st.data.dmem (frameAt m0 320 + BitVec.ofNat 64 o) 8 v := fun {o v} ho hwv =>
    ProverAsm.Transcript.X64Tier.WordAt.keep hwv hsdz fun i hi hR => hR (.inl (by
      rw [addr_add]; exact ProverAsm.Transcript.X64Tier.inRange_add _ (by omega)))
  have hcapW : WordAt st.data.dmem (frameAt m0 320 + BitVec.ofNat 64 0) 8 cap' :=
    hw320 (by decide) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hzc)
  have hptrW : WordAt st.data.dmem (frameAt m0 320 + BitVec.ofNat 64 8) 8 ptr' := hw320 (by decide) hzp
  have hlenW : WordAt st.data.dmem (frameAt m0 320 + BitVec.ofNat 64 16) 8 (zOf sponge m0).1.length :=
    hw320 (by decide) (Bus.X64.wordAt_of_usizeAt hlenZ)
  have hload : ∀ {o v : Nat}, o + 8 ≤ 24 → WordAt st.data.dmem (frameAt m0 320 + BitVec.ofNat 64 o) 8 v →
      env.load 0 (328 + o) 8 = BitVec.ofNat 64 v := fun {o v} _ hwv => by
    refine ProverAsm.Transcript.X64Tier.load_of_wordAt ?_
    rw [hb0, Fragment.fragBase_add m0 (j := 328 + o) (by omega), show 328 + o - 8 = 320 + o by omega]
    show WordAt st.data.dmem (off (rspOf m0) (320 + o)) 8 v
    rw [← off_add]
    exact hwv
  -- the regions `OodPost` lets change
  have hTps : ∀ a, InRange (proveOodLoc.ps m0) 288 a → InRegions [(proveOodLoc.ps m0, 288), (buf, cap0),
      (proveOodLoc.claim m0, stackClaimBytes)] a := fun a ha => ⟨_, List.mem_cons_self, ha⟩
  have hTcl : ∀ a, InRange (proveOodLoc.claim m0) stackClaimBytes a → InRegions [(proveOodLoc.ps m0, 288),
      (buf, cap0), (proveOodLoc.claim m0, stackClaimBytes)] a := fun a ha =>
    ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ha⟩
  have hTfr : ∀ {o n : Nat}, (o, n) ∈ ([(320, 24), (480, 40), (1344, 24), (2192, 168), (2416, 16)] :
      List (Nat × Nat)) → ∀ a, InRange (frameAt m0 o) n a → InRegions (proveOodLoc.frame m0) a := fun hon a ha =>
    ⟨_, List.mem_map.mpr ⟨_, hon, rfl⟩, ha⟩
  have hTbo : ∀ a, InRange pv.ptr pv.cap.toNat a → DispatchMem S σ0 pool wp T sc m0 a ∨
      InRegions [(proveOodLoc.ps m0, 288), (buf, cap0), (proveOodLoc.claim m0, stackClaimBytes)] a := fun a ha => by
    rcases (hbo a ha).2 with (h1 | h1) | h1 | h1
    · exact .inl (.inr (.inl h1))
    · exact .inl (.inr (.inr (.inr (.inr (scratchFree_of_blocks h1)))))
    · exact .inl (.inr (.inr (.inl h1)))
    · exact .inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h1⟩
  -- the value's bytes, the limbs'
  have hvlen : (valOf sponge stack m0).toBytes.length = 24 := by
    simp [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
  have hlimbJ : ∀ j < 3, ∀ i < 8, byteOf (g (20 + j)) i = (valOf sponge stack m0).toBytes.getD (8 * j + i) 0 := by
    intro j hj i hi
    have hl := hlimbs i hi
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · simpa using hl.1
    · simpa using hl.2.1
    · simpa using hl.2.2
  -- frame addresses
  have hoff : ∀ o i, o + i < 2888 → (frameAt m0 o + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat + o + i :=
    fun o i h' => by
      rw [toNat_add_ofNat _ _ (by rw [hfa o (by omega)]; unfold NoWrap at hnwF; omega), hfa o (by omega)]
  -- the claim's words
  have hclaimW : ∀ j < 7, ∀ i < 8, s.data.dmem.get? (frameAt m0 2360 + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i) =
      some (byteOf ((claimS.getD j (.lit 0)).eval env) i) := fun j hj i hi => by
    have := hwr h0 (o := 2368 + 8 * j) (by omega) (hwC j hj) i hi
    rw [Fragment.fragBase_add m0 (j := 2368 + 8 * j) (by omega), show 2368 + 8 * j - 8 = 2360 + 8 * j by omega]
      at this
    rwa [show frameAt m0 2360 + BitVec.ofNat 64 (8 * j) = off (rspOf m0) (2360 + 8 * j) from off_add _ _ _]
  have hcw : ∀ {j : Nat} {v : Nat}, j < 7 → (claimS.getD j (.lit 0)).eval env = BitVec.ofNat 64 v → v < 2 ^ 64 →
      UsizeAt s.data.dmem (frameAt m0 2360 + BitVec.ofNat 64 (8 * j)) v := fun {j v} hj hv hlt => by
    have := Bus.X64.usizeAt_of_bytes (d := s.data.dmem) (a := frameAt m0 2360 + BitVec.ofNat 64 (8 * j))
      (x := BitVec.ofNat 64 v) fun i hi => by rw [hclaimW j hj i hi, hv]
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
  -- the bytes the walk keeps
  have hkF : ∀ o i, o + i < 2888 → (o + i < 1216 ∨ (1224 ≤ o + i ∧ o + i < 2192) ∨ 2432 ≤ o + i) →
      ¬ InLim env limW (frameAt m0 o + BitVec.ofNat 64 i) := fun o i hoi hn => by
    have hfr : Fragment.InFrag m0 2888 (frameAt m0 o + BitVec.ofNat 64 i) := by
      rw [Fragment.InFrag, inRange_iff (n := 2888 + 8) (x := Fragment.fragBase m0) hF.noWrap, hfbN, hoff o i hoi]
      omega
    refine hnotW _ hfr ?_ ?_ <;> rw [hoff o i hoi] <;> omega
  have hkB : ∀ q, InRange pv.ptr pv.cap.toNat q → ¬ InRange (pv.ptr + BitVec.ofNat 64 proof.length) 24 q →
      ¬ InLim env limW q := fun q hq hn hw => by
    rcases hWc q hw with h' | h' | h'
    · exact hBF q hq (hWF q (.inl h'))
    · exact hBF q hq (hWF q (.inr h'))
    · exact hn h'
  have hbufF : Apart buf cap0 (Fragment.fragBase m0) 2896 := hF.stackOffLive _ hlive0
  have hnwBuf : NoWrap buf cap0 := (hRt.2.2.1.2.2 _ hlive0).2.1
  have hlenLt : proof.length + 24 < 2 ^ 64 := by have := hliveB.2.2.2; omega
  have hcl0 : UsizeAt s.data.dmem (proveOodLoc.claim m0) cap' := by
    have := hcw (j := 0) (by decide) (hload (o := 0) (by decide) hcapW) (by omega)
    rwa [show 8 * 0 = 0 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  -- the sponge's state
  have hFs : ProverAsm.Statement.Transcript.X64.StateAt s.data.dmem (proveOodLoc.ps m0)
      (ProverAsm.Statement.Transcript.observed (zOf sponge m0).2 (valOf sponge stack m0)) := by
    refine ProverAsm.Transcript.X64Tier.FsAt.keep hps.1 hs fun i hi => ?_
    have hi' : i < 240 := hi
    exact hkF 960 i (by omega) (by omega)
  -- the proof's bytes and the value's
  have hPB : ProofBytesAt s.data.dmem (proveOodLoc.ps m0) pv.ptr (proof ++ (valOf sponge stack m0).toBytes) := by
    obtain ⟨⟨wcap, wptr, wlen, -⟩, -, hpb⟩ := hps.2.1
    refine ⟨pv.cap.toNat, ?_, ?_, ?_, by rw [List.length_append, hvlen]; exact hroom, Nat.lt_trans hliveB.2.2.2.1 (by decide), hliveB.2.2.1,
      by unfold NoWrap at hnwB ⊢; rw [List.length_append, hvlen]; omega, ?_⟩
    · refine Bus.X64.usizeAt_of_wordAt (ProverAsm.Transcript.X64Tier.WordAt.keep wcap hs fun i hi => ?_) pv.cap.isLt
      rw [show proveOodLoc.ps m0 + BitVec.ofNat 64 ProverAsm.Statement.TranscriptTier.proofOff + BitVec.ofNat 64 i =
        frameAt m0 960 + BitVec.ofNat 64 (240 + i) from addr_add _ _ _]
      exact hkF 960 (240 + i) (by omega) (by omega)
    · refine Bus.X64.usizeAt_of_wordAt ?_ pv.ptr.isLt
      have := ProverAsm.Transcript.X64Tier.WordAt.keep wptr hs fun i hi => by
        rw [show proveOodLoc.ps m0 + BitVec.ofNat 64 ProverAsm.Statement.TranscriptTier.proofOff + 8#64 +
          BitVec.ofNat 64 i = frameAt m0 960 + BitVec.ofNat 64 (248 + i) by
            rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add, addr_add]
            show off (rspOf m0) 960 + _ = off (rspOf m0) 960 + _
            rw [show ProverAsm.Statement.TranscriptTier.proofOff + (8 + i) = 248 + i by
              simp only [ProverAsm.Statement.TranscriptTier.proofOff]; omega]]
        exact hkF 960 (248 + i) (by omega) (by omega)
      rwa [show proveOodLoc.ps m0 + BitVec.ofNat 64 ProverAsm.Statement.TranscriptTier.proofOff + 8#64 =
        off (proveOodLoc.ps m0) 248 by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]] at this
    · -- the new length, `24` more
      have hx : ((Sym.bin .add .W64 (.lit 24) (.var 24)).eval env).toNat =
          (proof ++ (valOf sponge stack m0).toBytes).length := by
        rw [List.length_append, hvlen]
        show (BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 24)).toNat = _
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [h24, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      have := Bus.X64.usizeAt_of_bytes (d := s.data.dmem) (a := off (proveOodLoc.ps m0) 256)
        (x := (Sym.bin .add .W64 (.lit 24) (.var 24)).eval env) fun i hi => by
          have h' := hwr h0 (o := 1224) (by decide) hwL i hi
          rw [Fragment.fragBase_add m0 (j := 1224) (by decide)] at h'
          rw [show off (proveOodLoc.ps m0) 256 = off (rspOf m0) (1224 - 8) from off_add (rspOf m0) 960 256]
          exact h'
      rwa [hx] at this
    · refine ProverAsm.Transcript.X64Tier.BytesAt.append
        (ProverAsm.Transcript.X64Tier.BytesAt.keep hpb hs fun i hi => ?_) fun t ht => ?_
      · have hq : InRange pv.ptr pv.cap.toNat (pv.ptr + BitVec.ofNat 64 i) :=
          ProverAsm.Transcript.X64Tier.inRange_add _ (by omega)
        refine hkB _ hq fun h' => ?_
        have hpN : (pv.ptr + BitVec.ofNat 64 proof.length).toNat = pv.ptr.toNat + proof.length :=
          toNat_add_ofNat _ _ (by unfold NoWrap at hnwB; omega)
        rw [inRange_iff (by rw [hpN]; unfold NoWrap at hnwB; omega), hpN,
          toNat_add_ofNat _ _ (by unfold NoWrap at hnwB; omega)] at h'
        omega
      · rw [hvlen] at ht
        have h' := hwr h1 (o := 8 * (t / 8)) (by omega) (hwV (t / 8) (by omega)) (t % 8) (Nat.mod_lt _ (by decide))
        rw [h27, addr_add, show 8 * (t / 8) + t % 8 = t by omega] at h'
        have hl := hlimbJ (t / 8) (by omega) (t % 8) (Nat.mod_lt _ (by decide))
        rw [show 8 * (t / 8) + t % 8 = t by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
          Option.getD_some] at hl
        rw [h']
        exact congrArg some hl
  -- the proof's capacity
  have hCap : UsizeAt s.data.dmem (off (proveOodLoc.ps m0) 240) pv.cap.toNat := by
    obtain ⟨⟨wcap, -, -, -⟩, -⟩ := hps.2.1
    refine Bus.X64.usizeAt_of_wordAt (ProverAsm.Transcript.X64Tier.WordAt.keep wcap hs fun i hi => ?_) pv.cap.isLt
    rw [show proveOodLoc.ps m0 + BitVec.ofNat 64 ProverAsm.Statement.TranscriptTier.proofOff + BitVec.ofNat 64 i =
      frameAt m0 960 + BitVec.ofNat 64 (240 + i) from addr_add _ _ _]
    exact hkF 960 (240 + i) (by omega) (by omega)
  -- the runtime and the pool: the walk writes none of their memory
  have hDs : DispatchRt rt σ0 σ pool wp cell T sc [(buf, cap0)] lines m0 s.data := by
    refine hD.keep hk hs (fun q hw => ?_) (fun l hl i hi hw => ?_) fun q hq hw => ?_
    · rcases hWc q hw with h' | h' | h'
      · have hfr := hWF q (.inl h')
        obtain ⟨hmq, ho, -, -, hsc⟩ := frame_facts h hS8 hfr
        refine ⟨fun ho' => ?_, fun hr => frame_noPR h hS8 hfr (poolReads_back hD hr)⟩
        rcases hD.2.2.2.2.2.2.1 q ho' with h1 | h1 | ⟨r, hr, hin⟩
        · exact ho h1
        · rw [Option.isNone_iff_eq_none.mp h1] at hmq; cases hmq
        · rcases List.mem_append.mp hr with hr | hr
          · rw [List.mem_singleton.mp hr] at hin
            exact Fragment.not_apart hnwBuf hF.noWrap hin hfr hbufF
          · exact hsc (blocks_regions ⟨r, hr, hin⟩)
      · have hfr := hWF q (.inr h')
        obtain ⟨hmq, ho, -, -, hsc⟩ := frame_facts h hS8 hfr
        refine ⟨fun ho' => ?_, fun hr => frame_noPR h hS8 hfr (poolReads_back hD hr)⟩
        rcases hD.2.2.2.2.2.2.1 q ho' with h1 | h1 | ⟨r, hr, hin⟩
        · exact ho h1
        · rw [Option.isNone_iff_eq_none.mp h1] at hmq; cases hmq
        · rcases List.mem_append.mp hr with hr | hr
          · rw [List.mem_singleton.mp hr] at hin
            exact Fragment.not_apart hnwBuf hF.noWrap hin hfr hbufF
          · exact hsc (blocks_regions ⟨r, hr, hin⟩)
      · have hq := hψ q h'
        refine ⟨fun ho' => ?_, fun hr => hpr q hq (poolReads_back hD hr)⟩
        obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hnwB hq
        exact hD.1.2.1.1 _ hbl.1 i hi ho'
    · rcases hWc _ hw with h' | h' | h'
      · exact hF.gotApart l hl i hi (hWF _ (.inl h'))
      · exact hF.gotApart l hl i hi (hWF _ (.inr h'))
      · exact hD.1.2.2.2.1 _ hbl.1 l hl i hi (hψ _ h')
    · -- a worker's `WORKER_ID`: off the frame, and in no live block
      obtain ⟨i, -, hi, hin⟩ := id hq
      rcases hWc q hw with h' | h' | h'
      · exact Fragment.idMem_offFrag hF hq (hWF q (.inl h'))
      · exact Fragment.idMem_offFrag hF hq (hWF q (.inr h'))
      · exact (hD.2.2.1.1.2.2.2.1 i hi).2.2.2.2.2.2 q (.inr (.inl hin)) _ hbl.1 (hψ q h')
  -- the two blocks by their words
  have hcb : claimBlockOf m0 s.data.dmem = (BitVec.ofNat 64 ptr', 24 * cap') := by
    have h8 : UsizeAt s.data.dmem (off (frameAt m0 2360) 8) ptr' :=
      hcw (j := 1) (by decide) (hload (o := 8) (by decide) hptrW) hptrZ.1
    unfold claimBlockOf
    rw [(Bus.X64.wordAt_of_usizeAt h8).2, (Bus.X64.wordAt_of_usizeAt (a := frameAt m0 2360) hcl0).2]
  have hpb : proofBlockOf m0 s.data.dmem = (pv.ptr, pv.cap.toNat) := by
    obtain ⟨_, -, h248, -⟩ := id hPB
    unfold proofBlockOf
    rw [(Bus.X64.wordAt_of_usizeAt (a := off (frameAt m0 960) 248) h248).2,
      (Bus.X64.wordAt_of_usizeAt (a := off (frameAt m0 960) 240) hCap).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨σ, ⟨pv.ptr, pv.cap.toNat, BitVec.ofNat 64 ptr', cap', ?_, ?_, ⟨lines, hDs⟩,
    (hA.kept.trans hk).off.mono fun _ h0 => h0.imp_left rtMem_of_rtL, ?_, hFs, hPB, hCap,
    ⟨hrg.1.imp id fun hh b hb => Handed.keep (hh b hb) hk, hrg.2⟩, ?_, ?_, ?_,
    ⟨Handed.keep hfr.1 hk, hfr.2⟩, ?_, ?_⟩, ?_, ⟨lines, hDs, hcb ▸ hll.1, hpb ▸ hll.2, fun q hq => ?_⟩⟩
  · -- RSP
    have := hm.regs _ _ hrsp
    simp only [Sym.eval] at this
    rw [hb0] at this
    exact (this.trans (Fragment.fragBase_add m0 (j := 8) (by omega))).trans (BitVec.add_zero _)
  · -- RBP and R13
    intro r hr
    simp only [proveOodLoc, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (hm.regs _ _ hrbp).trans h25
    · exact (hm.regs _ _ hr13).trans h26
  · -- memory changed only in the arguments' regions, the frame's slots and what code that dispatches may write
    intro a ha
    refine (hs a fun hw => ha ?_).trans (hA.frame a fun hw => ha ?_)
    · rcases hWc a hw with h' | h' | h'
      · refine .inr (.inl (hTps a ?_))
        rw [hfr_iff (by decide)] at h'
        exact (hfr_iff (o := 960) (n := 288) (by decide)).mpr (by omega)
      · rw [hfr_iff (by decide)] at h'
        by_cases h1 : a.toNat < (rspOf m0).toNat + 2360
        · exact .inr (.inr (hTfr (o := 2192) (n := 168) (by decide) a ((hfr_iff (by decide)).mpr (by omega))))
        · by_cases h2 : a.toNat < (rspOf m0).toNat + 2416
          · exact .inr (.inl (hTcl a ((hfr_iff (o := 2360) (n := 56) (by decide)).mpr (by omega))))
          · exact .inr (.inr (hTfr (o := 2416) (n := 16) (by decide) a ((hfr_iff (by decide)).mpr (by omega))))
      · exact (hTbo a (hψ a h')).elim .inl fun h => .inr (.inl h)
    · rcases hw with ⟨q, hq, hrest⟩ | hw | ⟨hw, -⟩ | hw
      · simp only [cW, dirtyM, dirtyS, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · have h' := retSlot_of_inLim hF.1 hnwF h0 ⟨_, List.mem_singleton_self _, hrest⟩
          refine .inl (.inl ?_)
          unfold scratch
          rw [inRange_iff (by rw [hfbN]; omega), hfbN] at h'
          have := hstk.1
          rw [inRange_iff (by rw [Fragment.sub_toNat hstk.1]; omega), Fragment.sub_toNat hstk.1]
          omega
        · exact .inr (.inr (hTfr (o := 320) (n := 24) (by decide) a
            (slot_of_inLim hF.1 hnwF h0 (by decide) ⟨_, List.mem_singleton_self _, hrest⟩)))
        · exact .inr (.inl (hTps a (slot_of_inLim (o := 960) (n := 288) hF.1 hnwF h0 (by decide)
            ⟨_, List.mem_singleton_self _, hrest⟩)))
        · exact .inr (.inr (hTfr (o := 480) (n := 40) (by decide) a
            (slot_of_inLim hF.1 hnwF h0 (by decide) ⟨_, List.mem_singleton_self _, hrest⟩)))
        · exact .inr (.inr (hTfr (o := 1344) (n := 24) (by decide) a
            (slot_of_inLim hF.1 hnwF h0 (by decide) ⟨_, List.mem_singleton_self _, hrest⟩)))
      · exact hw.elim
      · exact hw.elim .inl fun hb => .inr (.inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hb⟩)
      · exact .inl (.inr (.inr (.inl hw)))
  · -- the claim's point: the point's `Vec`'s header
    have hp64 : ptr' < 2 ^ 64 := hptrZ.1
    refine ⟨cap', hcl0, ?_, hcw (j := 2) (by decide) (hload (o := 16) (by decide) hlenW) hlenZ.1, hleZ, h63Z,
      fun h0' => hp0Z ?_, ?_⟩
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp64]
      exact hcw (j := 1) (by decide) (hload (o := 8) (by decide) hptrW) hp64
    · have := congrArg BitVec.toNat h0'
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp64] at this
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp64]
      exact hpaZ
  · -- the challenges' bytes, kept
    refine ProverAsm.Transcript.X64Tier.BytesAt.keep (ProverAsm.Transcript.X64Tier.BytesAt.keep hbyZ hsdz
      fun i hi hR => hR (.inr ?_)) hs fun i hi hw => ?_
    · rw [es_length] at hi
      have hle : (sampledN sponge (proveOodLoc.logN m0)).1.length ≤ cap' := hleZ
      exact ProverAsm.Transcript.X64Tier.inRange_add _ (by omega)
    · rw [es_length] at hi
      have hle : (sampledN sponge (proveOodLoc.logN m0)).1.length ≤ cap' := hleZ
      have hq : InRange (BitVec.ofNat 64 ptr') (24 * cap') (BitVec.ofNat 64 ptr' + BitVec.ofNat 64 i) :=
        ProverAsm.Transcript.X64Tier.inRange_add _ (by omega)
      have hby := (hfr.1.2.2 i (by omega)).1
      rcases hWc _ hw with h' | h' | h'
      · obtain ⟨hmq, ho, -⟩ := frame_facts h hS8 (hWF _ (.inl h'))
        rcases hby with h1 | h1 | h1
        · exact ho h1
        · rw [Option.isNone_iff_eq_none.mp h1] at hmq; cases hmq
        · exact h1
      · obtain ⟨hmq, ho, -⟩ := frame_facts h hS8 (hWF _ (.inr h'))
        rcases hby with h1 | h1 | h1
        · exact ho h1
        · rw [Option.isNone_iff_eq_none.mp h1] at hmq; cases hmq
        · exact h1
      · exact (hbo _ (hψ _ h')).1 hq
  · exact hcl0
  · -- the claim's offset
    have := hcw (j := 3) (v := 0) (by decide) rfl (by decide)
    exact this
  · -- the claim's value
    intro t ht
    rw [hvlen] at ht
    have h' := hclaimW (4 + t / 8) (by omega) (t % 8) (Nat.mod_lt _ (by decide))
    rw [addr_add] at h'
    have ha : off (proveOodLoc.claim m0) 32 + BitVec.ofNat 64 t =
        frameAt m0 2360 + BitVec.ofNat 64 (8 * (4 + t / 8) + t % 8) := by
      show frameAt m0 2360 + BitVec.ofNat 64 32 + BitVec.ofNat 64 t = _
      rw [addr_add, show 32 + t = 8 * (4 + t / 8) + t % 8 by omega]
    have hev : (claimS.getD (4 + t / 8) (.lit 0)).eval env = g (20 + t / 8) := by
      rcases (show t / 8 = 0 ∨ t / 8 = 1 ∨ t / 8 = 2 by omega) with h8 | h8 | h8 <;> rw [h8] <;> rfl
    have hl := hlimbJ (t / 8) (by omega) (t % 8) (Nat.mod_lt _ (by decide))
    rw [show 8 * (t / 8) + t % 8 = t by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      Option.getD_some] at hl
    rw [ha, h', hev]
    exact congrArg some hl
  · -- what `OodPost` does not say
    obtain ⟨hc1, hc2, hc3⟩ := cW_copy h hS8 hA hm
    obtain ⟨-, ⟨-, hblk, -⟩, ⟨ho1, ho2, ho3, ho4⟩, hob, hos, -, hdj⟩ := hps
    obtain ⟨c, u1, u2, u3, hle, -, -, -, hbs⟩ := hPB
    have hc : c = pv.cap.toNat :=
      (Bus.X64.wordAt_of_usizeAt u1).2.symm.trans (Bus.X64.wordAt_of_usizeAt hCap).2
    have hkeep : ∀ {bs : List (BitVec 64 × Nat)}, ProverAsm.Statement.TranscriptTier.BlocksLive σ st.data.dmem bs →
        ProverAsm.Statement.TranscriptTier.BlocksLive σ s.data.dmem bs := fun hb b hbm =>
      ⟨(hb b hbm).1, fun i hi => hk _ ((hb b hbm).2.1 i hi), (hb b hbm).2.2⟩
    have hps8 : ∀ o, frameAt m0 960 + BitVec.ofNat 64 o + 8#64 = frameAt m0 960 + BitVec.ofNat 64 (o + 8) := fun o =>
      addr_add _ o 8
    have hps16 : ∀ o, frameAt m0 960 + BitVec.ofNat 64 o + 16#64 = frameAt m0 960 + BitVec.ofNat 64 (o + 16) :=
      fun o => addr_add _ o 16
    have hw : ∀ {o v : Nat}, 264 ≤ o → o + 8 ≤ 288 → WordAt st.data.dmem (frameAt m0 960 + BitVec.ofNat 64 o) 8 v →
        WordAt s.data.dmem (frameAt m0 960 + BitVec.ofNat 64 o) 8 v := fun {o v} h1 h2 hwv =>
      ProverAsm.Transcript.X64Tier.WordAt.keep hwv hs fun i hi => by
        rw [addr_add]
        exact hkF 960 (o + i) (by omega) (by omega)
    refine ⟨hc1, hc2, hc3, hm.df.trans hdfW, hole_walk hhole hA.wf rfl hm, pv, BitVec.ofNat 64 p, hFs,
      ⟨⟨Bus.X64.wordAt_of_usizeAt hCap, ?_, ?_, hc ▸ hle⟩, hkeep hblk, hbs⟩,
      ⟨hw (by decide) (by decide) ho1, ?_, ?_, ho4⟩,
      hkeep hob, hos, fun i hi => absurd hi (Nat.not_lt_zero _), hdj⟩
    · exact (hps8 240).symm ▸ Bus.X64.wordAt_of_usizeAt u2
    · exact (hps16 240).symm ▸ Bus.X64.wordAt_of_usizeAt u3
    · exact (hps8 264).symm ▸ hw (o := 272) (by decide) (by decide) ((hps8 264) ▸ ho2)
    · exact (hps16 264).symm ▸ hw (o := 280) (by decide) (by decide) ((hps16 264) ▸ ho3)
  · -- the two blocks are apart
    rw [hpb] at hq
    rw [hcb]
    exact (hbo q hq).1

end

end

end ProverAsm.Commit.X64.Ood
