module

public import ProverX64V3Clmul.Shim.ProveExec.G0.Entry
public import ProverX64V3Clmul.Shim.ProveExec.G1e.Run
public import ProverAsm.Contract.Prove.FormFree
public import ProverAsm.Contract.Prove.Execution
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `cpu::prove_execution`'s early returns, on the one form (B2.7)

`G0` and `G1e` prove what the machine does from the entry to the `layout_of` fragment, or back to the caller with an
error. This module gives their hypotheses from the function's contract, and their return as its postcondition
(`Contract/Prove/Form.lean`).

- `hyp_of_pre`: the walks' `Hyp` from `ProveExecutionPre`, the freed blocks the run's and the lanes' (`ebl ++ kbl`);
- `planOf_pre`: what the drop tail frees (`PlanAt`), read off the run's bytes (`ExecRepr.execArgs`), each block once and
  a given one;
- `leaves_of_tail`: the tail's return is a call that `Leaves` describes: no dispatch, the given blocks back;
- `post_unconstrained`, `post_outOfRange`: the two errors' postconditions;
- `g0_form`: from the entry, the return with `UnconstrainedReads` or the `layout_of` fragment's start.
-/

namespace ProverX64V3Clmul.Shim.ProveExec

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Statement.Commit.X64 (InRegions RegionsApart)
open ProverAsm.Contract.Layout (traceBlocks TraceAt wordOf_usizeAt)
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.Form
open ProverAsm.Model.End ProverAsm.Model.Orch
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt TableMem)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverX64V3Clmul.Shim.ProveExec.G0
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub)

@[expose] public section

variable {Trace Block : Type}

section
variable [Host] {V : EnvVocab} {PR : ProgramRepr} {XR : ExecRepr Trace Block} {rt : Runtime} {S Sc : Nat}
  {σ : RtState} {E : V.Env} {dt : Option GPowHdr} {x : Input} {program : ProverAsm.Model.Shim.Program}
  {bl : List HeapBlock} {e : Execution (EntryTypes Trace Block)} {ks : Blocks} {ebl kbl : List HeapBlock} {ρ : Nat}
  {m0 : MachineData}

/-! ## The walks' hypotheses -/

/-- **The walks' hypothesis from the contract's**: the callees' stack `Sc` below the frame's 2,944 bytes. -/
theorem hyp_of_pre (H : ProveExecutionPre V PR XR rt S σ E dt x program bl e ks ebl kbl ρ m0)
    (hS : Sc + frameSize ≤ S) : Hyp rt S Sc σ m0 (ebl ++ kbl) := by
  obtain ⟨hrt, -, -, -, -, -, -, -, -, -, hlive, hoff, hap, -, -, -, -, -, hobj, hdj, hgot, -⟩ := H
  have hmem : ∀ b ∈ ebl ++ kbl, b ∈ bl ++ ebl ++ kbl := fun b hb ↦ by
    rw [List.append_assoc]
    exact List.mem_append_right _ hb
  exact
    { rt := hrt
      hS := hS
      callerObjs := fun q hq ↦ hobj q (List.mem_append_left _ hq)
      got := hgot
      pair := (List.pairwise_append.mp hdj.2).1
      frObjs := fun p ⟨b, hb, hp⟩ ↦ hap p ⟨b, hmem b hb, hp⟩
      frStack := fun a ha ⟨b, hb, hp⟩ ↦ by
        obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
        exact hoff b (hmem b hb) i hi ha
      frLive := fun b hb ↦ hlive b (hmem b hb) }

/-- The trace's blocks at the entry. -/
abbrev trOf (m0 : MachineData) : List HeapBlock := traceBlocks m0.dmem (off (reg m0 .rdx) 56)

/-- **What the drop tail frees at the entry**: the plan `pl` holds, its count the unconstrained reads'; the blocks it
frees are given ones, each once; the unconstrained reads' buffer is a given block, not freed when there are reads. -/
theorem planOf_pre (H : ProveExecutionPre V PR XR rt S σ E dt x program bl e ks ebl kbl ρ m0) :
    ∃ pl, PlanAt m0 pl (trOf m0) ∧ pl.ulen = e.unconstrainedReads.length ∧
      (∀ b ∈ Fof pl (BitVec.ofNat 64 pl.ulen) (trOf m0), b ∈ ebl ++ kbl) ∧
      (Fof pl (BitVec.ofNat 64 pl.ulen) (trOf m0)).Nodup ∧
      (pl.ulen ≠ 0 → ∀ b ∈ vecBlock 4 pl.ucap pl.ubuf.toNat, b ∈ ebl ++ kbl ∧
        b ∉ Fof pl (BitVec.ofNat 64 pl.ulen) (trOf m0)) := by
  obtain ⟨-, -, -, -, -, -, hex, -, ⟨-, hcap, -, hkbl⟩, hnd, -, -, -, -, -, -, -, -, hobj, -⟩ := H
  obtain ⟨ba, ⟨hcells, hpc, huc, hub, hul, -, htr, -⟩, -, -, -, -, -, -, -, hin, hbnd⟩ := XR.execArgs hex
  obtain ⟨-, -, ⟨cap, hc0, hc1, hc2, hle, -⟩, -, hpg⟩ := hcells
  have hce : cap = ba.pagesCap := (wordOf_usizeAt hc0).symm.trans (wordOf_usizeAt hpc)
  subst hce
  have hvm : Mapped m0.dmem (reg m0 .rcx) 24 := (hobj (reg m0 .rcx, 24) (by simp)).1
  have hword : ∀ k < 3, UsizeAt m0.dmem (off (reg m0 .rcx) (8 * k)) (fieldOf m0.dmem (reg m0 .rcx) k) := fun k hk ↦
    ProverAsm.Bus.X64.usizeAt_of_wordAt
      ⟨fun i hi ↦ by rw [addr_add]; exact hvm (8 * k + i) (by omega), rfl⟩
      ((ProverAsm.Runtime.wordOf_lt_pow _ _ 8).trans_eq (by decide))
  refine ⟨⟨fieldOf m0.dmem (reg m0 .rcx) 0, BitVec.ofNat 64 (fieldOf m0.dmem (reg m0 .rcx) 1), ba.mem.pages.size,
    ba.pages, ba.pagesCap, ba.pagesBuf, ba.urCap, ba.urBuf, e.unconstrainedReads.length⟩, ?_, rfl, ?_⟩
  · exact
      { kcap := hword 0 (by decide)
        kptr := by
          have h1 := hword 1 (by decide)
          show UsizeAt _ _ (BitVec.ofNat 64 _).toNat
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1.1]
          exact h1
        pcap := by rw [ProverAsm.Contract.Layout.off_zero]; exact hpc
        pbuf := hc1
        np := hc2
        np_le := hle
        page := fun p hp ↦ (hpg p hp).2.1
        ucap := huc
        ubuf := hub
        ulen := hul
        trace := ⟨_, _, _, htr⟩
        tr := rfl }
  -- the tail's list is the lanes' block and a sublist of the run's
  have hsl : ∀ u : BitVec 64, ∀ pl : Plan, pl.np = ba.mem.pages.size → pl.pages = ba.pages →
      pl.pcap = ba.pagesCap → pl.pbuf = ba.pagesBuf → pl.ucap = ba.urCap → pl.ubuf = ba.urBuf →
      List.Sublist (pl.pageL 0 ++ pl.bufL ++ pl.urL u ++ trOf m0) (execBlocks m0.dmem (reg m0 .rdx) ba) := by
    intro u pl h1 h2 h3 h4 h5 h6
    unfold execBlocks
    refine ((List.Sublist.append ?_ ?_).append ?_).append (List.Sublist.refl _)
    · unfold Plan.pageL
      rw [h1, h2, Nat.sub_zero, List.range_eq_range']
    · unfold Plan.bufL
      rw [h3, h4]
    · unfold Plan.urL
      rw [h5, h6]
      by_cases hz : ba.urCap = 0
      · rw [ite_eq_right fun h ↦ h.2 hz]
        exact List.nil_sublist _
      · rw [ite_eq_right hz]
        split
        · exact List.Sublist.refl _
        · exact List.nil_sublist _
  have hex2 : ∀ b ∈ execBlocks m0.dmem (reg m0 .rdx) ba, b ∈ ebl := hin
  have hek : ∀ b ∈ ebl, b ∉ kbl := fun b hb hk ↦
    (List.nodup_append.mp hnd).2.2 b (List.mem_append_right _ hb) b hk rfl
  have hF : ∀ u : BitVec 64, ∀ pl : Plan, pl.kbl = kbl →
      Fof pl u (trOf m0) = kbl ++ (pl.pageL 0 ++ pl.bufL ++ pl.urL u ++ trOf m0) := fun u pl hk ↦ by
    unfold Fof
    rw [hk]
    simp only [List.append_assoc]
  have hkk : (Plan.mk (fieldOf m0.dmem (reg m0 .rcx) 0) (BitVec.ofNat 64 (fieldOf m0.dmem (reg m0 .rcx) 1))
      ba.mem.pages.size ba.pages ba.pagesCap ba.pagesBuf ba.urCap ba.urBuf e.unconstrainedReads.length).kbl = kbl :=
    hkbl.symm
  have hs := hsl (BitVec.ofNat 64 e.unconstrainedReads.length) (Plan.mk (fieldOf m0.dmem (reg m0 .rcx) 0)
    (BitVec.ofNat 64 (fieldOf m0.dmem (reg m0 .rcx) 1)) ba.mem.pages.size ba.pages ba.pagesCap ba.pagesBuf ba.urCap
    ba.urBuf e.unconstrainedReads.length) rfl rfl rfl rfl rfl rfl
  rw [hF _ _ hkk]
  refine ⟨fun b hb ↦ ?_, List.nodup_append.mpr ⟨(List.nodup_append.mp hnd).2.1, hbnd.sublist hs, fun a ha b hb he ↦
    hek b (hex2 b (hs.subset hb)) (he ▸ ha)⟩, fun hu b hb ↦ ?_⟩
  · rcases List.mem_append.mp hb with hb | hb
    · exact List.mem_append_right _ hb
    · exact List.mem_append_left _ (hex2 b (hs.subset hb))
  · -- the reads' buffer: among the run's blocks, and in no other part
    dsimp only at hu hb ⊢
    have hu0 : BitVec.ofNat 64 e.unconstrainedReads.length ≠ 0#64 := fun h ↦ hu ((usize_eq_zero hul.1).mp h)
    unfold ProverAsm.Model.End.vecBlock at hb
    split at hb
    · cases hb
    rename_i hz
    rw [List.mem_singleton, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hb
    subst hb
    unfold execBlocks at hbnd hex2
    rw [ite_eq_right hz] at hbnd hex2
    have hmem : ((ba.urBuf, 4 * ba.urCap) : HeapBlock) ∈ ebl := hex2 _ (by simp)
    refine ⟨List.mem_append_left _ hmem, fun hx ↦ ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact hek _ hmem hx
    · have hul0 : (Plan.mk (fieldOf m0.dmem (reg m0 .rcx) 0) (BitVec.ofNat 64 (fieldOf m0.dmem (reg m0 .rcx) 1))
          ba.mem.pages.size ba.pages ba.pagesCap ba.pagesBuf ba.urCap ba.urBuf e.unconstrainedReads.length).urL
            (BitVec.ofNat 64 e.unconstrainedReads.length) = [] := by
        unfold Plan.urL
        rw [ite_eq_right fun h ↦ hu0 h.1]
      rw [hul0, List.append_nil] at hx
      have h1 := List.nodup_append.mp hbnd
      rcases List.mem_append.mp hx with hx | hx
      · refine (List.nodup_append.mp h1.1).2.2 (ba.urBuf, 4 * ba.urCap) ?_ _ (List.mem_singleton_self _) rfl
        unfold Plan.pageL Plan.bufL at hx
        rw [Nat.sub_zero, ← List.range_eq_range'] at hx
        exact hx
      · exact h1.2.2 (ba.urBuf, 4 * ba.urCap) (List.mem_append_right _ (List.mem_singleton_self _)) _ hx rfl

/-! ## The return -/

/-- A byte that is no byte of a GOT slot is apart from them. -/
private theorem gotApart_byte {p : BitVec 64}
    (h : ∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ p) : GotApart p 1 := by
  intro l hl i hi hq
  refine h l hl i hi ?_
  have h0 : (gotAddr l + BitVec.ofNat 64 i - p).toNat = 0 := Nat.lt_one_iff.mp hq
  have h1 := BitVec.sub_add_cancel (gotAddr l + BitVec.ofNat 64 i) p
  rw [BitVec.eq_of_toNat_eq (x := gotAddr l + BitVec.ofNat 64 i - p) (y := 0#64) h0, BitVec.zero_add] at h1
  exact h1.symm

/-- **The bytes of the given blocks** are no dispatch's and not `TABLE`'s. -/
theorem given_off (H : ProveExecutionPre V PR XR rt S σ E dt x program bl e ks ebl kbl ρ m0) {p : BitVec 64}
    (hp : InRegions (ebl ++ kbl) p) : ¬ V.Bytes E m0.dmem p ∧ ¬ TableMem dt p := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, htoff, -, -, hvoff⟩ := H
  obtain ⟨b, hb, hp⟩ := hp
  have hb2 : b ∈ bl ++ ebl ++ kbl := by
    rw [List.append_assoc]
    exact List.mem_append_right _ hb
  exact ⟨fun h ↦ (hvoff.1 p h).2.2 ⟨b, List.mem_append_right _ hb2, hp⟩,
    fun h ↦ (htoff p h).2.1 ⟨b, List.mem_append_right _ hb2, hp⟩⟩

/-- **The stack's bytes are the function's own.** -/
theorem stack_clean (H : ProveExecutionPre V PR XR rt S σ E dt x program bl e ks ebl kbl ρ m0)
    (hS : Sc + frameSize ≤ S) {p : BitVec 64} (hp : scratchRet m0 S p) : Clean V E σ dt (ebl ++ kbl) m0 p := by
  have h := hyp_of_pre H hS
  obtain ⟨hrt, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, htoff, -, -, hvoff⟩ := H
  obtain ⟨⟨-, -, hmap⟩, -, -, hscr, -, hgoff⟩ := hrt
  refine ⟨?_, hscr p hp, fun hb ↦ (hvoff.1 p hb).2.1 hp, fun hb ↦ (htoff p hb).1 hp, h.frStack p hp,
    gotApart_byte fun l hl i hi e ↦ hgoff l hl i hi (e ▸ hp)⟩
  obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
  exact hmap i hi

/-- **The written objects' bytes are the function's own.** -/
theorem obj_clean (H : ProveExecutionPre V PR XR rt S σ E dt x program bl e ks ebl kbl ρ m0)
    (hS : Sc + frameSize ≤ S) {p : BitVec 64} (hp : InRegions (objs m0) p) : Clean V E σ dt (ebl ++ kbl) m0 p := by
  have h := hyp_of_pre H hS
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, htoff, -, -, hvoff⟩ := H
  obtain ⟨q, hq, hin⟩ := hp
  have hq2 : q ∈ objs m0 ++ [(reg m0 .rsi, 216), (reg m0 .r8, 48)] ++ (bl ++ ebl ++ kbl) :=
    List.mem_append_left _ (List.mem_append_left _ hq)
  obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hin
  obtain ⟨hm, -, ho⟩ := h.callerObjs q hq
  exact ⟨hm i hi, (ho i hi).1, fun hb ↦ (hvoff.1 _ hb).2.2 ⟨q, hq2, hin⟩, fun hb ↦ (htoff _ hb).2.1 ⟨q, hq2, hin⟩,
    fun hb ↦ h.frObjs _ hb ⟨q, hq, hin⟩, gotApart_byte fun l hl j hj e ↦ h.got q hq l hl j hj (e ▸ hin)⟩

/-- **The drop tail's return leaves what the form asks**: no dispatch, so the pool and `TABLE` as they were; the blocks
`F` given back, the blocks `rbl` of the given ones handed out again. -/
theorem leaves_of_tail (hV : V.Laws) (hW : V.Swaps)
    (H : ProveExecutionPre V PR XR rt S σ E dt x program bl e ks ebl kbl ρ m0) (hS : Sc + frameSize ≤ S)
    {F rbl : List HeapBlock} {R : DataMem → Prop} {st : MachineState} (hT : TailEnd rt S σ m0 (ebl ++ kbl) F R st)
    (hF : ∀ b ∈ F, b ∈ ebl ++ kbl) (hnd : rbl.Nodup) (hr : ∀ b ∈ rbl, b ∈ ebl ++ kbl ∧ b ∉ F) :
    ∃ σ', Leaves V rt S σ σ' E E dt dt (InRegions (objs m0)) (ebl ++ kbl) rbl m0 st.data ∧
      SlotsKept σ' (objs m0) := by
  have h := hyp_of_pre H hS
  have hgiv := fun p hp ↦ given_off H (p := p) hp
  have hsc := fun p hp ↦ stack_clean H hS (p := p) hp
  have hob := fun p hp ↦ obj_clean H hS (p := p) hp
  obtain ⟨hrt, hdf0, -, -, -, -, -, -, -, -,
    hlive, -, -, -, -, -, -, -, -, -, -, -, htab, htoff, -, hst, hvoff⟩ := H
  obtain ⟨-, -, hsv, hso, _, -, hdf, hhole, -, σ1, ⟨hinv, hla1, hgs1, hown1⟩, hkeep, hsub, -⟩ := hT
  obtain ⟨⟨hS0, hS1, -⟩, -, hla, -⟩ := id hrt
  have hfs : frameSize ≤ S := h.hS0
  have hmem : ∀ b ∈ ebl ++ kbl, b ∈ bl ++ ebl ++ kbl := fun b hb ↦ by
    rw [List.append_assoc]
    exact List.mem_append_right _ hb
  have hrdi : (reg m0 .rdi, 296) ∈ objs m0 := List.mem_cons_self ..
  have hcl : ∀ p, scratch m0 S p ∨ InRange (reg m0 .rdi) 32 p →
      Clean V E σ dt (ebl ++ kbl) m0 p ∧ (InRegions (objs m0) p ∨ scratch m0 S p) := by
    rintro p (hp | hp)
    · exact ⟨hsc p (scratch_ret' hp), .inr hp⟩
    · have hin : InRegions (objs m0) p := ⟨(reg m0 .rdi, 296), hrdi, Nat.lt_of_lt_of_le hp (show 32 ≤ 296 by decide)⟩
      exact ⟨hob p hin, .inl hin⟩
  have h0 := (Leaves.start (W := InRegions (objs m0)) hV hrt hdf0 hst (fun p hb ↦ (hvoff.1 p hb).1) htab
    fun p hp ↦ (htoff p hp).2.2).widen (Gv' := ebl ++ kbl) fun _ hb ↦ absurd hb List.not_mem_nil
  refine ⟨σ1, h0.free hV hW (R := fun p ↦ scratch m0 S p ∨ InRange (reg m0 .rdi) 32 p) (F := ebl ++ kbl)
    (hso.mono fun p hp ↦ ?_) hsv.2 hsv hdf hhole ⟨hinv, hla1, hgs1⟩ hcl
    (fun p hp ↦ ⟨.inr (.inr (by obtain ⟨b, hb, hp⟩ := hp; exact ⟨b, .inl hb, hp⟩)), hgiv p hp⟩)
    (fun b hb _ ↦ .inl hb) (fun p hp ↦ hown1 p hp) hsub
    (fun b hb hn ↦ hkeep b hb fun hbF ↦ hn (hF b hbF)) ⟨hnd, fun b hb ↦ ?_⟩
    fun p ⟨b, hb, hp⟩ ↦ hgiv p ⟨b, (hr b hb).1, hp⟩, fun q hq i hi ho ↦ ?_⟩
  · -- where the tail writes
    rcases hp with hp | hp | (hp | hp | hp) | hp
    · refine .inl (.inl ?_)
      obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
      have hb := base_toNat (m0 := m0) (by omega)
      unfold scratch
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega), hb]
      omega
    · exact .inl (.inr hp)
    · exact .inr (.inl hp)
    · refine .inl (.inl ?_)
      unfold scratch
      unfold InRange at hp ⊢
      omega
    · exact .inr (.inr (.inl hp))
    · exact .inr (.inr (.inr hp))
  · have hbl := hlive b (hmem b (hr b hb).1)
    exact ⟨(hla.2.2 b hbl).2.2.2.2.1, hkeep b hbl (hr b hb).2, fun i hi ↦
      .inr (.inr ⟨b, .inl (hr b hb).1, inRange_add hi⟩)⟩
  · obtain ⟨hm, -, ho2⟩ := h.callerObjs q hq
    rcases hown1 _ ho with hx | hx | hx
    · exact (ho2 i hi).1 hx
    · have := hm i hi
      unfold Unm at hx
      rw [Option.isNone_iff_eq_none.mp hx] at this
      cases this
    · exact h.frObjs _ hx ⟨q, hq, inRange_add hi⟩

/-- **The return with `UnconstrainedReads`**: the reads' `Vec`, moved from the run into the result, handed out again. -/
theorem post_unconstrained (C : Callees (EntryTypes Trace Block)) (hV : V.Laws) (hW : V.Swaps)
    (H : ProveExecutionPre V PR XR rt S σ E dt x program bl e ks ebl kbl ρ m0) (hS : Sc + frameSize ≤ S)
    {F : List HeapBlock} {ucap ubuf : Nat} {st : MachineState} (hu : e.unconstrainedReads ≠ [])
    (hT : TailEnd rt S σ m0 (ebl ++ kbl) F (ResW m0 [urTag, ucap, ubuf]) st) (hF : ∀ b ∈ F, b ∈ ebl ++ kbl)
    (hr : ∀ b ∈ vecBlock 4 ucap ubuf, b ∈ ebl ++ kbl ∧ b ∉ F) :
    ProveExecutionPost V C rt S σ E dt x program e ks ebl kbl ρ m0 st.data := by
  have hnd : (vecBlock 4 ucap ubuf).Nodup := by
    unfold ProverAsm.Model.End.vecBlock
    split
    · exact List.nodup_nil
    · exact List.nodup_singleton _
  obtain ⟨σ', hL, hsl⟩ := leaves_of_tail hV hW H hS hT hF hnd hr
  obtain ⟨-, -, -, -, _, -, -, -, hR, -⟩ := hT
  have hb : proveExecBytes C x.prog x.input program e ks ρ = .error (.unconstrainedReads e.unconstrainedReads) := by
    simp [proveExecBytes, proveExecution, hu]
  refine ⟨σ', E, dt, _, hL, hsl, ?_⟩
  rw [hb]
  refine ⟨(hR 0 (by simp)).trans (show urTag = errTag 2 by decide), ?_⟩
  rw [show fieldOf st.data.dmem (reg m0 .rdi) 1 = ucap from hR 1 (by simp),
    show fieldOf st.data.dmem (reg m0 .rdi) 2 = ubuf from hR 2 (by simp)]

/-- **The return with `WitnessOutOfRange`**: the layout of a run with no unconstrained read is over the verifier's
window. -/
theorem post_outOfRange (C : Callees (EntryTypes Trace Block)) (hV : V.Laws) (hW : V.Swaps)
    (H : ProveExecutionPre V PR XR rt S σ E dt x program bl e ks ebl kbl ρ m0) (hS : Sc + frameSize ≤ S)
    {F : List HeapBlock} {mu : Nat} {st : MachineState} (hu : e.unconstrainedReads = [])
    (hmu : LeanVM.Parameters.Whir.maxLogStack <
      (C.layoutOf (C.logBytecode program) (C.logMemLen e.mem) (C.rowCounts e.trace)).shape.mu)
    (hT : TailEnd rt S σ m0 (ebl ++ kbl) F (ResW m0 [ProverAsm.Contract.Layout.witnessOutOfRangeTag, mu]) st)
    (hF : ∀ b ∈ F, b ∈ ebl ++ kbl) :
    ProveExecutionPost V C rt S σ E dt x program e ks ebl kbl ρ m0 st.data := by
  obtain ⟨σ', hL, hsl⟩ := leaves_of_tail (rbl := []) hV hW H hS hT hF List.nodup_nil fun _ hb ↦
    absurd hb List.not_mem_nil
  obtain ⟨-, -, -, -, _, -, -, -, hR, -⟩ := hT
  have hb : ∃ n, proveExecBytes C x.prog x.input program e ks ρ = .error (.witnessOutOfRange n) :=
    ⟨_, by simp only [proveExecBytes, proveExecution, hu, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, hmu]; rfl⟩
  obtain ⟨n, hb⟩ := hb
  refine ⟨σ', E, dt, _, hL, hsl, ?_⟩
  rw [hb]
  exact ⟨(hR 0 (by simp)).trans (show ProverAsm.Contract.Layout.witnessOutOfRangeTag = errTag 3 by decide), rfl⟩

/-- **From the entry**: the return with `UnconstrainedReads`, its postcondition `ProveExecutionPost`, or, with no
unconstrained read, the `layout_of` fragment's start (`c69`, `P69`). -/
theorem g0_form {k : Nat} (hp : Placed code k) (C : Callees (EntryTypes Trace Block)) (hV : V.Laws) (hW : V.Swaps)
    (H : ProveExecutionPre V PR XR rt S σ E dt x program bl e ks ebl kbl ρ m0) (hS : Sc + frameSize ≤ S)
    (hfree : FreeSpec rt Sc) (hdt : DropTraceSpecH rt Sc) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
        ProveExecutionPost V C rt S σ E dt x program e ks ebl kbl ρ m0 st.data) ∨
      (e.unconstrainedReads = [] ∧ ∃ g, At2 k m0 frameSize (Out σ S m0 (ebl ++ kbl)) NoH c69
        (P69 rt σ m0 (ebl ++ kbl)) g st)) ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨pl, hpl, hul, hF, hnd, hr⟩ := planOf_pre H
  refine .mono (g0_entry hp (hyp_of_pre H hS) H.2.1 hfree hdt hpl hF hnd) fun st h ↦ ?_
  rcases h with ⟨hu, hT⟩ | ⟨hu, h⟩
  · refine .inl ⟨hT.1, hT.2.1, post_unconstrained C hV hW H hS (fun h0 ↦ hu ?_) hT hF (hr hu)⟩
    rw [hul, h0]
    rfl
  · exact .inr ⟨List.length_eq_zero_iff.mp (hul.symm.trans hu), h⟩

end

#guard_axioms leaves_of_tail
#guard_axioms post_outOfRange
#guard_axioms g0_form

end

end ProverX64V3Clmul.Shim.ProveExec
