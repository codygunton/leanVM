module

public import ProverAsm.Contract.Layout.ArgsUnique
public import ProverAsm.Contract.Prove.Handoff.Window118
import ProverAsm.Contract.Prove.Handoff.RetainedAll
import ProverAsm.Contract.Prove.ReadyVocab
import ProverAsm.Contract.Prove.ReadyNames
import ProverAsm.Contract.Prove.WarmRestart
import ProverAsm.Contract.Prove.RunSizesOf
import ProverAsm.Heavy

/-!
# The published run at 69 and at the build's start, and `TABLES` from `cpu::prove`'s entry

- **`RunFields`**, `At118At.run_fields`: the build's arguments are the fields of the run `e`, of its lanes and of the program that `prove_execution` got;
- **`RunAt69`**, `run_at69`: at 69 the run, its lanes, and the lengths and the row counts that `layout_of` gets are the run's;
- `TablesKept.powers`: a `TABLES` that was built at `cpu::prove`'s entry is there with the same bytes (`PowersKept`); `At118At.tables`: it is so at 118;
- **`prove_execution_published`**: `prove_execution_retained_blocks` for a given entry, with both facts at the build's start.
-/

namespace ProverAsm.Contract.Prove.Handoff

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel GPowTablesAt)
open ProverAsm.Contract.Prove.PlacedCode (RunCode)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.Orch (Callees Execution Blocks)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 LayoutPre headPre_of headRepr_run frame_in scratch_ret)
open ProverX64V3Clmul.DispKit (Runs)
open NativeRustc.ElfWitness (Sizes FlatSec)

@[expose] public section

/-- **The build's arguments `a` are those of the run**: its memory, rows and counters are the fields of `e`, its steps the lanes `ks`, its instructions `program`'s. -/
structure RunFields {Block : Type} (e : Execution (EntryTypes RunTrace Block)) (program : ProverAsm.Model.Shim.Program) (ks : Blocks) (a : BuildArgs) : Prop where
  prog : a.prog = (program.decoded.prog.map ProverAsm.Model.Execute.Op.toTables).toArray
  mem : a.mem = imageOf e.mem
  trace : a.trace = e.trace.rows
  bytecodeCount : a.bytecodeCount = e.trace.bytecodeCount
  counts : a.counts = e.trace.counts
  cycles : a.cycles = e.cycles
  memUsed : a.memUsed = e.memUsed
  blocks : a.blocks = ks.lanes.toArray

/-- **The state `d` at 69**, before the call of `layout_of`, for the run `e` with its lanes `ks` and `S` bytes of stack below the frame: the lengths and the row counts that it gets are the
program's and the run's, and the run and the lanes are in memory at their addresses. -/
structure RunAt69 [Kraken.Labels] {Block : Type} (rt : Runtime) (S : Nat) (e : Execution (EntryTypes RunTrace Block)) (program : ProverAsm.Model.Shim.Program) (ks : Blocks)
    (ebl kbl : List HeapBlock) (σ : RtState) (mx d : MachineData) : Prop where
  at_ : At69 mx d
  progLen : proveLayoutOfLoc.progLen d = program.decoded.prog.length
  memLen : proveLayoutOfLoc.memLen d = e.mem.len
  rows : ∀ t : Fin 6, (proveLayoutOfLoc.rows d)[t] = (ProverX64V3Clmul.Shim.ProveExec.rowCounts e.trace).getD t.val 0
  exec : (runRepr Block).execAt d.dmem (execAt d) e ebl
  lanes : (runRepr Block).vecAt d.dmem (reg d .rcx) ks kbl
  pre : LayoutOfFragPre rt (S + 8) σ proveLayoutOfLoc d

end

public section

section
variable [Kraken.Labels] {σ : RtState} {w d d' : DataMem} {H : BitVec 64 → Prop}

/-- A `TABLES` that was built in `w` and is kept in `d` is there with its buffers and its bytes. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.TablesKept.powers (h : TablesKept w σ d H) (hT : GPowTablesAt σ d) : PowersKept σ w d := by
  intro hb
  have hb2 : TablesBuilt w := hb.2
  obtain ⟨k1, -⟩ := h hb2
  have same : ∀ i < 56, d.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) = w.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := fun i hi ↦
    (k1 _ (Or.inl (inRange_offset hi))).2
  have hw : ProverAsm.Runtime.WordAt d (addrOf gPowTablesLabel + 48#64) 4 0 := by
    refine hb.of_agree fun i hi ↦ ?_
    have e : addrOf gPowTablesLabel + 48#64 + BitVec.ofNat 64 i = addrOf gPowTablesLabel + BitVec.ofNat 64 (48 + i) := ProverAsm.Runtime.add_ofNat_add _ 48 i
    rw [e]
    exact same _ (by omega)
  have hq : ∀ q, InRegions ((addrOf gPowTablesLabel, 56) :: gPowBlocks w) q → d.get? q = w.get? q := by
    rintro q ⟨r, hr, hx⟩
    cases hr with
    | head => exact (k1 q (Or.inl hx)).2
    | tail _ hr => exact (k1 q (Or.inr ⟨r, hr, hx⟩)).2
  exact ⟨⟨hT, hw⟩, hw.2, gPowBlocks_same same, hq⟩

/-- **`TABLES` stays over two stretches.** -/
theorem PowersKept.trans {σ' : RtState} (h : PowersKept σ w d) (h' : PowersKept σ' d d') : PowersKept σ' w d' := fun hb ↦ by
  obtain ⟨a1, a2, a3, a4⟩ := h hb
  obtain ⟨b1, b2, b3, b4⟩ := h' a1.2
  exact ⟨b1, b2, b3.trans a3, fun q hq ↦ (b4 q (by rwa [a3])).trans (a4 q hq)⟩

/-- `TABLES` in the state that `execute_with`'s contract names. -/
theorem powers_of_publish {tb : BitVec 64} {off : Nat} {σs : RtState} {ms : MachineData} (h : (publishVocab tb off σs ms w).Sh.At σ d H) : PowersKept σ w d := by
  obtain ⟨M, t, hv, -⟩ := vocab_iff.1 h.1
  exact h.2.powers hv.ready.tables

end

variable [Host] {Block : Type} {cold : Option Nat} {rt : Runtime} {Z : BitVec 64 → Prop} {σ0 σs σ σ1 : RtState} {m0 ms mx me d m1 : MachineData} {H : BitVec 64 → Prop}
  {HS : HoldSet} {S T off : Nat} {tb cell pool wp : BitVec 64} {sc : Scratches} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock}
  {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} {ρ : Nat}

/-- **The arguments at 118 are the run's**: each `a` that holds there has the fields of the run that `prove_execution` got at its entry. -/
theorem At118At.run_fields [CallShape] {a : BuildArgs} (h1 : At118At cold rt HS me (S + 8) σ T pool wp cell tb sc mx d σ1 m1)
    (h : ProveExecutionFreedPre callRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx) (hL : LayoutPre (S + hF.P + 8) σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (ha : a.At proveBuildLoc m1 m1.dmem) : RunFields e program ks a := by
  let H0 : HoldSet := ⟨fun _ ↦ False, [], mx.dmem, fun _ ↦ 0, fun _ ↦ 0⟩
  obtain ⟨bs, F⟩ := callerFacts_of_ok (H := H0) h1.head h1.layout (headRepr_run Block) h hL hC (fun _ _ _ _ h ↦ h) (fun _ _ _ _ h ↦ h) fun _ _ _ _ _ h ↦ h
  obtain ⟨⟨-, -, hprog, hex, hv, -⟩, -⟩ := id h
  have hun : e.unconstrainedReads = [] := by
    obtain ⟨g, hR, -⟩ := id hex
    have := (ProverAsm.Bus.X64.wordAt_of_usizeAt hR.urLen).2
    rw [h1.reads] at this
    exact List.length_eq_zero_iff.mp this.symm
  obtain ⟨g, buf, cap, inputs, B⟩ := argBytes_of_at118 F hun hprog hex hv
  have E := ha.fields (B.at_ _ fun _ _ ↦ rfl)
  exact ⟨E.prog, E.mem, E.trace, E.bytecodeCount, E.counts, E.cycles, E.memUsed, E.blocks⟩

/-- **69 in the actual run**, from `prove_execution`'s entry. -/
theorem run_at69 [CallShape] (h : ProveExecutionFreedPre callRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx) (hL : LayoutPre (S + hF.P + 8) σ mx) (hA : At69 mx d) :
    RunAt69 rt S e program ks ebl kbl σ mx d := by
  obtain ⟨_, _, hh, -, -⟩ := headPre_of (headRepr_run Block) h
  obtain ⟨⟨hrt, -, hp, he, hv, hlive, hoff, -, -, -, -, hobj⟩, -⟩ := id h
  have same : ∀ {q : BitVec 64}, ¬ scratchRet mx (S + hF.P + 8) q → d.dmem.get? q = mx.dmem.get? q := fun hq ↦ hA.same _ fun hf ↦ hq (scratch_ret (frame_in hh.run hf))
  have hex : execAt d = reg mx .rdx := by
    show BitVec.ofNat 64 (wordOf d.dmem (rspOf d + BitVec.ofNat 64 192) 8) = _
    rw [hA.exec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hcx : reg d .rcx = reg mx .rcx := hA.args .rcx (by simp)
  have obj : ∀ o ∈ [((reg mx .rdx, 296) : HeapBlock), (reg mx .rcx, 24)], ∀ q, InRange o.1 o.2 q → d.dmem.get? q = mx.dmem.get? q := fun o ho q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    exact same ((hobj o (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢; tauto)).2.2 i hi).2
  obtain ⟨m1, m2⟩ := run_move he hv (d' := d.dmem) (fun q hq ↦ hq.elim (obj (reg mx .rdx, 296) (by simp) q) (obj (reg mx .rcx, 24) (by simp) q)) fun b hb q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    exact same (hoff b (by rw [List.append_assoc]; exact List.mem_append_right _ hb) i hi)
  refine ⟨hA, ?_, ?_, fun t ↦ ?_, by rwa [hex], by rwa [hcx], hA.layoutPre hh hL⟩
  · show wordOf d.dmem (ProverAsm.Statement.Commit.off (reg d .rsi) 16) 8 = _
    rw [show reg d .rsi = reg mx .rsi from hA.args .rsi (by simp), ProverX64V3Clmul.Shim.Drop.wordOf_eq_of fun i hi ↦ same (hL.off_ i hi).2,
      (ProverAsm.Bus.X64.wordAt_of_usizeAt (progAt_of_programAt hp fun b hb ↦ (hrt.2.2.1.2.2 b (hlive b (List.mem_append_left _ (List.mem_append_left _ hb)))).2.1).2).2]
  · exact ProverX64V3Clmul.Shim.ProveExec.memLen_word (hex ▸ m1)
  · show (Vector.ofFn fun t : Fin 6 ↦ wordOf d.dmem (rowCountAt d t.val) 8)[t] = _
    rw [Fin.getElem_fin, Vector.getElem_ofFn]
    exact ProverX64V3Clmul.Shim.ProveExec.rows_word (hex ▸ m1) t.val t.isLt

/-- **`TABLES` at 69**, from the shared memory at `prove_execution`'s entry. -/
theorem tables_at69 [CallShape] {w : DataMem} {L : List HeapBlock} (h : ProveExecutionFreedPre callRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hA : At69 mx d) (hs : SharedAt (readyVocab tb cell off σs ms).whole (S + hF.P + 8) σ H L mx) (hk : TablesKept w σ mx.dmem H) :
    PowersKept σ w d.dmem := by
  obtain ⟨_, _, hh, -, -⟩ := headPre_of (headRepr_run Block) h
  have same : ∀ q, H q → d.dmem.get? q = mx.dmem.get? q := fun q hq ↦ hA.same _ fun hf ↦ (hs.2 q (.inl hq)).1 (scratch_ret (frame_in hh.run hf))
  have hd := (readyVocab tb cell off σs ms).whole.Sh.step hs.1 ⟨rfl, rfl⟩ (run_at69 h hL hA).pre.2.2.2.1.2.2.1 same
    (fun p hp ↦ ((readyVocab tb cell off σs ms).whole.Sh.off hs.1 p hp).2.1) (fun _ hb _ ↦ hb) fun _ hb ↦ .inl hb
  obtain ⟨M, t, hv, -⟩ := vocab_iff.1 hd
  refine TablesKept.powers (H := H) (fun hb ↦ ⟨fun p hp ↦ ⟨((hk hb).1 p hp).1, (same p ((hk hb).1 p hp).1).trans ((hk hb).1 p hp).2⟩, (hk hb).2⟩) hv.ready.tables

/-- **A `TABLES` that is in the shared memory at `prove_execution`'s entry** is in it at 118. -/
theorem At118At.tables [CallShape] {w : DataMem} {V : ExecVocab} {L : List HeapBlock} (h1 : At118At cold rt HS me (S + 8) σ T pool wp cell tb sc mx d σ1 m1)
    (h : ProveExecutionFreedPre callRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx) (hs : SharedAt V (S + hF.P + 8) σ H L mx) (hk : TablesKept w σ mx.dmem H) :
    TablesKept w σ1 m1.dmem H := fun hb ↦ by
  have Q := h1.quiet_mem (X := H) h fun q hq ↦ ⟨(V.Sh.off hs.1 q hq).1, (V.Sh.off hs.1 q hq).2.1, (hs.2 q (.inl hq)).1⟩
  obtain ⟨k1, k2⟩ := hk hb
  refine ⟨fun p hp ↦ ⟨(k1 p hp).1, (Q.same p (k1 p hp).1).trans (k1 p hp).2⟩, fun b hm ↦ ⟨Q.keep b (k2 b hm).1 ?_, (k2 b hm).2⟩⟩
  have h0 := inRange_self (a := b.1) (k2 b hm).2
  exact ⟨b.1, (k1 _ (.inr ⟨b, hm, h0⟩)).1, h0⟩

end

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb cell : BitVec 64} {off Sw So cd : Nat}
  {Hm : DataMem → BitVec 64 → Prop} {Block : Type} {C : Callees (EntryTypes RunTrace Block)} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **`prove_execution_published` for any causes `Lc` of a stop in `layout_of`** that have a failed allocation. -/
theorem prove_execution_published_causes_on [CallShape] {Bs : HeapBlock → Prop} {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ σ1 : RtState} {H : BitVec 64 → Prop} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock} {m mx : MachineData}
    {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m)
    (hran : C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks))
    (he : SharedEntry (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m (b.S - 1024) σ1 H x program bl e ks ebl kbl x.rho mx)
    (hc : ProverX64V3Clmul.Shim.CpuProve.AtCall (fun d ↦ ∃ T, TopologyAt T d) m bl (ebl ++ kbl) mx) (hkb : BlocksAt Bs m (b.S - 1024) σ1 H (ebl ++ kbl) mx) (hb : TablesBuilt mx.dmem)
    (hk : TablesKept m.dmem σ1 mx.dmem H) :
    b.S - 1024 = execStack b + hF.P + 8 ∧ LayoutPre (execStack b + hF.P + 8) σ1 mx ∧ ∃ (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      Eventually (step1 Host.exe) (FromEntryOf Lc cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps mx
        fun σ' hold a m1 st ↦ RetainedWith Bs (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd σ' tb off x (reg mx .r8) hold a m1 st ∧
          RunFields e program ks a ∧ PowersKept σ' m.dmem m1.dmem) ⟨mx, Host.addrOf cd⟩ := by
  have h1 := B.build
  have h2 := B.layout
  have hP : hF.P = 2936 := rfl
  have hS : b.S - 1024 = execStack b + hF.P + 8 := by
    show b.S - 1024 = b.S - 3968 + hF.P + 8
    omega
  have hS8 : execStack b = b.S - 3968 := rfl
  have hpre := he.1
  have hlive : ∀ y ∈ bl, NoWrap y.1 y.2 := fun y hy ↦ (hpre.1.1.2.2.1.2.2 y (hpre.1.2.2.2.2.2.1 y (by simp [hy]))).2.1
  obtain ⟨hrun, hspan⟩ := hX e ks hran
  have hz : RunSizes mx := runSizes_of hrun hpre.1.2.2.1 hlive hpre.1.2.2.2.1
  obtain ⟨hL, hM, hC, hstk⟩ := he.caller A.pre hc (by omega) (by omega) A.places hz
  have ht := he.topology hc.known
  have he' := he
  rw [hS] at he' hL hstk hkb
  have hlib := contracts_up B.contracts.1 (Nat.le_refl _)
  have hcell : cell = tb + addrOf workerIdDtpoffLabel := B.contracts.1.2.1
  subst hcell
  have hB : ColdLibs b.rt (execStack b + 8) b.rt.budget (b.rt.budget + 51888) (max b.rt.budget 39656) b.rt.budget (b.rt.budget + 8) tb off :=
    ColdLibs.of_contracts B.contracts B.df (by omega) B.worker
  obtain ⟨cold, T, pool, wp, sc, -, hrun'⟩ := from_entry_causes hLc (C := C) (Q := fun σ' hold a m1 st ↦ (BuildRest (execStack b + 8) σ' tb off a m1 ∧ GPowTablesAt σ' m1.dmem) ∧
      (PacketCuts b.rt (execStack b + 8) cd σ' tb off x (reg mx .r8) hold a m1 st ∧ Runs Host.exe ⟨m1, Host.addrOf (cd + 118)⟩ st) ∧
      (∀ q ∈ buildFreed a m1, q ∈ ebl ++ kbl) ∧
      ((∃ M t, ReadyFrom (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m σ' tb off M m1 ∧
          BuildFrom (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m (execStack b + 8) σ' tb M t a m1 ∧ BlocksFrom Bs m σ' M a m1) →
        ∃ M t, ReadyFrom (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m σ' tb off M m1 ∧
            BuildFrom (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m (execStack b + 8) σ' tb M t a m1 ∧ BlocksFrom Bs m σ' M a m1 ∧
          RetainedCuts b.rt (execStack b + 8) cd σ' M tb off x (reg mx .r8) hold a m1 st))
    K he' A.shared.image A.shared.writes A.shared.hole ht hb L.build L.path B.df (by omega)
    hlib.2.2.2.2.2.2.2.2.1 (LayoutCall.of_run K (LayoutLib.of_contracts B.contracts.1 (Nat.le_add_right _ 176)) E (by omega) (by omega) (by omega) (by omega))
    hstk hL hM hC hrun hspan (A.made.stacked hv) rfl fun σ' hold a m1 F R hpow hfr ↦ by
      by_cases hg : ∃ M t, ReadyFrom (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m σ' tb off M m1 ∧
          BuildFrom (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m (execStack b + 8) σ' tb M t a m1 ∧ BlocksFrom Bs m σ' M a m1
      · obtain ⟨M, t, hM, hB', hBl⟩ := id hg
        exact (reached (packets_retained_all K F hB hpow R hM.ready hM.safe)).mono fun _ hx ↦ ⟨⟨R, hpow.1⟩, ⟨hx.1.packets, hx.2⟩, hfr, fun _ ↦ ⟨M, t, hM, hB', hBl, hx.1⟩⟩
      · exact (reached (packets_run K F hB hpow R)).mono fun _ hx ↦ ⟨⟨R, hpow.1⟩, hx, hfr, fun h ↦ absurd h hg⟩
  refine ⟨hS, hL, cold, T, pool, wp, sc, hrun'.mono fun st hx ↦ ?_⟩
  cases hx with
  | build d m1 σ' a runs at_ entry cut =>
    exact .build d m1 σ' a runs at_ entry ⟨⟨cut.2.1, cut.1.1, cut.2.2.2 (he'.build118 A.shared.image A.shared.writes at_ cut.1.1.image cut.2.2.1 hkb)⟩,
      At118At.run_fields at_ he'.1 hL hC entry.args, (At118At.tables at_ he'.1 he'.2.1 hk).powers cut.1.2⟩
  | front err => exact .front err
  | layout d runs h69 stop => exact .layout d runs h69 stop

/-- **`prove_execution_published_causes_on` for the C entry's program** (`shimRepr`). -/
theorem prove_execution_published_causes {Bs : HeapBlock → Prop} {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ σ1 : RtState} {H : BitVec 64 → Prop} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock} {m mx : MachineData}
    {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m)
    (hran : C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks))
    (he : SharedEntry (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m (b.S - 1024) σ1 H x program bl e ks ebl kbl x.rho mx)
    (hc : ProverX64V3Clmul.Shim.CpuProve.AtCall (fun d ↦ ∃ T, TopologyAt T d) m bl (ebl ++ kbl) mx) (hkb : BlocksAt Bs m (b.S - 1024) σ1 H (ebl ++ kbl) mx) (hb : TablesBuilt mx.dmem)
    (hk : TablesKept m.dmem σ1 mx.dmem H) :
    b.S - 1024 = execStack b + hF.P + 8 ∧ LayoutPre (execStack b + hF.P + 8) σ1 mx ∧ ∃ (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      Eventually (step1 Host.exe) (FromEntryOf Lc cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps mx
        fun σ' hold a m1 st ↦ RetainedWith Bs (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd σ' tb off x (reg mx .r8) hold a m1 st ∧
          RunFields e program ks a ∧ PowersKept σ' m.dmem m1.dmem) ⟨mx, Host.addrOf cd⟩ :=
  prove_execution_published_causes_on hLc K L E B hv hX A hran he hc hkb hb hk

/-- **`prove_execution_retained_blocks_on` for the entry `mx` with the runtime at `σ1` and the run `e`**: at the build's start the arguments are the run's (`RunFields`), and a `TABLES` that was built at
`cpu::prove`'s entry `m` is there as it was (`PowersKept`). At the entry's side also the bounds that the start of `layout_of` needs. -/
theorem prove_execution_published_on [CallShape] {Bs : HeapBlock → Prop} (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ σ1 : RtState} {H : BitVec 64 → Prop} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock} {m mx : MachineData}
    {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m)
    (hran : C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks))
    (he : SharedEntry (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m (b.S - 1024) σ1 H x program bl e ks ebl kbl x.rho mx)
    (hc : ProverX64V3Clmul.Shim.CpuProve.AtCall (fun d ↦ ∃ T, TopologyAt T d) m bl (ebl ++ kbl) mx) (hkb : BlocksAt Bs m (b.S - 1024) σ1 H (ebl ++ kbl) mx) (hb : TablesBuilt mx.dmem)
    (hk : TablesKept m.dmem σ1 mx.dmem H) :
    b.S - 1024 = execStack b + hF.P + 8 ∧ LayoutPre (execStack b + hF.P + 8) σ1 mx ∧ ∃ (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps mx
        fun σ' hold a m1 st ↦ RetainedWith Bs (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd σ' tb off x (reg mx .r8) hold a m1 st ∧
          RunFields e program ks a ∧ PowersKept σ' m.dmem m1.dmem) ⟨mx, Host.addrOf cd⟩ :=
  let ⟨h1, h2, cold, T, pool, wp, sc, h⟩ := prove_execution_published_causes_on ProverAsm.Contract.Prove.EntryImage.hasAlloc_cause K L E B hv hX A hran he hc hkb hb hk
  ⟨h1, h2, cold, T, pool, wp, sc, h.mono fun _ ↦ FromEntryOf.main⟩

/-- **`prove_execution_published_on` for the C entry's program** (`shimRepr`). -/
theorem prove_execution_published {Bs : HeapBlock → Prop} (K : RunCode cd) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ σ1 : RtState} {H : BitVec 64 → Prop} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock} {m mx : MachineData}
    {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} (hv : ProverAsm.Statement.ValidInput x) {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    (hX : RunsProgAt C x program img steps) (A : AtProve b tb cell off Hm x σ program bl m)
    (hran : C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks))
    (he : SharedEntry (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m (b.S - 1024) σ1 H x program bl e ks ebl kbl x.rho mx)
    (hc : ProverX64V3Clmul.Shim.CpuProve.AtCall (fun d ↦ ∃ T, TopologyAt T d) m bl (ebl ++ kbl) mx) (hkb : BlocksAt Bs m (b.S - 1024) σ1 H (ebl ++ kbl) mx) (hb : TablesBuilt mx.dmem)
    (hk : TablesKept m.dmem σ1 mx.dmem H) :
    b.S - 1024 = execStack b + hF.P + 8 ∧ LayoutPre (execStack b + hF.P + 8) σ1 mx ∧ ∃ (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches),
      Eventually (step1 Host.exe) (FromEntry cold C b.rt (execStack b) cd σ1 T pool wp cell tb sc off x program e ks bl ebl kbl x.rho img steps mx
        fun σ' hold a m1 st ↦ RetainedWith Bs (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m b.rt (execStack b + 8) cd σ' tb off x (reg mx .r8) hold a m1 st ∧
          RunFields e program ks a ∧ PowersKept σ' m.dmem m1.dmem) ⟨mx, Host.addrOf cd⟩ :=
  prove_execution_published_on K L E B hv hX A hran he hc hkb hb hk

end

#guard_axioms run_at69
#guard_axioms prove_execution_published
#guard_axioms prove_execution_published_causes

end ProverAsm.Contract.Prove.Handoff
