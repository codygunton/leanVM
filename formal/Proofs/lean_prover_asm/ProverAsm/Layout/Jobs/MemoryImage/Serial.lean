module

public import ProverAsm.Layout.Jobs.MemoryImage.Walks
public import ProverAsm.Layout.Jobs.MemoryImage.Site
public import ProverAsm.Contract.Layout.BuildCallees
public import ProverX64V3Clmul.Runtime.Common
public import ProverAsm.Heavy
public meta import ProverAsm.Layout.Jobs.MemoryImage.Walks

/-!
# The memory image's closure called directly

`layout::build` calls the memory image's closure directly at directive `2335` when it does not dispatch
(fewer than `2048` cells, or one thread): `closure(&env, 0, cells / 1024)`, on the claim `[0, ⌊cells / 1024⌋)`
of the worker running it.

- `empty_run`: on a claim with `stop ≤ start` the closure returns at once (`wZ`: its prologue, the
  emptiness test, its epilogue), memory changed only on its stack, the runtime as it was;
- `memoryImage_serial`: the direct call's contract, the claim `[0, ⌊cells / 1024⌋)`: `empty_run` when it is
  empty, the trampoline's contract (`MemoryImageJobSpec`) otherwise. The closure needs `480` bytes of stack
  of its own; the caller's call takes `8` more.
-/

namespace ProverAsm.Layout.Jobs.MemoryImage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Witness.Closure5Closure2
open ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (unwrittenCellLabel)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverX64V3Clmul.Runtime (df_then rtStep_of_offRt)

public section

theorem entry_rs : entry.rs = [(17, 488), (5, 32), (18, 8), (19, 32)] := rfl

theorem entry_ro : entry.ro = [1, 2, 3] := rfl

/-- **Bytes off a range are apart from its part**: `n` bytes from `a` none of which is among the `M` bytes
from `Y`, which hold the `L` bytes from `F`. -/
theorem apart_of_out {Y a F : BitVec 64} {M n L : Nat} (hY : Y.toNat + M ≤ 2 ^ 64)
    (ha : a.toNat + n ≤ 2 ^ 64) (hn : 0 < n) (hL : 0 < L) (hF1 : Y.toNat ≤ F.toNat) (hF2 : F.toNat + L ≤ Y.toNat + M)
    (h : ∀ i < n, ¬ InRange Y M (a + BitVec.ofNat 64 i)) :
    F.toNat + L ≤ a.toNat ∨ a.toNat + n ≤ F.toNat := by
  by_contra hc
  have hi : (if F.toNat ≤ a.toNat then 0 else F.toNat - a.toNat) < n := by split <;> omega
  refine h _ hi ((ProverX64V3Clmul.Runtime.inRange_iff hY).mpr ?_)
  rw [toNat_add_ofNat _ _ (by split <;> omega)]
  split <;> omega

/-- Byte `i` of the `32` bytes from `a`, among the four words at `a`, `a + 8`, `a + 16` and `a + 24`. -/
theorem mapped32 {d : DataMem} {a : BitVec 64} {v0 v1 v2 v3 : Nat} (h0 : WordAt d a 8 v0)
    (h1 : WordAt d (a + 8#64) 8 v1) (h2 : WordAt d (a + 16#64) 8 v2) (h3 : WordAt d (a + 24#64) 8 v3) :
    Mapped d a 32 := by
  intro i hi
  have e : ∀ o, o ≤ i → a + BitVec.ofNat 64 i = a + BitVec.ofNat 64 o + BitVec.ofNat 64 (i - o) :=
    fun o ho ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' ho]
  by_cases b0 : i < 8
  · exact h0.1 i b0
  by_cases b1 : i < 16
  · rw [e 8 (by omega)]; exact h1.1 _ (by omega)
  by_cases b2 : i < 24
  · rw [e 16 (by omega)]; exact h2.1 _ (by omega)
  · rw [e 24 (by omega)]; exact h3.1 _ (by omega)

section
variable [Host] {k : Nat}

/-- The entry's ghosts. -/
abbrev gE (m : MachineData) : Nat → BitVec 64 :=
  entryG m 480 [("memcpy@GOTPCREL", 8), (unwrittenCellLabel, 32)]

theorem entry_regions {g : Nat → BitVec 64} {d : MachineData} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (entry.envAt k g d).regions[r]? = some (b, n)) :
    (r = 0 ∧ b = g 17 ∧ n = 488) ∨ (r = 1 ∧ b = g 5 ∧ n = 32) ∨ (r = 2 ∧ b = g 18 ∧ n = 8) ∨
      (r = 3 ∧ b = g 19 ∧ n = 32) := by
  have h' : (entry.rs[r]?).map (fun p ↦ (g p.1, p.2)) = some (b, n) := by
    rw [← Cut.regions_get]; exact h
  rw [entry_rs] at h'
  match r, h' with
  | 0, h' => simp at h'; exact .inl ⟨rfl, h'.1.symm, h'.2.symm⟩
  | 1, h' => simp at h'; exact .inr (.inl ⟨rfl, h'.1.symm, h'.2.symm⟩)
  | 2, h' => simp at h'; exact .inr (.inr (.inl ⟨rfl, h'.1.symm, h'.2.symm⟩))
  | 3, h' => simp at h'; exact .inr (.inr (.inr ⟨rfl, h'.1.symm, h'.2.symm⟩))
  | r + 4, h' => simp at h'

theorem gE_17 (m : MachineData) : gE m 17 = rspOf m - 480#64 := by
  show entryG _ _ _ 17 = _
  rw [entryG_low (by decide)]; rfl

theorem gE_5 (m : MachineData) : gE m 5 = reg m .rdi := by
  show entryG _ _ _ 5 = _
  rw [entryG_low (by decide)]; exact fixedG_reg m 480 .rdi

theorem gotAddr_memcpy : gotAddr "memcpy" = (Kraken.Labels.label! "memcpy@GOTPCREL").toBitVec := by
  simp [gotAddr, gotLabel]

theorem gE_18 (m : MachineData) : gE m 18 = gotAddr "memcpy" := by
  rw [gotAddr_memcpy]
  show entryG _ _ _ 18 = _
  unfold entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl

theorem gE_19 (m : MachineData) : gE m 19 = addrOf unwrittenCellLabel := by
  show entryG _ _ _ 19 = _
  unfold entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl

/-- **An empty claim**: from the entry, the claim `[start, stop)` empty, the closure returns at once, memory
changed only on its stack (`480` bytes), the callee-saved registers kept and the direction flag clear: the
claim's post with the runtime as it was. -/
theorem empty_run (hp : Placed code k) (hdk : DfKept) {S : Nat} (hS : 480 ≤ S) {rt : Runtime}
    {T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {y : MemoryImageEnv} {vt cell : BitVec 64}
    {mem : ProverAsm.Model.Witness.Columns.Memory} {gpow : Array LeanVM.Parameters.K} {cells : Nat}
    {c : Claim} (hc : c.stop ≤ c.start) {σ : RtState} {lines : Nat → BitVec 64 × Nat} {m : MachineData}
    (hpre : ClaimPre S (memoryImageJob y.data vt cells) cell (MemoryImageInv y mem gpow cells)
      (MemoryImageJ y mem gpow cells) (fun _ _ ↦ True) c m)
    (hrt : RtAt rt σ m.dmem) (htls : TlsScratch σ T tbs off lines m.dmem)
    (hoff : ∀ p, MemoryImageJ y mem gpow cells p ∨ scratchRet m S p → OffRt σ T tbs off lines p) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ClaimPost S (wordsEff y.cols 1024 cells (memVal mem gpow)) Eq σ σ T lines lines c m st.data ∧
      RtStep rt T tbs off σ lines σ lines m st.data)
      ⟨m, Kraken.label! memoryImageTrampoline⟩ := by
  obtain ⟨hrdi, hrsi, hrdx, hst, -, hJ, -, hinv, -, hdf⟩ := hpre
  obtain ⟨h0, h1, h2, h3, -, -, -, -, -, -, -, -, hunw, -, -, -, hrw⟩ := hinv
  have hentry : Kraken.label! memoryImageTrampoline = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hentry]
  have hr1 := hst.1
  have hr2 := hst.2.1
  have hX : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := (rspOf m).isLt; omega
  have hF : (rspOf m - 480#64).toNat = (rspOf m).toNat - 480 := by
    rw [BitVec.toNat_sub]; have := (rspOf m).isLt; simp only [BitVec.toNat_ofNat]; omega
  -- The regions: the frame, the environment, `memcpy`'s GOT slot, `Cell::UNWRITTEN`.
  have rData : (y.data, 32) ∈ memoryImageReads y mem gpow := by simp [memoryImageReads]
  have rUnw : (addrOf unwrittenCellLabel, 32) ∈ memoryImageReads y mem gpow := by
    simp [memoryImageReads]
  have hdnw : NoWrap y.data 32 := hrw _ rData
  have hunw' : NoWrap (addrOf unwrittenCellLabel) 32 := hrw _ rUnw
  obtain ⟨hgot, hgnw, -⟩ := hrt.2.2.1 "memcpy" (by decide)
  have hjob : ∀ (a : BitVec 64) (N : Nat), (a, N) ∈ memoryImageReads y mem gpow →
      ∀ i < N, MemoryImageJ y mem gpow cells (a + BitVec.ofNat 64 i) := fun a N ha i hi ↦
    ⟨(a, N), List.mem_append_right _ ha, by
      show ((a + BitVec.ofNat 64 i) - a).toNat < N
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega⟩
  have hstk : (rspOf m - BitVec.ofNat 64 S).toNat + (S + 8) ≤ 2 ^ 64 := by rw [hX]; omega
  have apartF : ∀ {a : BitVec 64} {N : Nat}, a.toNat + N ≤ 2 ^ 64 → 0 < N →
      (∀ i < N, ¬ scratchRet m S (a + BitVec.ofNat 64 i)) →
      (rspOf m - 480#64).toNat + 488 ≤ a.toNat ∨ a.toNat + N ≤ (rspOf m - 480#64).toNat :=
    fun ha hn h ↦ apart_of_out hstk ha hn (by decide) (by rw [hX, hF]; omega) (by rw [hX, hF]; omega) h
  have hwf : (entry.envAt k (gE m) m).WFRo := by
    refine ⟨fun r b n h ↦ ?_, fun r b n h i hi ↦ ?_, fun r r' b b' n n' hr hne h h' ↦ ?_⟩
    · rcases entry_regions h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · rw [gE_17, hF]; omega
      · rw [gE_5, hrdi]; exact hdnw
      · rw [gE_18]; exact hgnw
      · rw [gE_19]; exact hunw'
    · show (m.dmem.get? _).isSome
      rcases entry_regions h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · rw [gE_17]
        have := hst.2.2 (S - 480 + i) (by omega)
        rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 480 + i) =
          rspOf m - 480#64 + BitVec.ofNat 64 i by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
            have := (rspOf m).isLt
            omega] at this
      · rw [gE_5, hrdi]; exact mapped32 h0 h1 h2 h3 i hi
      · rw [gE_18]; exact hgot.1 i hi
      · rw [gE_19]; rw [hunw i (by simpa using hi)]; rfl
    · have hro : (entry.envAt k (gE m) m).roRegions = [1, 2, 3] := rfl
      have hr0 : r = 0 := by
        rcases entry_regions h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
        · rfl
        all_goals exact (hr (by rw [hro]; decide)).elim
      subst hr0
      rcases entry_regions h with ⟨-, rfl, rfl⟩ | ⟨h0', -⟩ | ⟨h0', -⟩ | ⟨h0', -⟩
      · rw [gE_17]
        rcases entry_regions h' with ⟨rfl, -⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
        · exact absurd rfl hne
        · rw [gE_5, hrdi]
          exact apartF hdnw (by decide) fun i hi hs ↦ hJ _ hs (hjob _ _ rData i hi)
        · rw [gE_18]
          exact apartF hgnw (by decide) fun i hi hs ↦ (hoff _ (.inr hs)).2.1 "memcpy" (by decide) i hi (by
            simp [InRange])
        · rw [gE_19]
          exact apartF hunw' (by decide) fun i hi hs ↦ hJ _ hs (hjob _ _ rUnw i hi)
      all_goals cases h0'
  -- The label words: `memcpy`'s slot holds `memcpy`, `Cell::UNWRITTEN` zeros.
  have hlab : ∀ w ∈ labWords, ∀ i < w.n,
      m.dmem.get? ((entry.envAt k (gE m) m).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (NativeRustcX64.Sym.byteOf (w.v.eval (entry.envAt k (gE m) m)) i) := by
    have b2 := entry_label_base (fsz := 480) (rest := [(5, 32)])
      (labs := [("memcpy@GOTPCREL", 8), (unwrittenCellLabel, 32)]) (lw := labWords) (ret := 0)
      (ro := [1, 2, 3]) (bd := []) (m0 := m) (k := k) (j := 0) (by decide)
    have b3 := entry_label_base (fsz := 480) (rest := [(5, 32)])
      (labs := [("memcpy@GOTPCREL", 8), (unwrittenCellLabel, 32)]) (lw := labWords) (ret := 0)
      (ro := [1, 2, 3]) (bd := []) (m0 := m) (k := k) (j := 1) (by decide)
    have hb2 : (entry.envAt k (gE m) m).base 2 = gotAddr "memcpy" := by rw [gotAddr_memcpy]; exact b2
    have hb3 : (entry.envAt k (gE m) m).base 3 = addrOf unwrittenCellLabel := b3
    intro w hw i hi
    simp only [labWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · change i < 8 at hi
      show m.dmem.get? ((entry.envAt k (gE m) m).base 2 + BitVec.ofNat 64 (0 + i)) =
        some (NativeRustcX64.Sym.byteOf (Kraken.Labels.label! "memcpy").toBitVec i)
      rw [hb2, Nat.zero_add, hgot.byte hi, NativeRustcX64.Sym.byteOf, Nat.pow_mul]
    all_goals
      change i < 8 at hi
      change m.dmem.get? ((entry.envAt k (gE m) m).base 3 + _) = _
      rw [hb3, hunw _ (by simp; omega), List.getElem_replicate]
      simp [Sym.eval, NativeRustcX64.Sym.byteOf]
  have hA := At2.entry2 (k := k) (Out := fun _ ↦ False) (H := fun _ _ ↦ False) (P := fun _ _ ↦ True)
    hwf hlab (fun _ _ _ _ _ _ h ↦ h) trivial
  have hcalls : ∀ r : Reg64, (entry.envAt k (gE m) m).vars r.idx = reg m r := hA.fixed.regs
  -- The walk: the emptiness test holds, so the epilogue and the return.
  have hrun : Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      Saved m st.data ∧ SameOutside m.dmem st.data.dmem (scratch m S)) ⟨m, Host.addrOf (k + 0)⟩ := by
    refine At2.walk hp hA wZ_leaves ⟨trivial, trivial, trivial⟩
      ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, fun st' ⟨_, hc', _⟩ ↦ ?_, trivial⟩
    · obtain ⟨hpc', hsp', hsv, -⟩ := At2.exit hA hm hpc wZ_exit
      refine .done _ ⟨hpc', hsp', hsv, fun p hp' ↦ ?_⟩
      refine hm.sameOutside_within hA.wf wZ_within p fun ⟨q, hq, b, sz, hb, hlo, hhi⟩ ↦ hp' ?_
      simp only [List.mem_singleton] at hq
      subst hq
      rcases entry_regions hb with ⟨-, rfl, rfl⟩ | ⟨h0', -⟩ | ⟨h0', -⟩ | ⟨h0', -⟩
      · have e17 : entryG m 480 [("memcpy@GOTPCREL", 8), (unwrittenCellLabel, 32)] 17 =
            rspOf m - 480#64 := gE_17 m
        rw [e17, hF] at hlo hhi
        simp only at hlo hhi
        unfold scratch InRange
        rw [BitVec.toNat_sub, hX]
        have := p.isLt
        omega
      all_goals cases h0'
    · exfalso
      have hc1 : zc.eval (entry.envAt k (gE m) m) = false := hc'.1
      have e4 : (entry.envAt k (gE m) m).vars 4 = reg m .rsi := hcalls .rsi
      have e3 : (entry.envAt k (gE m) m).vars 3 = reg m .rdx := hcalls .rdx
      have hz : zc.eval (entry.envAt k (gE m) m) = !((reg m .rsi).ult (reg m .rdx)) := by
        show (!(CmpOp.apply .ult .W64 ((entry.envAt k (gE m) m).vars 4)
          ((entry.envAt k (gE m) m).vars 3))) = _
        rw [e4, e3, CmpOp.apply, low_W64, low_W64]
      rw [hz] at hc1
      have : (reg m .rsi).toNat < (reg m .rdx).toNat := by simpa [BitVec.ult] using hc1
      omega
  refine df_then hdk hrun fun st ⟨hpc, hsp, hsv, hso⟩ hdf' ↦ .done _ ⟨hpc, hsp, ⟨⟨m.dmem, ?_, ?_⟩, hsv, ?_⟩, ?_⟩
  · simp [wordsEff, loopEff, Nat.sub_eq_zero_of_le hc]
  · exact hso.mono fun p h ↦ .inl h
  · exact hdf'.trans hdf
  · exact rtStep_of_offRt hrt htls hsv.2 hso fun p h ↦ hoff p (.inr (by
      unfold scratch InRange at h; unfold scratchRet InRange; omega))

/-- **The direct call of the memory image's closure** (directive `2335`): on the claim `[0, ⌊cells / 1024⌋)` of
a worker `w < T`, under the trampoline's contract with `S ≥ 480` bytes of stack, the closure returns with the
claim's effect (the blocks' words of the four columns) and the runtime's state as the contract states it, or
stops (a failed bound check). When the claim is empty it returns at once (`empty_run`). -/
theorem memoryImage_serial (hp : Placed code k) (hdk : DfKept) {S : Nat} (hS : 480 ≤ S) {rt : Runtime}
    {off : Nat} {cell : BitVec 64} (hj : MemoryImageJobSpec rt S off cell) {T : Nat} {tbs : Nat → BitVec 64}
    {y : MemoryImageEnv} {vt : BitVec 64} {mem : ProverAsm.Model.Witness.Columns.Memory}
    {gpow : Array LeanVM.Parameters.K} {cells w : Nat} (hw : w < T) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) :
    SpecOrStop (Kraken.label! memoryImageTrampoline)
      (fun m ↦ ClaimPre S (memoryImageJob y.data vt cells) cell (MemoryImageInv y mem gpow cells)
          (MemoryImageJ y mem gpow cells) (fun _ _ ↦ True) ⟨0, cells / 1024, w⟩ m ∧
        RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        ∀ p, MemoryImageJ y mem gpow cells p ∨ scratchRet m S p → OffRt σ T tbs off lines p)
      (fun m m' ↦ ∃ σ' lines', ClaimPost S (wordsEff y.cols 1024 cells (memVal mem gpow)) Eq σ σ' T lines lines'
          ⟨0, cells / 1024, w⟩ m m' ∧ RtStep rt T tbs off σ lines σ' lines' m m') := by
  intro m ⟨hpre, hrt, htls, hoff⟩
  by_cases hn : cells / 1024 = 0
  · refine (empty_run hp hdk hS (c := ⟨0, cells / 1024, w⟩) (by simp [hn]) hpre hrt htls hoff).mono
      fun st ⟨hpc, hsp, hpost, hstep⟩ ↦ .inl ⟨hpc, hsp, σ, lines, hpost, hstep⟩
  · refine (hj T tbs y vt mem gpow cells (fun _ _ ↦ True) ⟨0, cells / 1024, w⟩
      ⟨Nat.pos_of_ne_zero hn, le_rfl, hw⟩ σ lines m
      ⟨hpre, ⟨fun _ h ↦ (nomatch h), fun _ h ↦ (nomatch h)⟩, hrt, htls, hoff⟩).mono fun st h ↦ ?_
    rcases h with ⟨hpc, hsp, σ', lines', hpost, hstep, -⟩ | h
    · exact .inl ⟨hpc, hsp, σ', lines', hpost, hstep⟩
    · exact .inr h

end

end

#guard_axioms empty_run
#guard_axioms memoryImage_serial

end ProverAsm.Layout.Jobs.MemoryImage
