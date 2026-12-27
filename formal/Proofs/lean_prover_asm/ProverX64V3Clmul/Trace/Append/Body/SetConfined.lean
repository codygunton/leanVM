module

public import ProverX64V3Clmul.Trace.Append.Body.SetViewJob

/-!
# The `SET` job's rows apart and its claims confined (x86-64)

`drow_rowsApart` … `drow_hap` (`DrowDispatch.lean`) for the `SET` table's `.srow` job `tLayout .set C hv dp cp`, from `SPool`'s own
job witnesses at `POOL`'s test (`SRaw`, `SPool.raw`):

- `ssrc_cell`: the dispatcher's `WORKER_ID` is no `SSrc` byte (`Loose` at the entry, `looseS_off`).
- `set_rowsApart`: the rows apart from each other (one chunk's rows by their 16-byte offsets, distinct chunks by the resize's
  `sep`) and from `WORKER_ID` (`set_rowWhere`, `ssrc_cell`).
- `set_readsOff`: the trampoline's reads off the rows (the invariant's `apart`) and off `WORKER_ID` (a frame word, or `SSrc`).
- `set_confinedR`, `set_hap`: the claims `Confined` to their rows and the reads, and apart.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}
  {σT : RtState} {dT : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat}
  {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64} {dJ : DataMem}

/-- **The dispatcher's `WORKER_ID` is no `SSrc` byte**: such a byte is `Loose` at the entry, so none of the dispatch's reads. -/
theorem ssrc_cell (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (hE : SLoopEndAt rt S C m σT dT m0 σL hv l)
    {q : BitVec 64} (hc : InRange C.cell 8 q) (hq : SSrc C m0 σL q) : False :=
  (looseS_off h hT (ssrc_loose hT hE hq)).1 (.inl (.inr (.inr (.inr (.inl hc)))))

/-- **The `SET` job's rows are apart** (`RowsApart .srow`): from each other (one chunk's rows by their offsets, distinct chunks
by the resize's `sep`) and from the dispatcher's `WORKER_ID` (`ssrc_cell`). -/
theorem set_rowsApart (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (hE : SLoopEndAt rt S C m σT dT m0 σL hv l)
    (hA : AState rt S m (setKr C m) (tblCtx C .set σT dT) σ hc cp (chunksOf (tblCtx C .set σT dT).E)
      (chunksOf (tblCtx C .set σT dT).E) dJ)
    {md : MachineData} (J : JobSt S C m .set hv dp cp σ md) :
    RowsApart .srow cp ((C.Q .set).tpos (C.start .set) ((C.Q .set).idx (C.Q .set).P 0)) C.cell := by
  have hla : LiveApart σ md.dmem := J.la
  have hposn := (C.Q .set).tpos_idx0 (C.start .set) _ (Nat.le_refl _)
  have hcN : ∀ {i}, i < (C.Q .set).tpos (C.start .set) ((C.Q .set).idx (C.Q .set).P 0) →
      i / 16384 < chunksOf (C.start .set + (C.Q .set).rowsBefore (C.Q .set).P 0) := fun {i} hi ↦ by
    rw [hposn] at hi
    unfold chunksOf
    omega
  have hlive : ∀ {i}, i < (C.Q .set).tpos (C.start .set) ((C.Q .set).idx (C.Q .set).P 0) →
      (cp (i / 16384), RowKind.srow.size * 16384) ∈ σ.live := fun hi ↦ J.chunks _ (hcN hi)
  -- A row's byte, as a number: in its chunk, at its offset.
  have rowNat : ∀ {i} {q : BitVec 64}, i < (C.Q .set).tpos (C.start .set) ((C.Q .set).idx (C.Q .set).P 0) →
      rowReg .srow cp i q → (cp (i / 16384)).toNat + 16 * (i % 16384) ≤ q.toNat ∧
        q.toNat < (cp (i / 16384)).toNat + 16 * (i % 16384) + 16 ∧ InRange (cp (i / 16384)) Tbl.set.cb q := by
    intro i q hi hq
    have hw := (hla.2.2 _ (hlive hi)).2.1
    have hin := inBlock_inRange (row_inBlock .srow cp i hw) hw hq
    have hw' : (cp (i / 16384)).toNat + 262144 ≤ 2 ^ 64 := hw
    have hlt : i % 16384 < 16384 := Nat.mod_lt _ (by decide)
    have e : (rowAddr .srow cp i).toNat = (cp (i / 16384)).toNat + 16 * (i % 16384) := by
      simp only [rowAddr, RowKind.size, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hq' : InRange (rowAddr .srow cp i) 16 q := hq
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at hq'
    exact ⟨hq'.1, hq'.2, hin⟩
  refine ⟨fun i i' hi hi' hne q hq hq' ↦ ?_, fun i hi j hj hq ↦ ?_⟩
  · obtain ⟨a1, a2, a3⟩ := rowNat hi hq
    obtain ⟨b1, b2, b3⟩ := rowNat hi' hq'
    by_cases hcc : i / 16384 = i' / 16384
    · rw [← hcc] at b1 b2
      have : i % 16384 = i' % 16384 := by omega
      exact hne (by rw [← Nat.div_add_mod i 16384, ← Nat.div_add_mod i' 16384, hcc, this])
    · exact (hA.sep _ (hcN hi) q a3).2 _ (hcN hi') (Ne.symm hcc) b3
  · exact ssrc_cell h hT hE (inRange_off0 hj (by decide)) (set_rowWhere hE hA J hi hq).2

/-- **The `SET` trampoline's reads are off the rows and the dispatcher's `WORKER_ID`**: the invariant's `apart`; a frame word (no
cell, a fixed byte, is `low`) or an `SSrc` byte (`ssrc_cell`). -/
theorem set_readsOff (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (hE : SLoopEndAt rt S C m σT dT m0 σL hv l)
    (hD : DstOk (tblCtx C .set σT dT) σ hc cp dp dJ) {md : MachineData} (J : JobSt S C m .set hv dp cp σ md)
    {q : BitVec 64} (hq : (tLayout .set C hv dp cp).Reads .srow q) :
    (∀ i, (tLayout .set C hv dp cp).pos 0 ≤ i → i < (tLayout .set C hv dp cp).pos (tLayout .set C hv dp cp).n →
      ¬ rowReg .srow cp i q) ∧ ¬ InRange C.cell 8 q := by
  have hP := h.toAppendCallPre
  refine ⟨fun i h0 hi ↦ (tabCtxK (k := .srow) rfl (by decide) (by decide) hP J).inv.apart q hq i h0 hi, fun hc ↦ ?_⟩
  rcases set_readsWhere hP hE hD J hq with hf | ⟨-, hm⟩
  · exact (hP.fixed q (.inl (.inr (.inr (.inr (.inl hc)))))).2.2.2.1 (frame_scr' hP hf)
  · exact ssrc_cell h hT hE hc hm

/-- **The `SET` job's claims are confined** to their tasks' rows and the trampoline's reads, none of them the dispatcher's
`WORKER_ID`. -/
theorem set_confinedR (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (hE : SLoopEndAt rt S C m σT dT m0 σL hv l)
    (hA : AState rt S m (setKr C m) (tblCtx C .set σT dT) σ hc cp (chunksOf (tblCtx C .set σT dT).E)
      (chunksOf (tblCtx C .set σT dT).E) dJ)
    (hD : DstOk (tblCtx C .set σT dT) σ hc cp dp dJ) {md : MachineData} (J : JobSt S C m .set hv dp cp σ md) :
    Confined (appendEff .srow cp (C.bytes .set) (tLayout .set C hv dp cp).pos (tLayout .set C hv dp cp).len
        (tLayout .set C hv dp cp).n)
      (appendW .srow cp (tLayout .set C hv dp cp).pos (tLayout .set C hv dp cp).len (tLayout .set C hv dp cp).n)
      (fun _ ↦ (tLayout .set C hv dp cp).Reads .srow) C.cell := by
  obtain ⟨c1, c2, c3⟩ := regions_confined
    (((rows_taskRegions (set_rowsApart h hT hE hA J) (C.bytes .set)).ranges
      (tabCtxK (k := .srow) rfl (by decide) (by decide) h.toAppendCallPre J).hc.disjoint) (tLayout .set C hv dp cp).n)
  exact ⟨c1, fun c d d' hdd p hw ↦ c2 c d d' (fun p hp ↦ hdd p (hp.elim False.elim .inr)) p hw,
    fun c i hi ↦ ⟨(c3 c i hi).1, fun hR ↦ (set_readsOff h hT hE hD J hR).2 (inRange_off0 hi (by decide))⟩⟩

/-- **`hap` for the `SET` job**: claims on ranges apart do not race. -/
theorem set_hap (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (hE : SLoopEndAt rt S C m σT dT m0 σL hv l)
    (hA : AState rt S m (setKr C m) (tblCtx C .set σT dT) σ hc cp (chunksOf (tblCtx C .set σT dT).E)
      (chunksOf (tblCtx C .set σT dT).E) dJ)
    (hD : DstOk (tblCtx C .set σT dT) σ hc cp dp dJ) {md : MachineData} (J : JobSt S C m .set hv dp cp σ md) :
    ∀ c c', ClaimOf C.T (tLayout .set C hv dp cp).n c → ClaimOf C.T (tLayout .set C hv dp cp).n c' → RangesApart c c' →
      ∀ q, appendW .srow cp (tLayout .set C hv dp cp).pos (tLayout .set C hv dp cp).len (tLayout .set C hv dp cp).n c q →
        ¬ appendW .srow cp (tLayout .set C hv dp cp).pos (tLayout .set C hv dp cp).len (tLayout .set C hv dp cp).n c' q ∧
          ¬ (tLayout .set C hv dp cp).Reads .srow q := by
  have X := tabCtxK (k := .srow) rfl (by decide) (by decide) h.toAppendCallPre J
  intro c c' _ _ hra q hw
  have ht := (rows_taskRegions (set_rowsApart h hT hE hA J) (C.bytes .set)).ranges X.hc.disjoint (tLayout .set C hv dp cp).n
  obtain ⟨t, h1, h2, htn, hr⟩ := hw
  refine ⟨fun ⟨t', h1', h2', htn', hr'⟩ ↦ ht.disjoint t t' htn htn' (fun e ↦ ?_) q hr hr', fun hR ↦ ?_⟩
  · subst e
    unfold RangesApart at hra
    omega
  · obtain ⟨e, he1, -, hen, hrr⟩ := hr
    exact (set_readsOff h hT hE hD J hR).1 e ((X.hc.pos_zero_le t).trans he1) hen hrr

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.ssrc_cell
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_rowsApart
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_readsOff
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_confinedR
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_hap
