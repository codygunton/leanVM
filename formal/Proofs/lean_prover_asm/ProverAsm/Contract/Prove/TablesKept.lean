module

public import ProverAsm.Contract.Prove.ReadyVocab
public import ProverAsm.Contract.Prove.ColdStatics
public import ProverAsm.Contract.Prove.ExecuteOnceShared
public import ProverAsm.Contract.Prove.ReadyStart
public import ProverAsm.Contract.Prove.PoolStays
import ProverAsm.Contract.Prove.ReadyNames
import ProverAsm.Heavy

/-!
# A built `TABLES` keeps its bytes until `prove_execution`

`g_pow`'s `TABLES` is built by `start` (`Program::new`), before `cpu::prove`'s call. `execute_with` never writes it.

**That it stays built.** `ReadyState` says only that it is built or not. `builtVocab V` is the same shared memory where
it is built, and where none of its bytes is in a live block. `execute_once` writes none of these bytes
(`tables_not_written`), so its contract for the pinned prover's names gives the one for these
(`ExecuteOnceShared.built`). With it the walk of `cpu::prove` has `TablesBuilt` at `prove_execution`'s call.

**That it keeps its bytes and buffers.** With the wide names (`ExecVocab.whole`), the contract of `execute_with` does
not say so. `ExecVocab.tabled` adds the fact to the shared memory's state: a `TABLES` that was built in the memory `w`
has the same bytes and buffers, live. It also adds the count of the threads and the pool, once set in `w` (`PoolStays`).

- `tabled_start`: the state at the entry `w` has it, with no new premise;
- `writes_off_tables`: the names of a dispatch (`readyVocab`) have no byte of `TABLES`;
- `writes_off_static`: nor of a `TOPOLOGY` or a `POOL` that is set up;
- **`SharedStep.tabled`**: a step for these names keeps it, if the workers' address in the pool stays (`WorkersStay`): the names have all of the pool's memory, so the producer of the step must say it.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Contract.Prove
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open ProverAsm.Contract.Layout (TablesBuilt)
open ProverX64V3Clmul.Hints (tableLabel tableBytes TableMem)
open LeanVM LeanVM.Prover ProverAsm.Model.Orch

public section

theorem tablesBuilt_same [Host] {d d' : DataMem} (h : TablesBuilt d)
    (hs : ∀ q, InRange (addrOf gPowTablesLabel) 56 q → d'.get? q = d.get? q) : TablesBuilt d' := by
  refine Eq.trans (ProverAsm.Runtime.wordOf_congr fun i hi ↦ ?_) h
  have e : addrOf gPowTablesLabel + 48#64 + BitVec.ofNat 64 i = addrOf gPowTablesLabel + BitVec.ofNat 64 (48 + i) := by
    rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ProverAsm.Runtime.add_ofNat_add]
  rw [e]
  exact hs _ (inRange_add (by omega))

end

@[expose] public section

/-- **The same shared memory with `TABLES` built**, its 56 bytes shared and in no live block. -/
def builtVocab [Host] (V : ExecVocab) : ExecVocab where
  Sh :=
    { At := fun σ d H ↦ V.Sh.At σ d H ∧ TablesBuilt d ∧
        ∀ q, InRange (addrOf gPowTablesLabel) 56 q → H q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q
      off := fun h ↦ V.Sh.off h.1
      step := fun h h1 h2 h3 h4 h5 h6 ↦ ⟨V.Sh.step h.1 h1 h2 h3 h4 h5 h6,
        tablesBuilt_same h.2.1 fun q hq ↦ h3 q (h.2.2 q hq).1,
        fun q hq ↦ ⟨(h.2.2 q hq).1, fun b hb hin ↦ (h6 b hb).elim (fun hb ↦ (h.2.2 q hq).2 b hb hin) fun hn ↦
          hn ⟨q, (h.2.2 q hq).1, hin⟩⟩⟩ }
  writes := V.writes
  frees := V.frees
  topology h := V.topology h.1
  writes_held h := V.writes_held h.1
  frees_held h := V.frees_held h.1
  congr h := V.congr h.1

end

public section

section
variable [Host] {σ σ0 σs : RtState} {tb cell : BitVec 64} {off n unit : Nat} {R H : BitVec 64 → Prop}
  {buf : BitVec 64} {cap : Nat} {m m0 ms : MachineData} {d : DataMem} {q : BitVec 64}

/-- `TABLES` is of the shared statics. -/
theorem tables_shared (h : (readyVocab tb cell off σs ms).Sh.At σ d H) (hq : InRange (addrOf gPowTablesLabel) 56 q) :
    H q := by
  obtain ⟨H₁, H₂, ⟨⟨M, -, hH₁⟩, -⟩, -, -, hH⟩ := h
  exact (hH q).mpr (.inl ((hH₁ q).mpr (.inr (stat_ready (l := (gPowTablesLabel, 56)) (by decide +kernel) hq))))

/-- The statics of `TABLES`' neighbours that a call may write. -/
def keptStatics : List (Label × Nat) := [(topologyLabel, 24), (envLockLabel, 12), (statxStateLabel, 1), (hrkOsFunctions, 8),
  (hrkDevice, 8), (hrkAvail, 1), (hrkInsecure, 1), (poolLabel, 16), (spawnMinLabel, 8), (minStackDlsymLabel, 8), (tableLabel, tableBytes)]

/-- The cells a call may write. -/
def keptCells : List (Label × Nat) := [(keysDtpoffLabel, 24), (spawnHooksDtpoffLabel, 16), (scratchDtpoffLabel, scratchCellBytes)]

omit [Host] in
theorem keptStatics_ok : ∀ l ∈ keptStatics, (Obj.static l).In proveImageAll ∧ Obj.static l ≠ .static (gPowTablesLabel, 56) := by
  decide +kernel

omit [Host] in
theorem keptCells_ok : ∀ l ∈ keptCells, (Obj.cell l).In proveImageAll := by
  decide +kernel

omit [Host] in
/-- Each static of `start` is in the image, and is not `TABLES`. -/
theorem startStatics_apart : ∀ l ∈ startStatics, (Obj.static l).In proveImageAll ∧ Obj.static l ≠ .static (gPowTablesLabel, 56) := by
  decide +kernel

/-- The statics and cells that a call may write, and `start`'s statics, are not `TABLES`' bytes. -/
theorem kept_off (himg : CallImage proveImageAll σ0 tb off n unit R buf cap m0) (hq : InRange (addrOf gPowTablesLabel) 56 q) :
    (∀ l ∈ keptStatics, ¬ InRange (addrOf l.1) l.2 q) ∧ (∀ l ∈ keptCells, ¬ InRange (tb + addrOf l.1) l.2 q) ∧ ¬ StartStatic q := by
  have ob : ∀ {a : Obj}, a.In proveImageAll → a ≠ .static (gPowTablesLabel, 56) → ¬ InRange (a.at tb).1 (a.at tb).2 q :=
    fun ha hn hx ↦ objs_off himg ha (b := .static (gPowTablesLabel, 56)) (by decide +kernel) hn hx hq
  have st : ∀ (l : Label × Nat), (Obj.static l).In proveImageAll → Obj.static l ≠ .static (gPowTablesLabel, 56) →
      ¬ InRange (addrOf l.1) l.2 q := fun l ha hn ↦ ob ha hn
  have cl : ∀ (l : Label × Nat), (Obj.cell l).In proveImageAll → ¬ InRange (tb + addrOf l.1) l.2 q := fun l ha ↦
    ob ha fun e ↦ Obj.noConfusion e
  have stk : ∀ l ∈ keptStatics, ¬ InRange (addrOf l.1) l.2 q := fun l h ↦ st l (keptStatics_ok l h).1 (keptStatics_ok l h).2
  have clk : ∀ l ∈ keptCells, ¬ InRange (tb + addrOf l.1) l.2 q := fun l h ↦ cl l (keptCells_ok l h)
  have hss : ¬ StartStatic q := fun ⟨l, hl, hx⟩ ↦ by
    exact st l (startStatics_apart l hl).1 (startStatics_apart l hl).2 hx
  exact ⟨stk, clk, hss⟩

/-- **`execute_with` writes no byte of `TABLES` but through its own table's bytes**, where none is in a live block. -/
theorem execWrites_tables (himg : CallImage proveImageAll σ0 tb off n unit R buf cap m0)
    (hq : InRange (addrOf gPowTablesLabel) 56 q) (hl : ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) :
    ¬ ExecWrites tb cell off σ d H q := by
  obtain ⟨stk, clk, hss⟩ := kept_off himg hq
  have hstill : ∀ {d}, Still tb d q := .inr (.inl ⟨(gPowTablesLabel, 56), by decide +kernel, hq⟩)
  rintro ((⟨-, hp | hp⟩ | ⟨-, hp | hp | hp | ⟨line, hl1, hp⟩⟩ | ⟨T, pool, wp, sc, h2, hn, hp⟩))
  · exact stk (topologyLabel, 24) (by decide +kernel) hp
  · obtain ⟨r, hr, hx⟩ := hp
    simp only [topoStatics, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact stk (envLockLabel, 12) (by decide +kernel) hx
    · exact stk (statxStateLabel, 1) (by decide +kernel) hx
    · exact clk (keysDtpoffLabel, 24) (by decide +kernel) hx
    · exact stk (hrkOsFunctions, 8) (by decide +kernel) hx
    · exact stk (hrkDevice, 8) (by decide +kernel) hx
    · exact stk (hrkAvail, 1) (by decide +kernel) hx
    · exact stk (hrkInsecure, 1) (by decide +kernel) hx
  · exact stk (poolLabel, 16) (by decide +kernel) hp
  · obtain ⟨r, hr, hx⟩ := hp
    rcases List.mem_append.mp hr with hr | hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact stk (spawnMinLabel, 8) (by decide +kernel) hx
      · exact stk (minStackDlsymLabel, 8) (by decide +kernel) hx
      · exact stk (envLockLabel, 12) (by decide +kernel) hx
      · exact clk (spawnHooksDtpoffLabel, 16) (by decide +kernel) hx
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
      exact hss ⟨l, hl, hx⟩
  · exact hss hp
  · rcases hp with hp | hp
    · unfold scratchCell at hp
      rw [show BitVec.ofNat 64 off = addrOf scratchDtpoffLabel from himg.loader.scratch] at hp
      exact clk (scratchDtpoffLabel, scratchCellBytes) (by decide +kernel) hp
    · have h0 : 0 < line.2 := Nat.pos_of_ne_zero fun h0 ↦ by simp [InRange, lineBlock, h0] at hp
      exact hl _ ((hl1.1 0 Nat.one_pos).2.1 h0) hp
  · rcases hp with hp | hp | hp
    · exact (hn.2.2.2.2 q (.inl hp)).2 hstill
    · exact (lateMem_iff.mp hp).elim (fun hp ↦ (hn.2.2.2.2 q (.inr (.inr (.inr ⟨h2, hp⟩)))).2 hstill) hss
    · exact (hn.2.2.2.2 q (.inr (.inl hp))).2 hstill

/-- **`execute_with` writes no byte of `TABLES`**, where none is in a live block. -/
theorem tables_not_written (himg : CallImage proveImageAll σ0 tb off n unit R buf cap m0)
    (hq : InRange (addrOf gPowTablesLabel) 56 q) (hl : ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) :
    ¬ (readyVocab tb cell off σs ms).writes σ d H q := by
  obtain ⟨stk, -, -⟩ := kept_off himg hq
  rintro (hw | ⟨-, hp⟩)
  · exact execWrites_tables himg hq hl hw
  · exact stk (tableLabel, tableBytes) (by decide +kernel) hp

/-- **A call that writes and frees none of `TABLES`' bytes keeps it built.** -/
theorem SharedStep.built {V : ExecVocab} {rt : Runtime} {S : Nat} {σ' : RtState} {H' W : BitVec 64 → Prop}
    {Fd : HeapBlock → Prop} {m' : MachineData} (h : SharedStep V rt S σ σ' H H' W Fd m m')
    (hA : (builtVocab V).Sh.At σ m.dmem H) (hs : ∀ p, H p → ¬ scratchRet m S p)
    (hW : ∀ q, InRange (addrOf gPowTablesLabel) 56 q → ¬ W q ∧ ¬ V.writes σ m.dmem H q ∧ H' q)
    (hF : ∀ b, Fd b → 0 < b.2 → b ∈ σ.live) : SharedStep (builtVocab V) rt S σ σ' H H' W Fd m m' := by
  have off : ∀ q, InRange (addrOf gPowTablesLabel) 56 q → ¬ Source σ m Fd q := fun q hq hx ↦ by
    obtain ⟨h1, h2⟩ := hA.2.2 q hq
    obtain ⟨h3, h4, -⟩ := V.Sh.off hA.1 q h1
    rcases hx with hx | hx | ⟨b, hb, hx⟩
    · exact h4 hx
    · rw [Option.isNone_iff_eq_none.mp hx] at h3
      cases h3
    · exact h2 b (hF b hb (Nat.lt_of_le_of_lt (Nat.zero_le _) hx)) hx
  refine { h with
    state := ⟨h.state, tablesBuilt_same hA.2.1 fun q hq ↦ h.post.2.2.2.1 q ?_, fun q hq ↦
      ⟨(hW q hq).2.2, fun b hb hin ↦ ?_⟩⟩ }
  · rintro (hx | hx | (hx | hx | hx) | hx)
    · exact off q hq (.inl hx)
    · exact hs q (hA.2.2 q hq).1 (Nat.lt_of_lt_of_le hx (by omega))
    · exact (hW q hq).1 hx
    · exact (hW q hq).2.1 hx
    · exact off q hq (.inr (.inr hx))
    · exact off q hq (.inr (.inl hx))
  · rcases h.live b hb with hb | hs
    · exact (hA.2.2 q hq).2 b hb hin
    · obtain ⟨i, hi, rfl⟩ := range_offset hin
      exact off _ hq (hs i hi)

/-- **The shared memory with `TABLES` built, at `cpu::prove`'s call.** -/
theorem SharedAt.built {S : Nat} {L : List (BitVec 64 × Nat)}
    (h : SharedAt (readyVocab tb cell off σs ms) S σ0 H L m0)
    (himg : CallImage proveImageAll σ0 tb off n unit R buf cap m0) (hb : TablesBuilt m0.dmem) :
    SharedAt (builtVocab (readyVocab tb cell off σs ms)) S σ0 H L m0 :=
  ⟨⟨h.1, hb, fun q hq ↦ ⟨tables_shared h.1 hq, ((himg.held.held (addrOf gPowTablesLabel, 56)
    (List.mem_append_right _ (List.mem_map.mpr ⟨(gPowTablesLabel, 56), by decide +kernel, rfl⟩))).2 q hq).2.1⟩⟩, h.2⟩

end

/-- **`execute_once`'s contract with `TABLES` built**, from the one for the pinned prover's names, with any stops `Stp`.
`himg`: the image at `cpu::prove`'s call. -/
theorem ExecuteOnceSharedIn.built [Host] {Trace Block : Type} {Stp : MachineState → Prop} {PR : ProgramRepr}
    {Rel : OnceRel Trace Block} {XR : ExecRepr Trace Block} {rt : Runtime} {S : Nat} {x : ProverAsm.Statement.Input}
    {Z : BitVec 64 → Prop} {σ0 σs : RtState} {m0 ms : MachineData} {tb cell : BitVec 64} {off n unit : Nat}
    {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat}
    (h : ExecuteOnceSharedIn Stp (readyVocab tb cell off σs ms) PR Rel XR rt S x Z σ0 m0)
    (himg : CallImage proveImageAll σ0 tb off n unit R buf cap m0) :
    ExecuteOnceSharedIn Stp (builtVocab (readyVocab tb cell off σs ms)) PR Rel XR rt S x Z σ0 m0 := by
  intro σ H program bl seg m hp
  refine (h σ H program bl seg m { hp with shared := ⟨hp.shared.1.1, hp.shared.2⟩ }).mono fun st ht ↦
    ht.imp_left fun ⟨a, b, σ', H', hS, rest⟩ ↦ ⟨a, b, σ', H', ?_, rest⟩
  refine hS.built hp.shared.1 (fun p hp' ↦ (hp.shared.2 p (.inl hp')).1) (fun q hq ↦ ?_) fun b hb h0 ↦ ?_
  · obtain ⟨h1, h2⟩ := hp.shared.1.2.2 q hq
    have ho := (hp.shared.2 q (.inl h1)).2
    refine ⟨?_, tables_not_written himg hq h2, tables_shared hS.state hq⟩
    rintro (hx | hx | ⟨b, hb, hx⟩)
    · exact ho (reg m .rdi, 296) (by simp [onceWr]) hx
    · exact ho (reg m .r9, 24) (by simp [onceWr]) hx
    · exact h2 b (hp.buf b hb).1 hx
  · exact hb.elim (fun hb ↦ (hp.buf b hb).1) fun hb ↦ ((readyVocab tb cell off σs ms).frees_held hp.shared.1.1 hb h0).1

/-- **`ExecuteOnceSharedIn.built`** where the only stop is the failure of an allocation. -/
theorem ExecuteOnceShared.built [Host] {Trace Block : Type} {PR : ProgramRepr} {Rel : OnceRel Trace Block}
    {XR : ExecRepr Trace Block} {rt : Runtime} {S : Nat} {x : ProverAsm.Statement.Input} {Z : BitVec 64 → Prop}
    {σ0 σs : RtState} {m0 ms : MachineData} {tb cell : BitVec 64} {off n unit : Nat} {R : BitVec 64 → Prop}
    {buf : BitVec 64} {cap : Nat} (h : ExecuteOnceShared (readyVocab tb cell off σs ms) PR Rel XR rt S x Z σ0 m0)
    (himg : CallImage proveImageAll σ0 tb off n unit R buf cap m0) :
    ExecuteOnceShared (builtVocab (readyVocab tb cell off σs ms)) PR Rel XR rt S x Z σ0 m0 :=
  executeOnceSharedIn_alloc.mp (ExecuteOnceSharedIn.built (executeOnceSharedIn_alloc.mpr h) himg)

end

/-! ## The bytes and the buffers -/

@[expose] public section

/-- **The bytes of `TABLES`** in `w`: the static's, and the buffers' once built. -/
def TablesMem [Kraken.Labels] (w : DataMem) (p : BitVec 64) : Prop := InRange (addrOf gPowTablesLabel) 56 p ∨ InRegions (gPowBlocks w) p

/-- **A `TABLES` that was built in `w`** has the same bytes in `d`, in the shared memory `H`, and its buffers are live; **and the count of the threads and the pool, once set in `w`, are those of `d`** (`PoolStays`). -/
def TablesKept [Kraken.Labels] (w : DataMem) (σ : RtState) (d : DataMem) (H : BitVec 64 → Prop) : Prop :=
  (wordOf w (addrOf gPowTablesLabel + 48#64) 4 = 0 →
    (∀ p, TablesMem w p → H p ∧ d.get? p = w.get? p) ∧ ∀ b ∈ gPowBlocks w, b ∈ σ.live ∧ 0 < b.2) ∧ PoolStays w d H

/-- **The same shared memory, with a `TABLES` built in `w` as it was, and the count and the pool set in `w`.** -/
def ExecVocab.tabled [Host] (V : ExecVocab) (w : DataMem) : ExecVocab where
  Sh :=
    { At := fun σ d H ↦ V.Sh.At σ d H ∧ TablesKept w σ d H
      off := fun h ↦ V.Sh.off h.1
      step := fun h h1 h2 h3 h4 h5 h6 ↦ ⟨V.Sh.step h.1 h1 h2 h3 h4 h5 h6, fun hb ↦ ⟨fun p hp ↦ ⟨((h.2.1 hb).1 p hp).1, (h3 p ((h.2.1 hb).1 p hp).1).trans ((h.2.1 hb).1 p hp).2⟩,
        fun b hm ↦ ⟨h5 b ((h.2.1 hb).2 b hm).1 ⟨b.1, ((h.2.1 hb).1 b.1 (.inr ⟨b, hm, inRange_self ((h.2.1 hb).2 b hm).2⟩)).1, inRange_self ((h.2.1 hb).2 b hm).2⟩,
          ((h.2.1 hb).2 b hm).2⟩⟩, h.2.2.step h3⟩ }
  writes := V.writes
  frees := V.frees
  topology h := V.topology h.1
  writes_held h := V.writes_held h.1
  frees_held h := V.frees_held h.1
  congr h := V.congr h.1

end

public section

private theorem setups_ok : ∀ o ∈ topoObjs ++ spawnObjs, o ∈ setupObjs ∧ o ≠ .static (gPowTablesLabel, 56) := by decide +kernel

section
variable [Host] {tb cell : BitVec 64} {off : Nat} {σs σ σ' : RtState} {ms m m' : MachineData} {H H' W : BitVec 64 → Prop} {d w : DataMem} {p : BitVec 64}
  {b : HeapBlock} {rt : Runtime} {S : Nat} {F : List HeapBlock}

/-- The buffers of a built `TABLES` are live and not empty. -/
theorem gPowBlocks_live (h : GPowTablesAt σ d) (hb : b ∈ gPowBlocks d) : b ∈ σ.live ∧ 0 < b.2 := by
  by_cases h0 : wordOf d (addrOf gPowTablesLabel + 48#64) 4 = 0
  swap
  · rw [gPowBlocks_none h0] at hb
    exact absurd hb List.not_mem_nil
  rw [gPowBlocks_built h0] at hb
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hb
  obtain ⟨-, -, -, -, h3 | ⟨-, hv⟩⟩ := h
  · exact absurd (h3.2.symm.trans h0) (by decide)
  obtain ⟨buf, cap, hc, hp, -, hle, hl, -⟩ := hv k (List.mem_range.1 hk)
  have e1 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hp).2
  have e2 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hc).2
  have e : (BitVec.ofNat 64 (wordOf d (ProverAsm.Statement.Commit.off (addrOf gPowTablesLabel) (24 * k + 8)) 8),
      8 * wordOf d (ProverAsm.Statement.Commit.off (addrOf gPowTablesLabel) (24 * k)) 8) = (buf, 8 * cap) :=
    Prod.ext ((congrArg (BitVec.ofNat 64) e1).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])) (congrArg (8 * ·) e2)
  rw [e]
  refine ⟨hl, ?_⟩
  show 0 < 8 * cap
  have : 0 < 2 ^ 16 := by decide
  omega

/-- `TABLES` is in the shared memory. -/
theorem tables_held (h : (readyVocab tb cell off σs ms).Sh.At σ d H) (hp : TablesMem d p) : H p := by
  obtain ⟨M, t, hv, hH⟩ := vocab_iff.1 h
  exact (hH p).2 (.inl (hp.symm.imp (hv.ready.tablesMem p) (stat_ready (l := (gPowTablesLabel, 56)) (by decide +kernel))))

/-- **The state at the entry `d`.** -/
theorem tabled_start (h : (readyVocab tb cell off σs ms).Sh.At σ d H) : ((readyVocab tb cell off σs ms).tabled d).Sh.At σ d H := by
  refine ⟨h, fun _ ↦ ⟨fun p hp ↦ ⟨tables_held h hp, rfl⟩, fun b hb ↦ ?_⟩, .of_state h .refl⟩
  obtain ⟨M, t, hv, -⟩ := vocab_iff.1 h
  exact gPowBlocks_live hv.ready.tables hb

/-- **A dispatch's names have no byte of `TABLES`.** `hown`: the statics and the dispatcher's thread-locals are in no live block. -/
theorem writes_off_tables (hl : ImageLink proveImage tb) (hs : setupImage.Sub proveImage) (ho : BitVec.ofNat 64 off = addrOf scratchDtpoffLabel)
    (h : (readyVocab tb cell off σs ms).Sh.At σ d H) (hown : ∀ q, StatByte tb q ∨ OwnThread tb cell off q → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q)
    (hp : TablesMem d p) : ¬ (readyVocab tb cell off σs ms).writes σ d H p := by
  obtain ⟨M, t, hv, -⟩ := vocab_iff.1 h
  have tabObj : Obj.In proveImage (.static (gPowTablesLabel, 56)) := show (gPowTablesLabel, 56) ∈ proveImage.statics by decide +kernel
  have stat : ∀ {o : Obj}, o.In proveImage → o ≠ .static (gPowTablesLabel, 56) → InRange (o.at tb).1 (o.at tb).2 p → ¬ InRange (addrOf gPowTablesLabel) 56 p :=
    fun hi hn hq ↦ obj_disjoint hl (b := .static (gPowTablesLabel, 56)) hi tabObj hn hq
  -- an object of the image that is in no live block
  have obj : ∀ {o : Obj}, o.In proveImage → o ≠ .static (gPowTablesLabel, 56) → InRange (o.at tb).1 (o.at tb).2 p →
      StatByte tb p ∨ OwnThread tb cell off p → False := fun hi hn hq hx ↦
    hp.elim (stat hi hn hq) fun ⟨b, hb, hin⟩ ↦ hown p hx b (gPowBlocks_live hv.ready.tables hb).1 hin
  have sets : ∀ {l : List Obj}, (∀ o ∈ l, o ∈ topoObjs ++ spawnObjs) → InStatics (l.map (Obj.at tb)) p → StatByte tb p ∨ OwnThread tb cell off p → False :=
    fun hsub ⟨r, hr, hq⟩ hx ↦ by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hr
      exact obj (setupObj_in hs (setups_ok o (hsub o ho)).1) (setups_ok o (hsub o ho)).2 hq hx
  have start : StartStatic p → False := fun hq ↦ by
    obtain ⟨l, hl, hq'⟩ := id hq
    exact obj (o := .static l) (setupObj_in hs (setups_ok _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hl)))).1)
      (setups_ok _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hl)))).2 hq' (.inl (.inr (.inl hq)))
  have still : Still tb d p := hp.symm.imp id fun hx ↦ .inl ⟨(gPowTablesLabel, 56), by decide +kernel, hx⟩
  rintro ((⟨-, hq | hq⟩ | ⟨hu, hq | hq | hq | ⟨line, ⟨h1, -⟩, hq⟩⟩ | ⟨T, pool, wp, sc, h2, hn, hq⟩) | ⟨-, hq⟩)
  · exact obj (o := .static (topologyLabel, 24)) (show (topologyLabel, 24) ∈ proveImage.statics by decide +kernel) (by decide +kernel) hq
      (.inl (stat_ready (l := (topologyLabel, 24)) (by decide +kernel) hq))
  · exact sets (l := topoObjs) (fun _ ↦ List.mem_append_left _) hq (.inl (.inr (.inr (.inl hq))))
  · exact obj (o := .static (poolLabel, 16)) (show (poolLabel, 16) ∈ proveImage.statics by decide +kernel) (by decide +kernel) hq
      (.inl (stat_ready (l := (poolLabel, 16)) (by decide +kernel) hq))
  · exact sets (l := spawnObjs) (fun _ ↦ List.mem_append_right _) hq (.inl (.inr (.inr (.inr hq))))
  · exact start hq
  · rcases hq with hq | hq
    · refine obj (o := .cell (scratchDtpoffLabel, scratchCellBytes)) (show (scratchDtpoffLabel, scratchCellBytes) ∈ proveImage.locals by decide +kernel)
        (fun e ↦ Obj.noConfusion e) ?_ (.inr (.inl hq))
      show InRange (tb + addrOf scratchDtpoffLabel) scratchCellBytes p
      rw [← ho]
      exact hq
    · -- the line of the caller's scratch
      have hh := h1 0 Nat.one_pos
      rcases hp with hp | hp
      · exact hown p (.inl (stat_ready (l := (gPowTablesLabel, 56)) (by decide +kernel) hp)) _ (hh.2.1 (line_ne hq)) hq
      rcases hv.ready.pool with hc | ⟨T, pool, wp, sc, e1, e2, hr, -, hw⟩
      · obtain ⟨line', h3, h4⟩ := hc.scratch
        obtain rfl : line = line' := scratchAt_unique hh.1 (h3 0 Nat.one_pos).1
        exact (h4 p hq).2 hp
      · have hT : 0 < T := by
          obtain ⟨_, _, -, -, -, -, h0⟩ := hr.1.1
          exact h0
        have h3 := (hr.1.2.2.2.1 0 hT).1
        rw [e1, e2] at h3
        obtain rfl : line = sc.lines 0 := scratchAt_unique hh.1 h3
        exact (hw p (.inr (.inl ⟨_, List.mem_flatMap.mpr ⟨0, List.mem_range.mpr hT, List.mem_cons_of_mem _ List.mem_cons_self⟩, hq⟩))).2 (.inl hp)
  · rcases hq with hq | hq | hq
    · exact (hn.2.2.2.2 p (.inl hq)).2 still
    · rcases lateMem_iff.1 hq with hq | hq
      · exact (hn.2.2.2.2 p (.inr (.inr (.inr ⟨h2, hq⟩)))).2 still
      · exact start hq
    · exact (hn.2.2.2.2 p (.inr (.inl hq))).2 still
  · -- `TABLE` is apart from the ready state's memory
    exact hv.apart p (hp.symm.imp (hv.ready.tablesMem p) (stat_ready (l := (gPowTablesLabel, 56)) (by decide +kernel))) (.inl hq)

omit [Host] in
private theorem spawn_ne : ∀ o ∈ spawnObjs, o ∈ setupObjs ∧ o ≠ .static (topologyLabel, 24) := by decide +kernel
omit [Host] in
private theorem start_ne : ∀ l ∈ startStatics, Obj.static l ∈ setupObjs ∧ Obj.static l ≠ .static (topologyLabel, 24) ∧ Obj.static l ≠ .static (poolLabel, 16) := by decide +kernel

/-- **A dispatch's names have no byte of a `TOPOLOGY` or a `POOL` that is set up.** `hown`: as in `writes_off_tables`. -/
theorem writes_off_static (hl : ImageLink proveImage tb) (hs : setupImage.Sub proveImage) (ho : BitVec.ofNat 64 off = addrOf scratchDtpoffLabel)
    (h : (readyVocab tb cell off σs ms).Sh.At σ d H) (hown : ∀ q, StatByte tb q ∨ OwnThread tb cell off q → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q)
    (hT : ∃ T, TopologyAt T d) (hp : InRange (addrOf topologyLabel) 24 p ∨ ¬ PoolUninit d ∧ InRange (addrOf poolLabel) 16 p) : ¬ (readyVocab tb cell off σs ms).writes σ d H p := by
  obtain ⟨M, t, hv, -⟩ := vocab_iff.1 h
  have topoIn : Obj.In proveImage (.static (topologyLabel, 24)) := show (topologyLabel, 24) ∈ proveImage.statics by decide +kernel
  have poolIn : Obj.In proveImage (.static (poolLabel, 16)) := show (poolLabel, 16) ∈ proveImage.statics by decide +kernel
  have stat : StatByte tb p := hp.elim (stat_ready (l := (topologyLabel, 24)) (by decide +kernel)) fun h ↦ stat_ready (l := (poolLabel, 16)) (by decide +kernel) h.2
  have still : Still tb d p := .inr (.inl (hp.elim (fun h ↦ ⟨(topologyLabel, 24), by decide +kernel, h⟩) fun h ↦ ⟨(poolLabel, 16), by decide +kernel, h.2⟩))
  have start : StartStatic p → False := fun ⟨l, hm, hq⟩ ↦ by
    obtain ⟨a1, a2, a3⟩ := start_ne l hm
    exact hp.elim (fun h ↦ obj_disjoint hl (setupObj_in hs a1) topoIn a2 hq h) fun h ↦ obj_disjoint hl (setupObj_in hs a1) poolIn a3 hq h.2
  rintro ((⟨hn, -⟩ | ⟨hu, hq⟩ | ⟨T, pool, wp, sc, h2, hn, hq⟩) | ⟨-, hq⟩)
  · exact hn hT
  · have hp := hp.resolve_right fun h ↦ h.1 hu.1
    rcases hq with hq | ⟨r, hr, hq⟩ | hq | ⟨line, ⟨h1, -⟩, hq | hq⟩
    · exact obj_disjoint hl poolIn topoIn (by decide +kernel) hq hp
    · obtain ⟨o, hm, rfl⟩ := List.mem_map.1 (show r ∈ spawnObjs.map (Obj.at tb) from hr)
      obtain ⟨a1, a2⟩ := spawn_ne o hm
      exact obj_disjoint hl (setupObj_in hs a1) topoIn a2 hq hp
    · exact start hq
    · refine obj_disjoint hl (a := .cell (scratchDtpoffLabel, scratchCellBytes)) (show (scratchDtpoffLabel, scratchCellBytes) ∈ proveImage.locals by decide +kernel) topoIn (fun e ↦ Obj.noConfusion e) ?_ hp
      show InRange (tb + addrOf scratchDtpoffLabel) scratchCellBytes p
      rw [← ho]
      exact hq
    · exact hown p (.inl stat) _ ((h1 0 Nat.one_pos).2.1 (line_ne hq)) hq
  · rcases hq with hq | hq | hq
    · exact (hn.2.2.2.2 p (.inl hq)).2 still
    · rcases lateMem_iff.1 hq with hq | hq
      · exact (hn.2.2.2.2 p (.inr (.inr (.inr ⟨h2, hq⟩)))).2 still
      · exact start hq
    · exact (hn.2.2.2.2 p (.inr (.inl hq))).2 still
  · exact hv.apart p (.inr stat) (.inl hq)

/-- A block that a dispatch frees has no byte of `TABLES`. -/
theorem frees_off_tables (hf : (readyVocab tb cell off σs ms).frees σ d H b) (hin : InRange b.1 b.2 p) :
    (readyVocab tb cell off σs ms).writes σ d H p := by
  rcases hf with ⟨hu, line, ho, rfl⟩ | ⟨T, pool, wp, sc, h2, hn, hb⟩
  · exact .inl (.inr (.inl ⟨hu, .inr (.inr (.inr ⟨line, ho, .inr hin⟩))⟩))
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
    exact .inl (.inr (.inr ⟨T, pool, wp, sc, h2, hn, .inr (.inr ⟨_, List.mem_flatMap.mpr ⟨i, hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hin⟩)⟩))

/-- **A step for a dispatch's names keeps a built `TABLES`.** `hW`, `hF`: the call's own writes `W` and freed blocks `F` have no shared byte; `hS`: the stack has none. `hwp`: the workers' address in a pool that is set up stays. -/
theorem SharedStep.tabled (hl : ImageLink proveImage tb) (hs : setupImage.Sub proveImage) (ho : BitVec.ofNat 64 off = addrOf scratchDtpoffLabel)
    (hat : ((readyVocab tb cell off σs ms).tabled w).Sh.At σ m.dmem H)
    (hown : ∀ q, StatByte tb q ∨ OwnThread tb cell off q → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q)
    (hS : ∀ q, H q → ¬ scratch m S q) (hW : ∀ q, W q → ¬ H q) (hF : ∀ b ∈ F, ∀ q, InRange b.1 b.2 q → ¬ H q) (hwp : WorkersStay m.dmem m'.dmem)
    (h : SharedStep (readyVocab tb cell off σs ms) rt S σ σ' H H' W (fun b ↦ b ∈ F ∨ (readyVocab tb cell off σs ms).frees σ m.dmem H b) m m') :
    SharedStep ((readyVocab tb cell off σs ms).tabled w) rt S σ σ' H H' W (fun b ↦ b ∈ F ∨ ((readyVocab tb cell off σs ms).tabled w).frees σ m.dmem H b) m m' := by
  refine ⟨h.post, h.own, h.live, h.keeps, h.df, h.hole, ⟨h.state, fun hb ↦ ?_, .of_state h.state (hat.2.2.words.trans ?_)⟩, h.grow, h.next, h.nextFrees⟩
  swap
  · -- the two statics are none of what the step writes
    have same : ∀ q, StatByte tb q → ¬ (readyVocab tb cell off σs ms).writes σ m.dmem H q → m'.dmem.get? q = m.dmem.get? q := fun q hs hn ↦ h.post.2.2.2.1 q fun hx ↦ by
      obtain ⟨M, t, -, hH⟩ := vocab_iff.1 hat.1
      have hq : H q := (hH q).2 (.inl (.inr hs))
      obtain ⟨a1, a2, -⟩ := (readyVocab tb cell off σs ms).Sh.off hat.1 q hq
      rcases hx with hx | hx | (hx | hx | ⟨b, hb, hin⟩) | hx
      · exact a2 hx
      · exact hS q hq hx
      · exact hW q hx hq
      · exact hn hx
      · exact hb.elim (fun hb ↦ hF b hb _ hin hq) fun hb ↦ hn (frees_off_tables hb hin)
      · exact isNone_absurd a1 hx
    exact hwp.words (fun hT q hq ↦ same q (stat_ready (l := (topologyLabel, 24)) (by decide +kernel) hq) (writes_off_static hl hs ho hat.1 hown hT (.inl hq)))
      fun hu hT q hq ↦ same q (stat_ready (l := (poolLabel, 16)) (by decide +kernel) hq) (writes_off_static hl hs ho hat.1 hown hT (.inr ⟨hu, hq⟩))
  obtain ⟨k1, k2⟩ := hat.2.1 hb
  have e : gPowBlocks m.dmem = gPowBlocks w := gPowBlocks_same fun i hi ↦ (k1 _ (.inl (inRange_add hi))).2
  have mem : ∀ {q}, TablesMem w q → TablesMem m.dmem q := fun hq ↦ hq.imp_right (e ▸ ·)
  have noW : ∀ {q}, TablesMem w q → ¬ (readyVocab tb cell off σs ms).writes σ m.dmem H q := fun hq ↦ writes_off_tables hl hs ho hat.1 hown (mem hq)
  have noF : ∀ {q}, TablesMem w q → ∀ b, b ∈ F ∨ (readyVocab tb cell off σs ms).frees σ m.dmem H b → ¬ InRange b.1 b.2 q := fun hq b hb hin ↦
    hb.elim (fun hb ↦ hF b hb _ hin (k1 _ hq).1) fun hb ↦ noW hq (frees_off_tables hb hin)
  have same : ∀ q, TablesMem w q → m'.dmem.get? q = m.dmem.get? q := fun q hq ↦ h.post.2.2.2.1 q fun hx ↦ by
    obtain ⟨a1, a2, -⟩ := (readyVocab tb cell off σs ms).Sh.off hat.1 q (k1 q hq).1
    rcases hx with hx | hx | (hx | hx | ⟨b, hb, hin⟩) | hx
    · exact a2 hx
    · exact hS q (k1 q hq).1 hx
    · exact hW q hx (k1 q hq).1
    · exact noW hq hx
    · exact noF hq b hb hin
    · exact isNone_absurd a1 hx
  have e' : gPowBlocks m'.dmem = gPowBlocks w := (gPowBlocks_same fun i hi ↦ same _ (.inl (inRange_add hi))).trans e
  refine ⟨fun q hq ↦ ⟨tables_held h.state (hq.imp_right (e' ▸ ·)), (same q hq).trans (k1 q hq).2⟩, fun b hm ↦ ⟨h.keeps b (k2 b hm).1 fun hx ↦ ?_, (k2 b hm).2⟩⟩
  exact noF (.inr ⟨b, hm, inRange_self (k2 b hm).2⟩) b hx (inRange_self (k2 b hm).2)

end

end

#guard_axioms tables_not_written
#guard_axioms ExecuteOnceShared.built
#guard_axioms tabled_start
#guard_axioms writes_off_static
#guard_axioms SharedStep.tabled

end ProverAsm.Contract.Prove.EntryImage
