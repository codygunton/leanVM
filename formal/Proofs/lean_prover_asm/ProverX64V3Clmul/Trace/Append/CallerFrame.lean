module

public import ProverX64V3Clmul.Trace.Append.Contract
public import ProverX64V3Clmul.Trace.Append.Links
public import ProverAsm.Heavy

/-!
# `RowSet::append`'s precondition across a caller's frame (x86-64)

`append_pre_frame` proves `AppendPreFrame`: `AppendPre` at an entry `m` still holds at a later entry
`m'` with the same RSP, arguments and direction flag, the runtime at a new state `σ'` with its call
precondition, the bytes `AppendPre` reads (`AppReads`) unchanged and not the runtime's, and the
tables' bytes in no live block and their blocks, the workers' lines and the blocks the run keeps live
(the pool's among them) live as before. A caller
(`segments::finish`) states the precondition before its own frame changes, then carries it to the
call with this.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

private theorem inRange_self_add {a : BitVec 64} {n i : Nat} (hi : i < n) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

/-- **A thread's scratch survives a change of memory that keeps its bytes** (its cell's and its
lines'). -/
theorem ScratchAt.of_agree_bytes {d d' : DataMem} {cell : BitVec 64} {line : BitVec 64 × Nat}
    (h : ScratchAt d cell line) (hag : ∀ q, InScratch cell line q → d'.get? q = d.get? q) :
    ScratchAt d' cell line := by
  obtain ⟨h0, h8, h16, ⟨len, h24, hlen⟩, ⟨s, h32, hs⟩, hal, hnw, hml, hmc, hcnw⟩ := h
  have hc : ∀ {o n v : Nat}, o + n ≤ scratchCellBytes → WordAt d (cell + BitVec.ofNat 64 o) n v →
      WordAt d' (cell + BitVec.ofNat 64 o) n v := fun hon hw ↦ hw.of_agree fun i hi ↦ by
    rw [add_ofNat_add_ofNat]
    exact hag _ (.inl (inRange_self_add (by omega)))
  refine ⟨?_, hc (o := 8) (by decide) h8, hc (o := 16) (by decide) h16,
    ⟨len, hc (o := 24) (by decide) h24, hlen⟩, ⟨s, hc (o := 32) (by decide) h32, hs⟩, hal, hnw,
    fun i hi ↦ ?_, fun i hi ↦ ?_, hcnw⟩
  · have := hc (o := 0) (n := 8) (by decide) (by rwa [add_ofNat_zero])
    rwa [add_ofNat_zero] at this
  · rw [hag _ (.inr (inRange_self_add (a := line.1) hi))]; exact hml i hi
  · rw [hag _ (.inl (inRange_self_add hi))]; exact hmc i hi

variable [Kraken.Labels]

/-- **`AppendPre` survives a frame** (`AppendPreFrame`): each of its clauses reads only registers the
frame keeps, bytes `AppReads` holds unchanged, the runtime's state (the call precondition, the
bytes it owns, the live blocks), or nothing of the state. -/
theorem append_pre_frame (rt : Runtime) (S Sw Sd : Nat) : AppendPreFrame rt S Sw Sd := by
  intro A m m' σ' hpre hrsp hrdi hrsi hrdx hdf hrt hstk hag hz hb hl hkb
  -- The bytes `AppReads` holds: unchanged and not the runtime's.
  have hK : ∀ {tb q}, A.Kd tb q → m'.dmem.get? q = m.dmem.get? q ∧ ¬ σ'.own q :=
    fun ⟨t, _, hq⟩ ↦ hag _ (.inl ⟨t, .inr hq⟩)
  have hKr : ∀ {tb q}, A.Krd tb q → m'.dmem.get? q = m.dmem.get? q ∧ ¬ σ'.own q :=
    fun hq ↦ hK (hpre.kd_of_krd hq)
  have hFP : ∀ tb q, (A.g tb).FP q → m'.dmem.get? q = m.dmem.get? q :=
    fun tb q hq ↦ (hag q (.inl ⟨tb, .inl hq⟩)).1
  have hPM : 2 ≤ A.T → ∀ q, PoolMem A.p A.wp A.T m.dmem q →
      m'.dmem.get? q = m.dmem.get? q ∧ ¬ σ'.own q :=
    fun h2 q hq ↦ hag q (.inr (.inl ⟨h2, hq⟩))
  have hpm : 2 ≤ A.T → ∀ q, PoolMem A.p A.wp A.T m'.dmem q ↔ PoolMem A.p A.wp A.T m.dmem q :=
    fun h2 ↦ poolMem_congr fun q hq ↦ (hPM h2 q ⟨h2, .inr (.inl hq)⟩).1
  -- The tables' lengths.
  have hlenFP : ∀ tb, ∀ i < 8, (A.g tb).FP (A.sf + BitVec.ofNat 64 (tb.H + 24) + BitVec.ofNat 64 i) :=
    fun tb i hi ↦ by
      rw [add_ofNat_add_ofNat, Nat.add_assoc, ← add_ofNat_add_ofNat]
      exact hpre.fpHdr _ _ (inRange_self_add (by omega))
  have hlen : ∀ tb, WordAt m'.dmem (A.sf + BitVec.ofNat 64 (tb.H + 24)) 8 (A.g tb).start :=
    fun tb ↦ (hpre.len tb).of_agree fun i hi ↦ hFP tb _ (hlenFP tb i hi)
  -- The pool.
  have hpool : 2 ≤ A.T → PoolPre A.p A.wp A.T A.it A.cell σ' m'.dmem := fun h2 ↦
    (hpre.pool h2).of_agree h2
      (fun q hq ↦ hq.elim (fun h ↦ (hPM h2 q h).1) fun h ↦ hFP .xor q (hpre.fpPub .xor q (.inl h)))
      fun q hq ↦ (hPM h2 q hq).2
  have hpoolK : 2 ≤ A.T → ∀ tb q, PoolMem A.p A.wp A.T m'.dmem q → A.Kd tb q :=
    fun h2 tb q hq ↦ hpre.poolK h2 tb q ((hpm h2 q).mp hq)
  have hpoolVt : 2 ≤ A.T → ∀ tb : Tbl, ∀ i < 8, ¬ PoolMem A.p A.wp A.T m'.dmem
      (tb.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) :=
    fun h2 tb i hi hq ↦ hpre.poolVt h2 tb i hi ((hpm h2 _).mp hq)
  -- A block of the sources fits below `2^64`.
  have hla0 : LiveApart A.σ0 m.dmem := hpre.pro.pre.2.2.1
  have hBfit : ∀ {tb : Tbl} {a : BitVec 64} {n : Nat}, (∃ b ∈ A.Bd tb, InBlock b a n ∧
      OtherBlk tb (A.g tb).hc0 (A.g tb).c0 (A.g tb).cp0 b) → n < 2 ^ 64 :=
    fun ⟨b, hb', hi, _⟩ ↦ by
      obtain ⟨t, -, hbt⟩ := A.of_mem_Bd hb'
      obtain ⟨-, hnw, hne, -⟩ := hla0.2.2 b (hpre.pro.bLive b (A.mem_Bd (Nat.zero_le _) hbt))
      exact hi.lt hnw hne
  have hit : InRange A.it 1 A.it := by simp [InRange]
  exact
    { hpre with
      pro :=
        { hpre.pro with
          rsp := hrsp.trans hpre.pro.rsp
          rdi := hrdi.trans hpre.pro.rdi
          rsi := hrsi.trans hpre.pro.rsi
          rdx := hrdx.trans hpre.pro.rdx
          df := hdf
          len := hlen .xor
          pre := hrt
          stackLive := hstk
          keep := fun q hq ↦ ⟨(hpre.pro.keep q hq).1, (hK hq).2⟩
          zLive := fun q ⟨t, _, hzq⟩ ↦ hz t q hzq
          bLive := fun b hb' ↦ by
            obtain ⟨t, -, hbt⟩ := A.of_mem_Bd hb'
            exact hb t b hbt }
      thyp := fun tb ↦
        { hpre.thyp tb with
          parts := (hpre.thyp tb).parts.of_agree fun q hq ↦ hFP tb q (hpre.fpParts tb q hq)
          keepMapped := fun q hq ↦ by rw [(hK hq).1]; exact (hpre.thyp tb).keepMapped q hq }
      rtab := fun tb ↦ by
        have ht := hpre.rtab tb
        have hhdr : ∀ i < 32, m'.dmem.get? (A.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 i) =
            m.dmem.get? (A.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 i) := fun i hi ↦
          hFP tb _ (hpre.fpHdr _ _ (inRange_self_add hi))
        exact { ht with
          vec := ⟨ht.vec.1.of_agree fun i hi ↦ hhdr i (by omega), ht.vec.2.of_agree fun i hi ↦ by
            rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat]
            exact hhdr _ (by omega)⟩
          len := ht.len.of_agree fun i hi ↦ by
            rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat]
            exact hhdr _ (by omega)
          ptrs := fun c hc ↦ (ht.ptrs c hc).of_agree fun i hi ↦ hFP tb _ (hpre.fpPtrs _ c hc i hi) }
      job := fun tb ↦ by
        have hj := hpre.job tb
        exact { hj with
          srcW := fun p hp c hc ↦ (hj.srcW p hp c hc).of_agree fun i hi ↦
            hFP tb _ (hpre.fpSrc _ _ ⟨p, hp, c, hc, .inl (inRange_self_add (by omega))⟩)
          rows := fun p hp c hc j hjj ↦ SrcRow.of_agree hp hc hjj (hBfit (hj.srcB p hp c hc))
            (hBfit (hj.offsB p hp c hc)) (hj.rows p hp c hc j hjj) fun q hq ↦ hFP tb q (hpre.fpSrc _ q hq) }
      pub := fun tb ↦ by
        have he := hpre.pub tb
        exact { he with
          pub := he.pub.of_agree (fun q hq ↦ (hKr (he.pubK q hq)).1) (hKr (he.pubK A.it (.inr (.inl hit)))).2
          vt := he.vt.of_agree fun i hi ↦ hFP tb _ (hpre.fpVt tb i hi)
          pool := fun h2 ↦ ⟨A.p, A.wp, hpool h2, fun _ hq ↦ ⟨h2, hq⟩, fun i hi ↦ hpoolVt h2 tb i hi⟩ }
      xtls :=
        { hpre.xtls with
          mapped := fun i hi ↦ by rw [(hKr (hpre.xtls.keep i hi)).1]; exact hpre.xtls.mapped i hi
          off := hpre.xtls.off.of_agree fun i hi ↦ by
            rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat]
            exact (hKr (hpre.xtls.keep (8 + i) (by omega))).1 }
      pool := hpool
      poolK := hpoolK
      poolVt := hpoolVt
      poolLive := fun h2 q hq ↦ by
        obtain ⟨b, hb', hin, hk, hn⟩ := hpre.poolLive h2 q ((hpm h2 q).mp hq)
        exact ⟨b, hkb b hb' hk, hin, hk, hn⟩
      len := hlen
      fpPool := fun h2 tb q hq hp ↦ hpre.fpPool h2 tb q hq ((hpm h2 q).mp hp)
      scratch := fun h2 ↦ by
        obtain ⟨hts, hoff⟩ := hpre.scratch h2
        refine ⟨fun i hi ↦ ⟨ScratchAt.of_agree_bytes (hts i hi).1 fun q hq ↦ (hag q (.inr (.inr ⟨h2, i, hi, hq⟩))).1,
          hl h2 i hi, (hts i hi).2.2.1, fun q hq ↦
            ⟨(hag q (.inr (.inr ⟨h2, i, hi, .inl hq⟩))).2, ((hts i hi).2.2.2 q hq).2⟩⟩,
          fun i hi q hq ↦ ?_⟩
        obtain ⟨h1, h2', h3, h4, h5⟩ := hoff i hi q hq
        exact ⟨h1, h2', h3, fun hp ↦ h4 ((hpm h2 q).mp hp), h5⟩ }

end

#guard_axioms append_pre_frame

end ProverX64V3Clmul.Trace.Append
