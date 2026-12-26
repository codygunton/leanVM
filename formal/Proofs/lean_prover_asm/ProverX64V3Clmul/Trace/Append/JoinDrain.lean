module

public import ProverX64V3Clmul.Trace.Append.DLinkEnd
public import ProverX64V3Clmul.Trace.Append.PublishDrain
public import ProverX64V3Clmul.Trace.Append.AfterDrain
public import ProverAsm.Heavy

/-!
# `drain`'s path to a table's join's end, and both paths (x86-64)

`hjoin_drain`: from `drain`'s call at a table's dispatch's end (`DLink`'s first case), `drain`'s run and the
join reach the join's end (`BJoin`, by `bjoin_post`). `hjoin_of` puts it beside the inline path
(`hjoin_inline`). `hjoin_spec`, `hjoinX_spec`: `HJoin` and `HJoinX` from `drain`'s contract and the table's
trampoline's (`hjoin_of` after `dend_link`, `xend_link`).
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-! ## `drain`'s path -/

section
variable [Host]

/-- **The table's trampoline's contract** for every layout of its job (`trampoline_spec` of
`Trace/Drow.lean`, `Trace/Srow.lean`, `Trace/Krow.lean`). -/
def TblJob (rt : Runtime) (Sd : Nat) (A : AGhost) (tb : Tbl) : Prop :=
  ∀ L : AppendLayout, Consecutive L.pos L.len →
    JobSpec rt Sd A.T A.tbs A.off (appendJob tb.kind L.data tb.vt L.n) A.cell (AppendInv tb.kind L)
      (L.J tb.kind) (fun _ _ ↦ True) (appendEff tb.kind L.chunkPtr L.bytes L.pos L.len L.n) Eq (fun _ ↦ [])

omit [Host] in
/-- The lock's frame word is the frame's. -/
theorem lockW_low {tb : Tbl} {S : Nat} {F q : BitVec 64} (hF : FrameFit S F) (h : lockW tb F q) : low F S q := by
  obtain ⟨-, h⟩ := h
  obtain ⟨j, hj, rfl⟩ := eq_off_of_inRange h
  have := tb.lockSlot_le
  exact hF.slot_low (by omega)

/-- **`drain`'s path to the join's end**: from `drain`'s call (`DLink`'s first case), under `drain`'s
contract and the table's trampoline's, `drain`'s run (`table_drain_rt`) and the join
(`tbl_after_drain`) reach the join's end, `BJoin` (`bjoin_post`); or a stop. -/
theorem hjoin_drain (tb : Tbl) {K0 : Nat} (hcode : Placed code K0) {rt : Runtime} {S Sw Sd : Nat}
    {A : AGhost} {m0 : MachineData} (hdr : DrainSpecRaceFree rt Sd A.cell A.off) (hjob : TblJob rt Sd A tb)
    (hzK : ∀ t q, (A.g t).Z q → ∃ t', t.idx ≤ t'.idx ∧ (A.g t').K q)
    {σd : RtState} {X : BCtx} {L : AppendLayout} {N C : Nat} {dp : BitVec 64} {dC : DataMem}
    {st : MachineState} (hL : L.data = slot A.F 96) (hLn : L.n = N) (h2 : 2 ≤ A.T)
    (hc : PCall tb (K0 + tb.pOff) Sd rt σd A.F A.it A.cell N C dp A.p A.wp A.T A.w0 Sw dC st)
    (h13 : tb.isKec = true → reg st.data .r13 = BitVec.ofNat 64 closedBit)
    (hpool : PoolAt A.p A.wp A.T dC) (hinv : AppendInv tb.kind L st.data.dmem)
    (hj : JPre rt S Sd tb A m0 σd X L st.data.dmem)
    {σL : RtState} {dS : DataMem} (hn : JNew S tb A m0 σL dS σd X L st.data.dmem)
    (h0 : (A.g tb).c0 ≤ chunksOf (A.g tb).E)
    (hcg : CellsGot A.T A.tbs A.off) :
    Eventually (step1 Host.exe) (fun st' ↦ BJoin tb K0 rt S A m0 σL dS st' ∨ AtStop st') st := by
  obtain ⟨m, hmd, hb⟩ := hj.bhyp
  obtain ⟨-, hXF, -, -⟩ := hj.hX
  have hF : FrameFit S A.F := hXF ▸ hb.frame
  obtain ⟨lines, htls, -⟩ := hj.link.scratch h2
  have hli := hj.lines h2 lines htls
  have hrsp0 : rspOf st.data = A.F - 8#64 := hc.2.2.1
  have hst : ∀ q, scratchRet st.data (Sd + drainFrame) q ↔ wakeSt A.F (Sd + drainFrame) q := fun q ↦ by
    unfold scratchRet wakeSt; rw [hrsp0]
  have hlowW : ∀ q, wakeSt A.F (Sd + drainFrame) q → low A.F S q := fun q h ↦ wakeSt_low hF hj.sd h
  have hnLq : ∀ q, A.PoolX m0.dmem q →
      ¬ ∃ i < A.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q := fun q hq ⟨i, hi, hl⟩ ↦
    ((hli i hi).1 q (.inr hl)).2.2.2.2.1 hq
  refine Eventually.bind (table_drain_rt tb hdr (lines := lines) hj.hc hj.apart (hjob L hj.hc) hL hLn hc hinv
    htls (fun q hq ↦ ?_) (fun q hq ↦ hj.jStack q ((hst q).mp hq)) hcg) fun st1 h1 ↦ ?_
  · rcases hq with hq | hq
    · exact ⟨hj.jOwn q hq, hj.got q (.inr (.inl hq)), fun i hi hs ↦ ((hli i hi).1 q hs).1 hq⟩
    · have hl := hlowW q ((hst q).mp hq)
      exact ⟨(hj.link.frame q (.inl hl)).1, hj.got q (.inr (.inr (.inl hl))),
        fun i hi hs ↦ ((hli i hi).1 q hs).2.2.2.1 hl⟩
  rcases h1 with ⟨hpc1, hrsp1, hpost, σ', lines', hstep⟩ | hstop
  swap
  · exact .done _ (.inr hstop)
  rcases st1 with ⟨m', pc1⟩
  simp only at hpc1 hrsp1 hpost hstep
  subst hpc1
  -- What the join reads, off `drain`'s footprint.
  have hoffP : ∀ q, (InRange A.p poolBytes q ∨ InRange A.wp (workerBytes * A.T) q ∨ Statics q ∨
      lockW tb A.F q) → OffRt σd A.T A.tbs A.off lines q ∧ (st.data.dmem.get? q).isSome ∧
      ∀ i, L.pos 0 ≤ i → i < L.pos L.n → ¬ rowReg tb.kind L.chunkPtr i q := by
    intro q hq
    have hrw : ∀ i, L.pos 0 ≤ i → i < L.pos L.n → rowReg tb.kind L.chunkPtr i q →
        ¬ JKeep (tb.idx + 1) A X q ∧ ¬ A.PoolX m0.dmem q ∧ ¬ low A.F S q :=
      fun i h0 hi hr ↦ by
        obtain ⟨a1, a2, a3, -⟩ := hj.rows q ⟨i, h0, hi, hr⟩
        exact ⟨a1, a2 h2, a3⟩
    rcases hq with hq | hq | hq | hq
    · exact ⟨⟨(hj.poolOff h2 q (.inl hq)).1, hj.got q (.inr (.inr (.inr (.inl ⟨h2, h2, .inl hq⟩)))),
        fun i hi hs ↦ ((hli i hi).1 q hs).2.2.2.2.1 ⟨h2, .inl hq⟩⟩, (hj.poolOff h2 q (.inl hq)).2.1,
        fun i h0 hi hr ↦ (hrw i h0 hi hr).2.1 ⟨h2, .inl hq⟩⟩
    · exact ⟨⟨(hj.poolOff h2 q (.inr (.inl hq))).1, hj.got q (.inr (.inr (.inr (.inl ⟨h2, h2, .inr (.inl hq)⟩)))),
        fun i hi hs ↦ ((hli i hi).1 q hs).2.2.2.2.1 ⟨h2, .inr (.inl hq)⟩⟩, (hj.poolOff h2 q (.inr (.inl hq))).2.1,
        fun i h0 hi hr ↦ (hrw i h0 hi hr).2.1 ⟨h2, .inr (.inl hq)⟩⟩
    · have hk : JKeep (tb.idx + 1) A X q := .inr (.inr (.inr (.inr (.inr (.inr hq)))))
      exact ⟨⟨(hj.poolOff h2 q (.inr (.inr hq))).1, hj.got q (.inr (.inr (.inr (.inr hq)))),
        fun i hi hs ↦ ((hli i hi).1 q hs).2.1 hk⟩, (hj.poolOff h2 q (.inr (.inr hq))).2.1,
        fun i h0 hi hr ↦ (hrw i h0 hi hr).1 hk⟩
    · have hl := lockW_low hF hq
      exact ⟨⟨(hj.link.frame q (.inl hl)).1, hj.got q (.inr (.inr (.inl hl))),
        fun i hi hs ↦ ((hli i hi).1 q hs).2.2.2.1 hl⟩, hj.frameMapped q (.inl hl),
        fun i h0 hi hr ↦ (hrw i h0 hi hr).2.2 hl⟩
  have hfm : Mapped st.data.dmem (A.F - 8#64) 176 := by rw [← hmd, ← hXF]; exact hb.frameMapped
  refine Eventually.mono (tbl_after_drain tb hcode (K0 := K0) hF hj.sd hpool hc h13
    ⟨hoffP, fun q hq ↦ (hj.poolOff h2 q hq).2.2, hj.frameP h2, hj.frameG, hj.poolG h2, hj.poolW h2,
      hj.poolS h2, hfm⟩ hpost hrsp1 hpost.2.2) fun st2 hj2 ↦ .inl ?_
  obtain ⟨hpc2, hrsp2, hdf2, hk2, hs2, hpool2⟩ := hj2
  have hmv := RtMove.of_rtStep hstep
  have hpoolNo : ∀ q, InRange A.p poolBytes q → ¬ σ'.own q := fun q hq ↦
    hmv.notOwn (hj.poolOff h2 q (.inl hq)).1 (hj.poolOff h2 q (.inl hq)).2.1 (hnLq q ⟨h2, .inl hq⟩)
  have hrt : RtAt rt σ' st2.data.dmem :=
    ⟨rt.inv_frame σ' _ _ hstep.1.1 fun q hq ↦ hs2 q fun hp ↦ hpoolNo q hp hq,
      LiveApart.of_kept hstep.1.2.1 hk2,
      GotSlots.of_sameOutside hstep.1.2.2 hs2 fun l hl i hi hp ↦
        hj.got _ (.inr (.inr (.inr (.inl ⟨h2, h2, .inl hp⟩)))) l hl i hi (inRange_self (by omega))⟩
  have hkd : Kept st.data.dmem st2.data.dmem := fun q hq ↦ hk2 q (hpost.2.1.2 q hq)
  -- The appended rows: `drain`'s, off its frame and the pool.
  have hrows : ∀ i, L.pos 0 ≤ i → i < L.pos L.n → ∀ b < tb.kind.size,
      st2.data.dmem.get? (rowAddr tb.kind L.chunkPtr i + BitVec.ofNat 64 b) = some (L.bytes i b) :=
    fun i hi0 hi b hb' ↦ by
      have a := hn.row_off hi hb'
      have hnp : ¬ InRange A.p poolBytes (rowAddr tb.kind L.chunkPtr i + BitVec.ofNat 64 b) := fun h ↦
        a.pool h2 ⟨h2, .inl h⟩
      rw [hs2 _ hnp]
      refine AppendBytes.row hpost.1 hi0 hi hb' fun hd ↦ ?_
      rcases hd with hd | hd | hd | hd | ⟨j, hjT, hd⟩
      · refine a.low (hlowW _ ((hst _).mp ?_))
        unfold scratch at hd; unfold scratchRet
        exact Nat.lt_of_lt_of_le hd (by omega)
      · rw [hc.2.2.2.1] at hd
        exact hnp (inRange_shift hd (by decide) (by decide))
      · exact a.own hd
      · exact isSome_not_isNone a.mapped hd
      · exact a.lines h2 lines htls j hjT hd
  refine bjoin_post hj hzK hn h0 (lines := lines) (fun _ ↦ htls) hmv (fun q h ↦ ⟨h2, h⟩)
    (fun b h ↦ ⟨h2, h⟩) hrt hrsp2 hdf2 hkd (fun q hq ↦ ?_) hrows (fun _ ↦ hpool2) (fun _ ↦ ?_) rfl
    (hpc2.trans (Tbl.lJ_addr hcode tb))
  · have hnp : ¬ InRange A.p poolBytes q := fun h ↦ hq (.inr (.inr (.inr (.inl ⟨h2, h⟩))))
    rw [hs2 q hnp]
    refine (hpost.1 q fun hd ↦ ?_).2 fun i h0 hi hr ↦ hq (.inl ⟨i, h0, hi, hr⟩)
    rcases hd with hd | hd | hd
    · refine hq (.inr (.inl ((hst q).mp ?_)))
      unfold scratch at hd; unfold scratchRet
      exact Nat.lt_of_lt_of_le hd (by omega)
    · rw [hc.2.2.2.1] at hd
      exact hnp (inRange_shift hd (by decide) (by decide))
    · rcases hd with hd | hd | hd
      · exact hq (.inr (.inr (.inr (.inr (.inl hd)))))
      · exact hq (.inr (.inr (.inr (.inr (.inr (.inl hd))))))
      · exact hq (.inr (.inr (.inr (.inr (.inr (.inr hd))))))
  · refine ⟨lines', TlsScratch.keep hstep.2.1 hk2 hs2 fun i hi q hq hp ↦ ?_, fun i hi q hq ↦ hstep.2.2.1 i hi q hq⟩
    exact ((hli i hi).1 q (.inl hq)).2.2.2.2.1 ⟨h2, .inl hp⟩

end

/-! ## Both paths -/

section
variable [Host]

/-- **From a table's dispatch's end to its join's end** (`DLink`): `drain`'s path (`hjoin_drain`) or
the inline path (`hjoin_inline`), or a stop. -/
theorem hjoin_of (tb : Tbl) {K0 : Nat} (hcode : Placed code K0) {rt : Runtime} {S Sw Sd : Nat}
    {A : AGhost} {m0 : MachineData} (hdr : DrainSpecRaceFree rt Sd A.cell A.off) (hjob : TblJob rt Sd A tb)
    (halign : A.F.toNat % 16 = 0)
    (hzK : ∀ t q, (A.g t).Z q → ∃ t', t.idx ≤ t'.idx ∧ (A.g t').K q) {st : MachineState}
    (hcg : 2 ≤ A.T → CellsGot A.T A.tbs A.off) (h0 : (A.g tb).c0 ≤ chunksOf (A.g tb).E)
    {σL : RtState} {dS : DataMem} (h : DLink tb K0 rt S Sw Sd A m0 σL dS st) :
    Eventually (step1 Host.exe) (fun st' ↦ BJoin tb K0 rt S A m0 σL dS st' ∨ AtStop st') st := by
  rcases h with ⟨σd, X, L, N, C, dp, dC, hL, hLn, h2, hc, h13, hp, hinv, hj, hn⟩ |
    ⟨σd, X, L, N, C, dp, d0, hL, hLn, hin, hp, hcl, hinv, hj, hn⟩ | hs
  · exact hjoin_drain tb hcode hdr hjob hzK hL hLn h2 hc h13 hp hinv hj hn h0 (hcg h2)
  · exact hjoin_inline tb hcode halign hzK hL hLn hin hp hcl hinv hj hn h0
  · exact .done _ (.inr hs)

/-- **Table `tb`'s dispatch's end to its join's end** (`HJoin`), under `drain`'s contract and the
table's trampoline's: `hjoin_of` after `AppendPre.dend_link`. -/
theorem hjoin_spec (tb : Tbl) {K0 : Nat} (hcode : Placed code K0) {rt : Runtime} {S Sw Sd : Nat}
    {A : AGhost} {m0 : MachineData} (hdr : DrainSpecRaceFree rt Sd A.cell A.off)
    (hjob : TblJob rt Sd A tb) : HJoin tb K0 rt S Sw Sd A m0 :=
  fun hpre _ _ _ hl hT he h ↦ hjoin_of tb hcode hdr hjob (hpre.pub tb).align hpre.zK
    hpre.cellsGot (hpre.c0_le tb) (hpre.dend_link tb hl hT he h)

/-- **The `XOR` table's dispatch's end to its join's end** (`HJoinX`), under `drain`'s contract and
the table's trampoline's: `hjoin_of` after `AppendPre.xend_link`. -/
theorem hjoinX_spec {K0 : Nat} (hcode : Placed code K0) {rt : Runtime} {S Sw Sd : Nat}
    {A : AGhost} {m0 : MachineData} (hdr : DrainSpecRaceFree rt Sd A.cell A.off)
    (hjob : TblJob rt Sd A .xor) : HJoinX K0 rt S Sw Sd A m0 :=
  fun hpre _ _ hl harr0 hmap hgs hT h ↦
    hjoin_of .xor hcode hdr hjob (hpre.pub .xor).align hpre.zK
      hpre.cellsGot (hpre.c0_le .xor) (hpre.xend_link hl harr0 hmap hgs hT h)

end

end

#guard_axioms hjoin_spec
#guard_axioms hjoinX_spec

end ProverX64V3Clmul.Trace.Append
