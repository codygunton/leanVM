module

public import ProverAsm.Layout.X64.Build.S4.Later
public import ProverAsm.Layout.X64.Build.S4.Wins
public import ProverAsm.Layout.X64.Build.Back.MemFacts
public import ProverAsm.Layout.X64.Build.Back.GPow
import ProverAsm.Contract.Prove.ReadyState

/-!
# The tables' fills (S4): the bytes that a fill reads and writes

- `CtxB`, `WsB`: a byte of the `FillCtx`; a byte that a fill of table `t` writes (a window's, `filled`, `IN_TASK`).
`ws_cls`: they are those of `fa4`. `ws_ok`: the caller may give them.
- `arg_src`, `reads_cls`: a byte that the fill reads is one of the context's, one that the build reads and does not
write, or one of a block of the build that no window has.
- `gt_off`, `gt_loose`: `TABLES` and its buffers are apart from what the build reads and from what it was given.
- `JobByte.back`, `JobByte.gt`, `gb_usable`: the read-only data, `TABLES` and its buffers.
-/

namespace ProverAsm.Layout.X64.Build.S4

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement (vtableRegions tlsIndexRegions)
open ProverAsm.Statement.Build.X64
open LeanVM.Parameters LeanVM.Protocol.Verifier
open ProverAsm.Model.Witness.Columns
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3 ProverAsm.Layout.X64.Build.Disp
    ProverAsm.Layout.X64.Build.Back

set_option Elab.async false

@[expose] public section

/-- The regions of `BuildPre` that the build reads or is given. -/
abbrev buildRs [Kraken.Labels] (tb : BitVec 64) (a : BuildArgs) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++ traceBlocks m0.dmem
      (off (proveBuildLoc.exec m0) 56) ++
    (vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod)

/-- The `FillCtx`'s address at a fill's call. -/
abbrev ctxP (m0 : MachineData) : BitVec 64 := Fragment.fragBase m0 + BitVec.ofNat 64 1352

/-- **A byte that a fill of table `t` writes**: a window's, `filled`, `IN_TASK`. -/
def WsB [Kraken.Labels] (tb : BitVec 64) (m0 : MachineData) (ba : BufAddrs) (W : Array Win) (t : Nat) (q : BitVec 64) :
    Prop :=
  (∃ i < tableWidths.getD t 0, WinQ ba (tableWin W t i) q) ∨ InRange (off (ctxP m0) 96) 8 q ∨
      InRange (tb + addrOf inTaskDtpoffLabel) 1 q

end

public section

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S Sf : Nat} {σ0 σ : RtState} {T : Nat} {cold : Option
    Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches}
    {a : BuildArgs} {cd t : Nat}
  {m0 d d1 : MachineData} {l : Nat → BitVec 64 × Nat} {fr : List (BitVec 64 × Nat)} {wins : Array Win} {bP : Bufs}
      {ba : BufAddrs}
  {g : Nat → BitVec 64} {q : BitVec 64}

/-- **A live block off the pool's memory** holds no byte of the pool, of its threads or of the workers' numbers. -/
theorem _root_.ProverAsm.Contract.Layout.PoolAtStart.live_net {d : DataMem}
    (h : PoolAtStart cold σ T pool wp cell sc d) (hla : LiveApart σ d) {b : BitVec 64 × Nat} (hb : b ∈ σ.live)
    (hp : ∀ q, InRange b.1 b.2 q → ¬ PoolMem pool wp T d q ∧ ¬ (2 ≤ T ∧ LateMem σ T sc.tbs q)) (hq : InRange b.1 b.2 q)
    :
    ¬ BarFix.PoolNet σ T pool wp cell sc.tbs d q := by
  cases cold with
  | none => exact BarFix.live_net h hla h.pos hb hp hq
  | some n =>
    obtain ⟨rfl, -, -, htls, hcell, -⟩ := h
    have h1 : ¬ 2 ≤ 1 := by decide
    have word : ¬ InRange (sc.tbs 0 + addrOf workerIdDtpoffLabel) 8 q := fun hx ↦
      (htls 0 Nat.one_pos).2.2.2.2.2.2 _ (.inr (.inl hx)) b hb hq
    rintro (⟨h2, -⟩ | hx | ⟨i, hi, ⟨h2, -⟩ | hx⟩ | ⟨h2, -⟩)
    · exact h1 h2
    · exact word (hcell ▸ hx)
    · exact h1 h2
    · obtain rfl : i = 0 := by omega
      exact word hx
    · exact h1 h2

/-! ## `TABLES` and its buffers -/

/-- **What the build reads or is given, and its frame**, hold none of `TABLES` and its buffers. -/
theorem gt_off (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hq : InRange (rspOf m0) 2888 q ∨
    InRegions (buildRs tb a m0) q) :
    ¬ TabB q ∧ ¬ InRegions (gPowBlocks m0.dmem) q := by
  have hTr := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hB := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases hq with hq | ⟨r, hr, hq⟩
  · exact ⟨fun hx ↦ hTr q ⟨_, List.mem_cons_self, hx⟩ ⟨_, List.mem_cons_self, hq⟩, fun hx ↦
      hB q hx ⟨_, List.mem_cons_self, hq⟩⟩
  · exact ⟨fun hx ↦ hTr q ⟨_, List.mem_cons_self, hx⟩ ⟨r, List.mem_cons_of_mem _ hr, hq⟩,
      fun hx ↦ hB q hx ⟨r, List.mem_cons_of_mem _ (List.mem_append_left _ hr), hq⟩⟩

theorem taken_rs {b : BitVec 64 × Nat} (hb : b ∈ a.taken) : b ∈ buildRs tb a m0 :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb))

/-- **A loose byte** is none of `TABLES`' and its buffers'. -/
theorem gt_loose (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hl : LooseA σ0 T sc a m0 q) :
    ¬ TabB q ∧ ¬ InRegions (gPowBlocks m0.dmem) q := by
  refine ⟨fun hx ↦ (tab_firm h hx).2 hl, fun ⟨b, hb, hq⟩ ↦ ?_⟩
  have hla := h.rtPre.2.2.1
  have hbl := (gp_block h hb).1
  rcases hl with (h1 | h1 | ⟨i, hi, h1⟩) | ⟨r, hr, h1⟩
  · obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    exact hla.1 b hbl j hj h1
  · exact unm_none h1 (BarFix.mapped (hla.2.2 b hbl).1 hq)
  · exact h.scratchGPow ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩
      ⟨b, hb, hq⟩
  · exact (gt_off h (.inr ⟨r, taken_rs hr, h1⟩)).2 ⟨b, hb, hq⟩

/-- `TABLES`' buffers later. -/
theorem gb_same (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False) σ d) :
    gPowBlocks d.dmem = gPowBlocks m0.dmem :=
  ProverAsm.Contract.Prove.EntryImage.gPowBlocks_same fun _ hi ↦ gpow_same h hS8 P.sub P hi

/-! ## Bytes that the caller may give -/

/-- A byte off the frame is off the callees' stack. -/
theorem stack_num (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hs : ¬ scratchRet m0 S q) :
    ¬ ((rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat) := fun hx ↦ by
  have h1 := h.rtPre.1.1
  have h2 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  refine hs ?_
  unfold scratchRet
  rw [Sym.inRange_iff (by rw [Fragment.sub_toNat h1]; omega), Fragment.sub_toNat h1]
  omega

/-- **A byte of the read-only data** is one that a job may use, and not loose; it is off the frame and `IN_TASK`. -/
theorem _root_.ProverAsm.Layout.X64.Build.Disp.JobByte.back (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc
    proveBuildLoc a
    m0) (hS8 : 8 ≤ S)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False) σ d)
    {r : BitVec 64 × Nat}
    (hr : r ∈ vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod)
    (hq : InRange r.1 r.2 q)
    (hm : (m0.dmem.get? q).isSome) :
    JobByte S σ0 T pool wp cell sc m0 l σ d q ∧ ¬ LooseF σ0 T sc fr m0 q ∧ ¬ InRange (rspOf m0) 2888 q ∧
      ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q := by
  have hr' : r ∈ buildRs tb a m0 := List.mem_append_right _ hr
  obtain ⟨o1, o2, o3, o4, o5⟩ := given_byte h hr' hq
  have hl : ¬ LooseF σ0 T sc fr m0 q := by
    rintro ((h1 | h1 | ⟨i, hi, h1⟩) | ⟨b, hb, h1⟩)
    · exact o1 h1
    · exact unm_none h1 hm
    · exact o4 ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩
    · exact back_taken h hr hq ⟨b, P.sub b hb, h1⟩
  exact ⟨⟨P.kept q hl hm, o3, P.offRt hl (gotApart_byte (h.entry hr').2.2 hq) o4, stack_num h o2⟩, hl, o5,
      (back_byte h hS8 hr hq).1.2.2.2⟩

/-- **A byte of `TABLES`** is one that a job may use, and not loose. -/
theorem _root_.ProverAsm.Layout.X64.Build.Disp.JobByte.gt (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc
    proveBuildLoc a m0)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False) σ d)
    (hq : TabB q) :
    JobByte S σ0 T pool wp cell sc m0 l σ d q ∧ ¬ LooseF σ0 T sc fr m0 q := by
  obtain ⟨hm, hn⟩ := tab_firm h hq
  have hl : ¬ LooseF σ0 T sc fr m0 q := fun hx ↦ hn (loose_mono P.sub hx)
  have hO := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨⟨P.kept q hl hm, fun hb ↦ (pool_firm h hb hm).2 hq, P.offRt hl (gotApart_byte h.gotTables hq) fun hx ↦
      h.scratchTables hx hq,
    stack_num h (Fragment.not_scratchRet_of_offStack h.rtPre.1 hO hq)⟩, hl⟩

/-- **A byte of `TABLES`' buffers** may be given to a fill. -/
theorem gb_usable (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hSf : Sf + 8 ≤ S)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False) σ d)
    (hrsp : rspOf d = Fragment.fragBase m0)
    {kind : ProverAsm.Model.Witness.Tables.TableKind} {fa : FillArgs} (hq : InRegions (gPowBlocks m0.dmem) q) :
    TableFill.Call.Usable ⟨rt, Sf, σ, T, pool, wp, cell, tb, { sc with lines := l }, kind, fa, d, cold⟩ q := by
  have hl : ¬ LooseF σ0 T sc fr m0 q := fun hx ↦ (gt_loose h (loose_mono P.sub hx)).2 hq
  obtain ⟨b, hb, hq⟩ := hq
  have hla := h.rtPre.2.2.1
  have hbl := (gp_block h hb).1
  have hO := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hst := stack_num h (Fragment.not_scratchRet_of_offStack h.rtPre.1 (hO b hb) hq)
  refine ⟨P.kept q hl (BarFix.mapped (hla.2.2 b hbl).1 hq), fun hx ↦ h.2.2.2.2.1.live_net hla hbl
    (fun x hx ↦ ⟨fun hy ↦ h.gbPool b hb x hx (.inl hy), fun hy ↦ h.gbPool b hb x hx (.inr hy)⟩) hq (net_back P hx),
    P.offRt hl (gotApart_byte (h.rtPre.2.2.2.2.1.2.1 _ hbl) hq) fun hx ↦ h.scratchGPow hx ⟨b, hb, hq⟩, fun hs ↦ hst ?_⟩
  have h1 := h.rtPre.1.1
  have h2 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have e1 : (rspOf d).toNat = (rspOf m0).toNat - 8 := by rw [hrsp]; exact Fragment.fragBase_toNat (m := m0) h.frame.1
  have e2 : (rspOf d - BitVec.ofNat 64 Sf).toNat = (rspOf m0).toNat - 8 - Sf :=
      by rw [Fragment.sub_toNat (by omega), e1]
  have hs : InRange (rspOf d - BitVec.ofNat 64 Sf) (Sf + 8) q := hs
  rw [Sym.inRange_iff (by rw [e2]; omega), e2] at hs
  omega

omit [Host] in
/-- **The words that the threads' code reads** are not loose. -/
theorem ro_loose [Kraken.Labels] (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hT : 2 ≤ T)
    (hq : ThreadRo q) :
    ¬ LooseA σ0 T sc a m0 q := by
  obtain rfl := h.2.2.2.2.1.two hT
  have hr := ro_byte h hT hq
  obtain ⟨-, -, -, h4, -⟩ := h.frame.sharedApart.2.2.2.2.1 hT q hq
  rintro ((h1 | h1 | ⟨i, hi, h1⟩) | h1)
  · exact hr.1 h1
  · exact unm_none h1 hr.2.2.2.2
  · exact h4 ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩
  · exact (h.entryOk (v := (gPowersVtableLabel, gPowersTrampoline)) List.mem_cons_self).ro hT q hq h1

/-- A loose byte is off the frame and `IN_TASK`. -/
theorem loose_nf (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hl : LooseA σ0 T sc a m0
    q) :
    ¬ InRange (rspOf m0) 2888 q ∧ ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q :=
  ⟨fun hx ↦ (frame_firm h hS8 (.inl (h.frame.inFrag_iff.2 (by have := (frame_iff h).1 hx; omega)))).2 hl, fun hx ↦
      (frame_firm h hS8 (.inr hx)).2 hl⟩

/-! ## What a fill writes -/

/-- The context's 104 bytes are in the frame. -/
theorem ctx_frame (_ : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {i : Nat} (hi : i < 104) :
    InRange (rspOf m0) 2888 (ctxP m0 + BitVec.ofNat 64 i) := by
  rw [ctxP, Fragment.fragBase_add m0 (by omega), add_ofNat_add]
  exact inR _ (by omega)

/-- **A byte of a block of the witness**: a job may use it; it was the runtime's or not data memory at the start. -/
theorem SG.job (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (H : SG cold Q rt S σ0 T pool wp cell sc a cd tb m0 t fr wins bP l ba σ g d) {x : BitVec 64 × Nat}
    (hx : x ∈ blocksE g ba
    bP) (hq : InRange x.1 x.2 q) :
    JobByte S σ0 T pool wp cell sc m0 l σ d q ∧ (σ0.own q ∨ Unm m0 q) := by
  obtain ⟨b1, b2, -⟩ := H.byte hx hq
  exact ⟨(JobByte.block h hS8 H.past b1 (H.line x hx) hq b2).1, b2⟩

/-- A window's byte is of a buffer's block. -/
theorem SG.win (H : SG cold Q rt S σ0 T pool wp cell sc a cd tb m0 t fr wins bP l ba σ g d) {i : Nat}
    (hq : WinQ ba (tableWin (winsB a wins) t i) q) :
    ∃ x ∈ ba.blocks bP, InRange x.1 x.2 q :=
  let ⟨_, h2, h3⟩ := win_block (b := bP) (H.link.fits _) hq
  ⟨_, h2, h3⟩

omit [Host] in
/-- A buffer's block is one of the witness's. -/
theorem blocks_mem {x : BitVec 64 × Nat} (hx : x ∈ ba.blocks bP) : x ∈ blocksE g ba bP :=
  List.mem_append_right [gbOf g, (g 98, 864), (g 99, 648), (g 173, 16 * nCols)] hx

/-- **What a fill writes, the build may give.** -/
theorem ws_ok (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (H : SG cold Q rt S σ0 T pool wp cell sc a cd tb m0 t fr wins bP l ba σ g d) (hq : WsB tb m0 ba (winsB a wins) t q)
    :
    JobByte S σ0 T pool wp cell sc m0 l σ d q ∧ (2 ≤ T → ¬ ThreadRo q) := by
  rcases hq with ⟨i, -, hq⟩ | hq | hq
  · obtain ⟨x, hx, hin⟩ := H.win hq
    obtain ⟨h1, h2⟩ := H.job h hS8 (blocks_mem hx) hin
    exact ⟨h1, fun hT hr ↦ ro_loose h hT hr (looseF_own h2)⟩
  · obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    rw [off, add_ofNat_add]
    have hf := ctx_frame h (i := 96 + j) (by omega)
    exact ⟨JobByte.frame h hS8 H.past hf, fun hT hr ↦ (ro_byte h hT hr).2.2.1 (h.frame.inFrag_iff.2 (by
        have := (frame_iff h).1 hf; omega))⟩
  · refine ⟨?_, fun hT hr ↦ (ro_byte h hT hr).2.2.2.1 hq⟩
    rw [BarFix.one hq]
    exact D3.inTask_job h hS8 H.past

/-- **The bytes of `fa4`'s regions**, of `filled` and of `IN_TASK`. -/
theorem ws_cls (ht : t < 6) (hwa : WinsAt d.dmem (g 173) ba (winsB a wins))
    (hq : InRegions ((fa4 a (winsB a wins) t m0 g d.dmem).regions ++ [(off (ctxP m0) 96, 8),
    (tb + addrOf inTaskDtpoffLabel, 1)]) q) :
    WsB tb m0 ba (winsB a wins) t q := by
  obtain ⟨r, hr, hq⟩ := hq
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (show w ∈ winsOf d.dmem (g 173) (winsB a wins) t from hw)
    have hl : (tableWin (winsB a wins) t i).len ≠ 0 := fun h0 ↦ by
      have : (q - winAddr d.dmem (g 173) t i).toNat < 8 * (tableWin (winsB a wins) t i).len := hq
      omega
    refine .inl ⟨i, by rw [← nc_width ht]; exact List.mem_range.1 hi, ?_⟩
    have hq : InRange (winAddr d.dmem (g 173) t i) (8 * (tableWin (winsB a wins) t i).len) q := hq
    rwa [winAddr_eq hwa hl] at hq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inr (.inl hq)
    · exact .inr (.inr hq)

/-- A byte off the windows, the frame and `IN_TASK` is none that a fill writes. -/
theorem not_ws (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (h1 : ∀ i < tableWidths.getD t 0,
    ¬ WinQ
    ba (tableWin (winsB a wins) t i) q)
    (h2 : ¬ InRange (rspOf m0) 2888 q) (h3 : ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) :
    ¬ WsB tb m0 ba (winsB a wins) t q := by
  rintro (⟨i, hi, hx⟩ | hx | hx)
  · exact h1 i hi hx
  · obtain ⟨j, hj, rfl⟩ := inRange_eq hx
    rw [off, add_ofNat_add] at h2
    exact h2 (ctx_frame h (by omega))
  · exact h3 hx

/-- A byte that was neither the runtime's nor unmapped at the start is in no window. -/
theorem SG.not_win (H : SG cold Q rt S σ0 T pool wp cell sc a cd tb m0 t fr wins bP l ba σ g d)
    (hq : ¬ (σ0.own q ∨ Unm m0 q))
    (i : Nat) :
    ¬ WinQ ba (tableWin (winsB a wins) t i) q := fun hw ↦
  let ⟨_, hx, hin⟩ := H.win hw
  hq (H.byte (blocks_mem hx) hin).2.1

/-! ## What a fill reads -/

omit [Host] in
/-- The receivers' tables are the build's. -/
theorem self_tables {x : Label × List UInt8} (hx : x ∈ selfTables t) : x ∈ buildTables ++ blockLanesTables ++ runRodata
    ++
    ProverAsm.Statement.Keccak.linearTables ++ tableFillTables ++ keccakPaddingTables ++
        ProverAsm.Statement.Keccak.keccakFTables := by
  iterate 6 refine List.mem_append_left _ ?_
  unfold selfTables at hx
  split at hx
  · rw [List.mem_singleton.1 hx]
    simp [buildTables]
  · split at hx
    · rw [List.mem_singleton.1 hx]
      simp [buildTables]
    · exact absurd hx List.not_mem_nil

/-- **A byte that a fill reads** of the arguments, by where it is: what the build may give and no fill writes; none of
`TABLES`. -/
structure ReadB (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches)
    (a : BuildArgs) (m0 : MachineData)
    (l : Nat → BitVec 64 × Nat) (σ : RtState) (d : MachineData) (ba : BufAddrs) (W : Array Win) (t : Nat)
    (q : BitVec 64) : Prop where
  job : JobByte S σ0 T pool wp cell sc m0 l σ d q
  ws : ¬ WsB tb m0 ba W t q
  gt : ¬ TabB q ∧ ¬ InRegions (gPowBlocks m0.dmem) q
  /-- Where it is: in the frame, loose, or in the build's regions. -/
  src : InRange (rspOf m0) 2888 q ∨ LooseA σ0 T sc a m0 q ∨ InRegions (buildRs tb a m0) q

/-- What the build reads and does not write. -/
theorem read_src (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (H : SG cold Q rt S σ0 T pool wp
    cell
    sc a cd
    tb m0 t fr wins bP l ba σ g d)
    (K : SrcByte S σ0 T pool wp cell tb sc m0 l σ d q) (hr : InRegions (buildRs tb a m0) q) :
    ReadB rt S σ0 T pool wp cell tb sc a m0 l σ d ba (winsB a wins) t q :=
  ⟨K.job, not_ws h (fun i _ ↦ H.not_win K.own i) K.frame K.task, gt_off h (.inr hr), .inr (.inr hr)⟩

/-- A loose byte in no window. -/
theorem read_loose (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hj : JobByte S σ0 T pool wp cell sc m0 l σ d q) (hl : LooseA σ0 T sc a m0 q) (hw : ∀ i < tableWidths.getD t 0, ¬
    WinQ ba (tableWin (winsB a wins) t i) q) :
    ReadB rt S σ0 T pool wp cell tb sc a m0 l σ d ba (winsB a wins) t q :=
  ⟨hj, not_ws h hw (loose_nf h hS8 hl).1 (loose_nf h hS8 hl).2, gt_loose h hl, .inr (.inl hl)⟩

/-- **A byte of one of the first four blocks** (`gpow`, the arrays of `Vec`s, the windows' slices) is in no window. -/
theorem SG.head_win (H : SG cold Q rt S σ0 T pool wp cell sc a cd tb m0 t fr wins bP l ba σ g d) {x : BitVec 64 × Nat}
    (hx : x ∈ [gbOf g, (g 98, 864), (g 99, 648), (g 173, 16 * nCols)]) (hq : InRange x.1 x.2 q) (i : Nat) :
    ¬ WinQ ba (tableWin (winsB a wins) t i) q :=
  fun hw ↦ by
  obtain ⟨y, hy, hin⟩ := H.win hw
  have hap := H.bufs.apart
  rw [blocks_fills] at hap
  exact (List.pairwise_append.1 (show ([gbOf g, (g 98, 864), (g 99, 648), (g 173, 16 * nCols)] ++ ba.blocks bP).Pairwise
      BlockApart from hap)).2.2
    x hx y hy q hq hin

/-- **The arguments' bytes** that a fill reads: what the build reads and does not write. -/
theorem arg_src (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l (freed1 a) (fun _ ↦ False) σ d)
    (hq : ArgReads a m0 (progB m0) q) :
    SrcByte S σ0 T pool wp cell tb sc m0 l σ d q ∧ InRegions (buildRs tb a m0) q := by
  have srcm : ∀ {r : BitVec 64 × Nat}, r ∈ buildReads proveBuildLoc m0 ++ traceBlocks m0.dmem
      (off (proveBuildLoc.exec m0) 56) → InRange r.1 r.2 q →
      (m0.dmem.get? q).isSome → SrcByte S σ0 T pool wp cell tb sc m0 l σ d q ∧ InRegions (buildRs tb a m0) q :=
          fun {r} hr hq hm ↦ by
    have hs : r ∈ srcL a m0 := (List.mem_append.1 hr).elim (fun hr ↦ List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ hr)))
      fun hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)
    refine ⟨src_byte h hS8 P hs hq hm (arg_nfr h P.sub hr hq), ⟨r, ?_, hq⟩⟩
    exact (List.mem_append.1 hr).elim (fun hr ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ hr))))
      fun hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)
  obtain ⟨⟨-, -, ⟨cap, c0, -, -, c3⟩, -, -⟩, hc0, -⟩ := h.args.1
  have hcap : a.mem.pages.size ≤ a.pagesCap := (wordOf_usizeAt c0).symm.trans (wordOf_usizeAt hc0) ▸ c3.1
  rcases hq with hq | ⟨r, hr, hq⟩ | hq | ⟨p, hp, hq⟩ | hq
  · exact srcm (r := (proveBuildLoc.exec m0, 296)) (List.mem_append_left _ List.mem_cons_self) hq
      (BarFix.mapped (execAt_mapped h.args.1) hq)
  · exact srcm (List.mem_append_right _ hr) hq
      (BarFix.mapped (h.rtPre.2.2.1.2.2 _ (h.2.2.2.2.2.2.2.2.2.2.2.2.1 r (List.mem_append_right _ hr))).1 hq)
  · have h0 : 0 < a.mem.pages.size := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0] at hq
      exact absurd hq (Nat.not_lt_zero _)
    exact ⟨(cell_src h hS8 P ⟨(a.pagesBuf, 8 * a.mem.pages.size), by simp [cellReads], hq⟩).1,
      ⟨_, taken_rs (pages_taken h0 hcap).2, Nat.lt_of_lt_of_le hq (Nat.mul_le_mul_left 8 hcap)⟩⟩
  · exact ⟨(cell_src h hS8 P ⟨(a.pages p, 32 * 2 ^ 16), List.mem_append_right _ (List.mem_map.2 ⟨p, List.mem_range.2 hp,
      rfl⟩), hq⟩).1,
      ⟨_, taken_rs (pages_taken hp hcap).1, hq⟩⟩
  · obtain ⟨pb, ⟨cap', -, -, h16, -⟩, -⟩ := h.args.2.1
    have hr : (progB m0, 48 * wordOf m0.dmem (off (proveBuildLoc.program m0) 16) 8) ∈ buildReads proveBuildLoc m0 :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hin : InRange (progB m0) (48 * wordOf m0.dmem (off (proveBuildLoc.program m0) 16) 8) q := by
      rw [wordOf_usizeAt h16]
      exact hq
    exact srcm (List.mem_append_left _ hr) hin (BarFix.mapped (h.read_mapped (List.mem_append_left _ hr)) hin)

/-- **`fa4`'s bytes.** -/
theorem reads_cls (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) (ht : t < 6)
    (H : SG cold Q rt S σ0 T pool wp cell sc a cd tb m0 t (freed1 a) wins bP l ba σ g d) (R : RowS σ0 T sc m0 t
    (freed1 a) l
    ba
    bP σ g d)
    (hq : (fa4 a (winsB a wins) t m0 g d.dmem).reads q) :
    ReadB rt S σ0 T pool wp cell tb sc a m0 l σ d ba (winsB a wins) t q := by
  have P := H.past
  have hB := H.base.base
  have arg : ArgReads a m0 (progB m0) q → ReadB rt S σ0 T pool wp cell tb sc a m0 l σ d ba (winsB a wins) t q :=
      fun hx ↦
    let ⟨K, hr⟩ := arg_src h hS8 P hx
    read_src h H K hr
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
  · -- the context
    obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    have hf := ctx_frame h (i := j) (by omega)
    have hff : Fragment.InFrag m0 2888 (ctxP m0 + BitVec.ofNat 64 j) :=
        h.frame.inFrag_iff.2 (by have := (frame_iff h).1 hf; omega)
    refine ⟨JobByte.frame h hS8 P hf, ?_, gt_off h (.inl hf), .inl hf⟩
    rintro (⟨i, hi, hx⟩ | hx | hx)
    · obtain ⟨x, hx, hin⟩ := H.win hx
      exact (loose_nf h hS8 (looseF_own (H.byte (blocks_mem hx) hin).2.1)).1 hf
    · have h8 := h.frame.1
      have h2 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
      have hfb := Fragment.fragBase_toNat (m := m0) h8
      simp only [ctxP, off, add_ofNat_add] at hx
      rw [Sym.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
        toNat_add_ofNat _ _ (by omega)] at hx
      omega
    · rw [BarFix.one hx] at hff
      exact it_notFrag h hS8 hff
  · -- the slices
    obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    have hc : 16 * columnBases.getD t 0 + j < 16 * nCols := by
      have hw := nc_width ht
      have h0 : 0 < (kindOf t).nCommittedColumns := by omega
      have := col_lt ht (i := (kindOf t).nCommittedColumns - 1) (by omega)
      rw [columnBases_eq]
      omega
    rw [off, add_ofNat_add]
    have hin : InRange (g 173) (16 * nCols) (g 173 + BitVec.ofNat 64 (16 * columnBases.getD t 0 + j)) := inR _ hc
    have hJ := H.job h hS8 (x := (g 173, 16 * nCols)) (by simp [blocksE]) hin
    exact read_loose h hS8 hJ.1 (looseF_own hJ.2) fun i _ ↦ H.head_win (x := (g 173, 16 * nCols)) (by simp) hin i
  · exact arg (.inl hq)
  · exact arg (.inr (.inl hq))
  · exact arg (.inr (.inr (.inl hq)))
  · exact arg (.inr (.inr (.inr (.inl hq))))
  · -- `gpow`
    have hin : InRange (gbOf g).1 (gbOf g).2 q := by
      show InRange (g 22) (8 * (g 26).toNat) q
      rw [span_eq h hB]
      exact hq
    have hJ := H.job h hS8 (x := gbOf g) (by simp [blocksE]) hin
    exact read_loose h hS8 hJ.1 (looseF_own hJ.2) fun i _ ↦ H.head_win (x := gbOf g) (by simp) hin i
  · rw [R.prog] at hq
    exact arg (.inr (.inr (.inr (.inr hq))))
  · -- the `KECCAK` input lanes
    obtain ⟨b0, h1, -⟩ := H.link.ex
    have hw5 := (split_win h1 5).1
    have hle := (H.link.lanes a.fill t).1
    have hsz : (keccakInputsOf a.blocks (stepsOf a)).size = qkeccakSlots * stepsOf a := Array.size_ofFn
    have hq5 : WinQ ba ⟨(wins.getD 5 Win.empty).buf, (wins.getD 5 Win.empty).off, qkeccakSlots * stepsOf a⟩ q := by
      unfold WinQ
      rw [show (Win.mk (wins.getD 5 Win.empty).buf (wins.getD 5 Win.empty).off (qkeccakSlots * stepsOf a)).buf = .stack
          from hw5, ← hsz]
      show InRange (ba.q + _) _ q
      rw [H.bufs.q, ← H.states]
      exact hq
    have hf5 : (wins.getD 5 Win.empty).off + qkeccakSlots * stepsOf a ≤ bP.len (wins.getD 5 Win.empty).buf := hsz ▸ hle
    obtain ⟨-, hx, hin⟩ := win_block (b := bP) (w := ⟨(wins.getD 5 Win.empty).buf, (wins.getD 5 Win.empty).off,
        qkeccakSlots * stepsOf a⟩) hf5 hq5
    have hJ := H.job h hS8 (blocks_mem hx) hin
    refine read_loose h hS8 hJ.1 (looseF_own hJ.2) fun i _ hw ↦ ?_
    have hap := H.bufs.apart
    rw [blocks_fills] at hap
    have hl : (tableWin (winsB a wins) t i).len ≠ 0 := fun h0 ↦ by
      unfold WinQ at hw
      rw [h0] at hw
      exact absurd hw (Nat.not_lt_zero _)
    refine win_apart (b := bP)
      (List.pairwise_append.1 (show ([gbOf g, (g 98, 864), (g 99, 648), (g 173, 16 * nCols)] ++ ba.blocks bP).Pairwise
          BlockApart from hap)).2.1
      (fun x hx h0 ↦ (H.bufs.fresh x (by rw [blocks_fills]; exact blocks_mem hx) h0).2.2.2.1) (H.link.fits _) hf5
          (H.link.statesApart hl) hw hq5
  · -- the padding row
    have hin : InRange (g 224, rowBytes t).1 (g 224, rowBytes t).2 q := hq
    have hl := R.own.bytes q hin
    refine read_loose h hS8 (JobByte.fresh h P R.own.live R.own.line hin hl) (loose_mono P.sub hl) fun i _ hw ↦ ?_
    obtain ⟨x, hx, hin'⟩ := H.win hw
    exact live_not_both P.rt.1.2.1 R.own.live (H.byte (blocks_mem (g := g) hx) hin').1 (fun e ↦
        R.own.off (e ▸ blocks_mem hx)) hin hin'
  · -- the receiver
    obtain ⟨r, hr, hq⟩ := hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
    have hx' : x ∈ buildTables ++ blockLanesTables ++ runRodata ++ ProverAsm.Statement.Keccak.linearTables ++
        tableFillTables ++ keccakPaddingTables ++
        ProverAsm.Statement.Keccak.keccakFTables := by
      exact self_tables hx
    have hr : ((Kraken.label! x.1).toBitVec, x.2.length) ∈ vtableRegions buildVtables ++ tlsIndexRegions
        [addrOf inTaskTlsIndexLabel] ++ buildRod :=
      List.mem_append_right _ (rod_table hx')
    obtain ⟨h1, h2, h3, h4⟩ := JobByte.back h hS8 P hr hq (BarFix.mapped (h.tables x hx').2.1 hq)
    exact ⟨h1, not_ws h (fun i _ ↦ H.not_win (fun ho ↦ h2 (looseF_own ho)) i) h3 h4,
        gt_off h (.inr ⟨_, List.mem_append_right _ hr, hq⟩), .inr (.inr ⟨_, List.mem_append_right _ hr, hq⟩)⟩

end

end

#guard_axioms gb_usable
#guard_axioms reads_cls

end ProverAsm.Layout.X64.Build.S4
