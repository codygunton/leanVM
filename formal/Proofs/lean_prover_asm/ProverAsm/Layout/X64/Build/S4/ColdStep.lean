module

public import ProverAsm.Layout.X64.Build.S4.ColdPost
public import ProverAsm.Layout.X64.Build.S4.Run
public import ProverAsm.Layout.X64.Build.Disp.NewPool
public import ProverAsm.Layout.X64.Build.D1Cold
import ProverAsm.Contract.Prove.ImageAll
import ProverAsm.Contract.Prove.ImageHere
import ProverAsm.Heavy

/-!
# The build's six fills in a process with no pool (x86-64)

- `ColdIn.newStart`: the moved start, for the cuts (`NewStart`);
- `ColdIn.kept_fill`: a byte of the cuts' regions is after the fill as at its call, but for `POOL`, the return address
  and `filled`;
- `ColdIn.ret_made`: the state after the fill that set the pool up, at the cut `cFl t` from the moved start;
- `ColdIn.fill_step`: a fill, from a start with no pool: it returns with no pool still, or with one, or it stops;
- `ColdIn.fills`: the whole of S4, with two threads or more;
- `ColdIn.table_step`, `ColdIn.loop_tables`: the tables from `t` on. The `padding` functions' stops are in `Stp` (`PaddingS`), and the build's own code has no stop but its panics (`PanicOk`). After the fill that sets the pool up the rest is
  `loop_tables`, from the moved start.
-/

namespace ProverAsm.Layout.X64.Build.S4

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.Witness.Columns
open ProverAsm.Layout.TableFill (ColdFill PoolMade insert_get)
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3 ProverAsm.Layout.X64.Build.Disp
    ProverAsm.Layout.X64.Build.Back
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

set_option Elab.async false

public section

/-- The stops are the same for the arguments without the steps' lanes. -/
theorem stopOk_freed [Kraken.Labels] {Stp : MachineState → Prop} {a : BuildArgs} {i j : BitVec 64 → Prop}
    (h : StopOk Stp { a with inputs := i }) : StopOk Stp { a.freeLanes with inputs := j } :=
  ⟨h.fail, h.panic.imp_left fun f ↦ ⟨f.span, f.memLen, f.rows, f.len, f.height, f.heightLt, f.window, f.memory, f.ops⟩⟩

/-- `stopOk_freed` for the panics alone. -/
theorem panicOk_freed [Kraken.Labels] {Stp : MachineState → Prop} {a : BuildArgs} {i j : BitVec 64 → Prop}
    (h : PanicOk Stp { a with inputs := i }) : PanicOk Stp { a.freeLanes with inputs := j } :=
  ⟨h.panic.imp_left fun f ↦ ⟨f.span, f.memLen, f.rows, f.len, f.height, f.heightLt, f.window, f.memory, f.ops⟩⟩

theorem cFl_ro {t : Nat} (ht : t < 6) : 0 ∉ (cFl t).ro := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

theorem cFl_move {t : Nat} (ht : t < 6) : moveOk (cFl t) chgP = true := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel

theorem cFl_flat {t : Nat} (ht : t < 6) : ((cFl t).regs.all fun p ↦ decide ((cFl t).S.reg p.1 = some p.2) && flat p.2) =
    true :=
    by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel

variable [Host] {rt : Runtime} {S Sf Si : Nat} {σ0 σ σ1 σ' : RtState} {tb : BitVec 64} {off n cd t : Nat}
  {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs}
  {pool wp0 p wp : BitVec 64} {line0 : BitVec 64 × Nat} {m0 m me : MachineData} {Q : BitVec 64 × BitVec 64}
  {wins : Array Win} {bP : Bufs} {l : Nat → BitVec 64 × Nat} {ba : BufAddrs} {g : Nat → BitVec 64} {q : BitVec 64}
  {Pl : RtState → BitVec 64 × Nat → Nat → BitVec 64 → BitVec 64 → DataMem → Prop} {d' : DataMem} {lf : Leaf}
  {st s st1 : MachineState}

section
variable (C : ColdIn rt S σ0 tb off prog img steps a n pool wp0 line0 m0)
  (V : Restart rt S Si σ0 tb off prog img steps a n line0 m0 (lineBlock line0 :: freed1 a) (l 0) σ1 σ' m me p wp d')
include C V

theorem ColdIn.startG_same : startG (tb + addrOf inTaskDtpoffLabel) { m0 with dmem := d' } =
    startG (tb + addrOf inTaskDtpoffLabel) m0 :=
  startG_moved C.start.freeLanes V.ok C.reads V.before V.moved

theorem ColdIn.kept_regions : keptRegions (tb + addrOf inTaskDtpoffLabel) { m0 with dmem := d' } =
    keptRegions (tb + addrOf inTaskDtpoffLabel) m0 := by
  unfold keptRegions
  rw [← c0_regions, C.startG_same V, c0_regions]

/-- **The moved start, for the cuts.** -/
theorem ColdIn.newStart : NewStart (weakRt rt σ'.tls σ'.thr) S
    (movedRt σ0 σ1 σ' (lineBlock line0 :: freed1 a) (lineBlock (l 0))) n p wp (tb + addrOf workerIdDtpoffLabel) tb
    (setUpScratches σ' off (l 0)) (onFoot a.freeLanes { m0 with dmem := d' }) cd m0 { m0 with dmem := d' } where
  two := V.two
  pre := V.start.buildPre
  startRegs := rfl
  startRet := congrFun (C.startG_same V) 16
  pub := C.pub_moved V
  base := fun _ _ hx ↦ pb_moved C.start.freeLanes V.ok C.reads V.before V.moved hx
  sep := fun _ hx h12 _ hq ↦ pool_sep C.start.freeLanes V.ok C.reads hx h12 hq

end

section
variable (C : ColdIn rt S σ0 tb off prog img steps a n pool wp0 line0 m0) (hSf : Sf + 8 ≤ S) (ht : t < 6)
  (A : AtFill (some n) Q rt S σ0 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line0) (onFoot a m0)
      cd
    tb m0 t wins bP l ba σ g lf st s)
  (M : PoolMade (callOf (some n) rt Sf σ 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) tb (coldScratch tb off line0)
    (onFoot a m0) m0 (winsB (onFoot a m0) wins) t l g s.data) n Si Pl σ1 σ' p wp m me)
  (V : Restart rt S Si σ0 tb off prog img steps a n line0 m0 (lineBlock line0 :: freed1 a) (l 0) σ1 σ' m me p wp d')
  (hQ : TableFill.FillPost ((callOf (some n) rt Sf σ 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) tb
    (coldScratch tb off line0) (onFoot a m0) m0 (winsB (onFoot a m0) wins) t l g s.data).warm n σ' p wp
    ((callOf (some n) rt Sf σ 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) tb
    (coldScratch tb off line0) (onFoot a m0) m0 (winsB (onFoot a m0) wins) t l g s.data).offTask me)) st1.data)
include C hSf ht A M V hQ

omit ht in
/-- **A byte of the cuts' regions** is after the fill as at its call, but for `POOL`, the return address and `filled`.
-/
theorem ColdIn.kept_fill (hq : InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q)
    (hp : ¬ InRange (addrOf poolLabel) 12 q) (hl : ¬ InRange (Fragment.fragBase m0) 8 q)
    (hs : ¬ InRange (Fragment.fragBase m0 + BitVec.ofNat 64 1448) 8 q) : st1.data.dmem.get? q = s.data.dmem.get? q := by
  have h := C.start.buildPre
  have hS8 := C.start.eight
  have hN := V.start.buildPre
  have G := A.regs
  have H := A.sg
  have hnl := keep_loose h hS8 hq
  have P1 := (C.past M V (e := (callOf (some n) rt Sf σ 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) tb
    (coldScratch tb off line0) (onFoot a m0) m0 (winsB (onFoot a m0) wins) t l g s.data).offTask me) rfl).regs
    (d := { s.data with dmem := me.dmem.insert (tb + addrOf inTaskDtpoffLabel) 0 }) rfl
  have e1448 : ProverAsm.Statement.Commit.off (reg s.data .rsi) 96 = Fragment.fragBase m0 + BitVec.ofNat 64 1448 := by
    rw [G.rsi, ctxP, ProverAsm.Statement.Commit.off, add_ofNat_add]
  have win : ¬ InRegions (fa4 (onFoot a m0) (winsB (onFoot a m0) wins) t m0 g s.data.dmem).regions q := fun hw ↦ by
    obtain ⟨i, hw⟩ := region_win H hw
    obtain ⟨x, hx, hin⟩ := H.win hw
    exact hnl (looseF_own (H.byte (blocks_mem (g := g) hx) hin).2.1)
  obtain ⟨σ2, l2, ⟨-, -, -, hs2⟩, -⟩ := id hQ
  refine (hs2 q fun hx ↦ ?_).trans ?_
  · rcases hx with ⟨hx, -⟩ | hx | hx
    · exact kept_disp hN hSf P1 G.rsp (by rw [C.kept_regions V]; exact hq) hx
    · exact win hx
    · exact hs (e1448 ▸ hx)
  show (me.dmem.insert (tb + addrOf inTaskDtpoffLabel) 0).get? q = _
  by_cases hit : q = tb + addrOf inTaskDtpoffLabel
  · subst hit
    rw [insert_get.1]
    have := byte_of_word G.task (show (0#64).toNat = 0 from rfl) (i := 0) (by decide)
    rw [BitVec.add_zero] at this
    exact this.symm
  rw [insert_get.2 q hit]
  -- the setup, then the fill up to the setup
  obtain ⟨ho, hm, hst⟩ := keep_off h hS8 hq
  have hg := kept_gone C.start.freeLanes V.ok hq
  have hstk : ¬ scratchRet s.data Sf q := fun hx ↦ by
    have h1 := h.rtPre.1.1
    have h8 := h.frame.1
    have hfb := Fragment.fragBase_toNat (m := m0) h8
    have h2 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
    unfold scratchRet at hx
    rw [G.rsp] at hx
    have e1 : (Fragment.fragBase m0 - BitVec.ofNat 64 Sf).toNat = (Fragment.fragBase m0).toNat - Sf :=
      Fragment.sub_toNat (by omega)
    rw [Sym.inRange_iff (by rw [e1]; omega), e1] at hx
    rw [Sym.inRange_iff (by omega)] at hl
    refine hst ?_
    rw [Sym.inRange_iff (by rw [Fragment.sub_toNat h1]; omega), Fragment.sub_toNat h1]
    omega
  refine (V.up.kept.same q (V.before.kept q ho hg hm) (fun hx ↦ not_loose hm ho hg (V.before.own q hx))
    (fun hx ↦ hstk (M.sub q hx)) (kept_unwritten C.start.freeLanes V.ok C.reads hq hp)).trans (M.now.out q fun hx ↦
    ?_)
  have hd := kept_disp h hSf H.past G.rsp hq
  rcases hx with hx | hx | hx | ⟨r, hr, hx⟩
  · exact hd (.inl hx)
  · exact absurd hx.1 (show ¬ 2 ≤ 1 by decide)
  · rcases hx with hx | hx | ⟨i, hi, hx⟩
    · exact hd (.inr (.inl hx))
    · exact hd (.inr (.inr (.inl hx)))
    · exact hd (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hx⟩)))))
  · rcases List.mem_append.1 hr with hr | hr
    · exact win ⟨r, hr, hx⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hs (e1448 ▸ hx)
      · exact hit (BarFix.one hx)

/-- **After the fill that set the pool up**, at the cut `cFl t` from the moved start. -/
theorem ColdIn.ret_made {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtT cd m0 (cPd t) P g st)
    (hmem : 0 < a.mem.len) (hpc2 : st1.pc = Host.addrOf (cd + 2113)) (hsp2 : rspOf st1.data = rspOf s.data + 8#64) :
    ∃ g', AtT cd { m0 with dmem := d' } (cFl t) (PS4 none Q rt S
      (movedRt σ0 σ1 σ' (lineBlock line0 :: freed1 a) (lineBlock (l 0))) n p wp (tb + addrOf workerIdDtpoffLabel)
      (setUpScratches σ' off (l 0)) (onFoot a.freeLanes { m0 with dmem := d' }) cd tb { m0 with dmem := d' } (t + 1) []
      (DoneS (movedRt σ0 σ1 σ' (lineBlock line0 :: freed1 a) (lineBlock (l 0))) n (setUpScratches σ' off (l 0))
        { m0 with dmem := d' } t [])) g' st1 := by
  have h := C.start.buildPre
  have hS8 := C.start.eight
  have hN := V.start.buildPre
  have G := A.regs
  have H := A.sg
  have hreg0 := Fragment.region0 (size := 2888) hA rfl st.data
  have h8 := h.frame.1
  have hfb := Fragment.fragBase_toNat (m := m0) h8
  have hnwF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  obtain ⟨σ2, l2, ⟨-, ⟨hsv, -⟩, hdf2, -⟩, -, -, -, -, hfld, -⟩ := id hQ
  have e1448 : ProverAsm.Statement.Commit.off (reg s.data .rsi) 96 = Fragment.fragBase m0 + BitVec.ofNat 64 1448 := by
    rw [G.rsi, ctxP, ProverAsm.Statement.Commit.off, add_ofNat_add]
  have hfld : UsizeAt st1.data.dmem (Fragment.fragBase m0 + BitVec.ofNat 64 1448) (kindOf t).nCommittedColumns := by
    rw [← e1448]; exact hfld
  -- the memory after the fill, with `POOL` and the return address as at the call
  let Z : BitVec 64 → Prop := fun q ↦ InRange (addrOf poolLabel) 12 q ∨ InRange (Fragment.fragBase m0) 8 q
  obtain ⟨D, hDZ, hDn⟩ : ∃ D : DataMem, (∀ q, Z q → D.get? q = s.data.dmem.get? q) ∧
      ∀ q, ¬ Z q → D.get? q = st1.data.dmem.get? q := by
    classical
    obtain ⟨D, hD⟩ := ProverAsm.Runtime.exists_mem fun q ↦ if Z q then s.data.dmem.get? q else st1.data.dmem.get? q
    exact ⟨D, fun q hq ↦ (hD q).trans (ite_eq_left hq), fun q hq ↦ (hD q).trans (ite_eq_right hq)⟩
  have zk : ∀ {q}, Z q → InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q := fun {q} hq ↦ by
    rcases hq with hq | hq
    · exact ⟨(addrOf poolLabel, 12), by simp [keptRegions, buildRegions, labR], hq⟩
    · exact ⟨(rspOf m0 - BitVec.ofNat 64 8, 2896), by simp [keptRegions, buildRegions], Nat.lt_of_lt_of_le hq
        (show 8 ≤ 2896 by decide)⟩
  have slotZ : ∀ i < 8, ¬ Z (Fragment.fragBase m0 + BitVec.ofNat 64 1448 + BitVec.ofNat 64 i) := fun i hi hq ↦ by
    rw [add_ofNat_add] at hq
    rcases hq with hq | hq
    · refine pool_sep C.start.freeLanes V.ok C.reads (x := (rspOf m0 - BitVec.ofNat 64 8, 2896))
        (by simp [keptRegions, buildRegions]) (show 2896 ≠ 12 by decide) ?_ hq
      exact inR _ (by omega)
    · rw [Sym.inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hq
      omega
  have hfldD : UsizeAt D (Fragment.fragBase m0 + BitVec.ofNat 64 1448) (kindOf t).nCommittedColumns :=
    ProverAsm.Bus.X64.UsizeAt.of_eq hfld fun i hi ↦ hDn _ (slotZ i hi)
  obtain ⟨he, h226⟩ := A.ghosts hA (d2 := { st1.data with dmem := D }) hfldD rfl
  generalize hg' : gC (σB (fillT t).e lf.S) [] [(0, 1448, 226)] ((cPd t).envAt cd g st.data)
    { st1.data with dmem := D } = g' at he h226
  have hdf : st1.data.df = s.data.df := hdf2.trans H.base.base.1.symm
  have P4 := C.sg_fill hSf ht H G M V A.row hQ hmem hdf he h226
  have blk : ∀ x ∈ [gbOf g, (g 98, 864), (g 99, 648), (g 173, 16 * nCols)], ∀ q, InRange x.1 x.2 q →
      st1.data.dmem.get? q = s.data.dmem.get? q ∧ ¬ Z q ∧ (s.data.dmem.get? q).isSome := fun x hx q hq ↦ by
    have hx' : x ∈ blocksE g ba bP := List.mem_append_left (ba.blocks bP) hx
    obtain ⟨-, b2, b3, -⟩ := H.byte hx' hq
    exact ⟨C.block_same hSf ht H G M V hQ hx' hq fun i _ ↦ H.head_win hx hq i,
      fun hz ↦ keep_loose h hS8 (zk hz) (looseF_own b2), b3⟩
  have k4 : ∀ {x}, x ∈ keptB g → x ∈ [gbOf g, (g 98, 864), (g 99, 648), (g 173, 16 * nCols)] := fun hx ↦ by
    simp only [keptB, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    tauto
  have hAr : AtT cd m0 (cFl t) (fun _ _ ↦ True) g' ⟨{ st1.data with dmem := D }, st1.pc⟩ := by
    rw [← hg']
    refine hA.ret (P' := fun _ _ ↦ True) (t := fillT t) (st2 := ⟨{ st1.data with dmem := D }, st1.pc⟩) A.hm A.ok hpc2
      hsp2 ⟨fun q ↦ D.get? q ≠ s.data.dmem.get? q, fun q hq ↦ Classical.not_not.1 hq, fun q hq hmq ↦ ?_, hsv,
      fun i b' n' hr j hj hW ↦ ?_, fresh2_none A.len, fun _ hq ↦ absurd hq List.not_mem_nil,
      fun _ hq ↦ absurd hq List.not_mem_nil, trivial⟩
    · show (D.get? q).isSome
      by_cases hd : D.get? q = s.data.dmem.get? q
      · rw [hd]; exact hmq
      · have hin : InLim ((cPd t).envAt cd g st.data) [(0, 1448, 1456)] q := Classical.byContradiction fun hx ↦
          hq ⟨hd, hx⟩
        obtain ⟨c, hc, b, z, hr, h1, h2⟩ := hin
        obtain rfl := List.mem_singleton.1 hc
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hreg0.symm.trans hr))
        have hin : InRange (Fragment.fragBase m0 + BitVec.ofNat 64 1448) 8 q := by
          rw [Sym.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
          exact ⟨h1, h2⟩
        obtain ⟨i, hi, rfl⟩ := inRange_eq hin
        exact (ProverAsm.Bus.X64.wordAt_of_usizeAt hfldD).1 i hi
    · by_cases hz : Z (b' + BitVec.ofNat 64 j)
      · exact absurd (hDZ _ hz) hW
      by_cases hs : InRange (Fragment.fragBase m0 + BitVec.ofNat 64 1448) 8 (b' + BitVec.ofNat 64 j)
      · rw [Sym.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hs
        exact ⟨_, List.mem_singleton_self _, _, _, hreg0, hs.1, hs.2⟩
      refine absurd ((hDn _ hz).trans ?_) hW
      rcases reg_cls hA rfl rfl A.base hr hj with hx | ⟨x, hx, hin⟩
      · exact C.kept_fill hSf A M V hQ hx (fun hx ↦ hz (.inl hx)) (fun hx ↦ hz (.inr hx)) hs
      · exact (blk x (k4 hx) _ hin).1
  have hB : BaseK (threadsOf (some n) 1) cd (onFoot a m0) tb (tb + addrOf inTaskDtpoffLabel) m0 g'
      { st1.data with dmem := D } := H.base.keep (fun j hj ↦ he j (by omega)) hdf fun q hq ↦ by
    obtain ⟨b1, b2, -⟩ := blk (gbOf g) (by simp) q hq
    exact (hDn q b2).trans b1
  have hB' : BaseK (threadsOf (some n) 1) cd (onFoot a.freeLanes { m0 with dmem := d' }) tb
      (tb + addrOf inTaskDtpoffLabel) m0 g' { st1.data with dmem := D } :=
    ⟨⟨hB.base, hB.tls, hB.counts, hB.con0, hB.con1, hB.steps, hB.log, hB.qlen, hB.gpow, hB.mlog, hB.addrs⟩, hB.pub⟩
  obtain ⟨_, _, _, _, _, H2, _⟩ := id P4
  refine ⟨g', (C.newStart V).cut (x := st1) hAr rfl rfl rfl (cFl_ro ht) (cFl_move ht) hB' hpc2 (fun p hp ↦ ?_)
    (fun q hq h1 h2 ↦ ?_) (fun q hq ↦ ?_) (fun y hy q hq ↦ ?_) P4⟩
  · have := List.all_eq_true.1 (cFl_flat ht) p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1, this.2, rfl⟩
  · exact (hDn q fun hz ↦ hz.elim h1 h2).symm
  · have hq' : InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) { m0 with dmem := d' }) q := by
      rw [C.kept_regions V]; exact hq
    exact H2.past.kept q (fun hx ↦ keep_loose hN hS8 hq' (loose_mono H2.past.sub hx)) (keep_off hN hS8 hq').2.1
  · have hy' : y ∈ keptB g := by
      simp only [keptB, gbOf] at hy ⊢
      rwa [he 22 (by omega), he 26 (by omega), he 98 (by omega), he 99 (by omega), he 173 (by omega)] at hy
    obtain ⟨b1, b2, b3⟩ := blk y (k4 hy') q hq
    exact ⟨(hDn q b2).symm, by rw [b1]; exact b3⟩

end

/-! ## The loop -/

section
variable {Stp : MachineState → Prop} {Sr Sp : Nat} (hp : PlacedBut 2656 code cd)
  (C : ColdIn rt S σ0 tb off prog img steps a n pool wp0 line0 m0) (hst : PanicOk Stp (onFoot a m0)) (hSf : Sf + 8 ≤ S)
  (hτ : TausFit a.layout) (hmem : 0 < a.mem.len) {Gs : MachineState → Prop}
  (hcf : TableFill.ColdFillsSpecS rt Sf Si (tb + addrOf workerIdDtpoffLabel) tb off Pl Gs)
  (hPl : ∀ σ' line T p wp d, Pl σ' line T p wp d →
    PoolPlaced σ' T p wp (tb + addrOf workerIdDtpoffLabel) (setUpScratches σ' off line) d)
include hp C hst hSf hτ hmem hcf hPl

/-- **`fill` with no pool** (2076 to 2113). The KECCAK fill, table 5, always dispatches, so with two threads it sets the
pool up. -/
theorem ColdIn.fill_step (ht : t < 6)
    (hA : AtT cd m0 (cPd t) (PS4 (some n) Q rt S σ0 1 pool wp0 (tb + addrOf workerIdDtpoffLabel)
      (coldScratch tb off line0) (onFoot a m0) cd tb m0 t (freed1 a)
      (RowS σ0 1 (coldScratch tb off line0) m0 t (freed1 a))) g st) :
    Eventually (step1 Host.exe) (fun s ↦ ((n < 2 ∨ t ≠ 5) ∧ ∃ g', AtT cd m0 (cFl t) (PS4 (some n) Q rt S σ0 1 pool wp0
        (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line0) (onFoot a m0) cd tb m0 (t + 1) (freed1 a)
        (DoneS σ0 1 (coldScratch tb off line0) m0 t (freed1 a))) g' s) ∨
      (∃ line, MovedAt S σ0 (lineBlock line0 :: freed1 a) tb off prog img steps a.freeLanes n line m0 fun σn p wp sc
          m1 ↦ ∃ g', AtT cd m1 (cFl t)
        (PS4 none Q rt S σn n p wp (tb + addrOf workerIdDtpoffLabel) sc (onFoot a.freeLanes m1) cd tb m1 (t + 1) []
          (DoneS σn n sc m1 t [])) g' s) ∨ Stp s ∨ Gs s) st := by
  have h := C.start.buildPre
  obtain ⟨v, hv, hf⟩ := tableKinds_at ht
  refine fill_walk hp h hτ C.start.eight ht hA fun wins bP l ba σ lf s A ↦ ?_
  have hsp : ∀ m, TableFill.Entry ⟨rt, Sf, σ, 1, pool, wp0, tb + addrOf workerIdDtpoffLabel, tb,
      { coldScratch tb off line0 with lines := l }, kindOf t,
      fa4 (onFoot a m0) (winsB (onFoot a m0) wins) t m0 g s.data.dmem, m, some n⟩ ∧
      ColdFill ⟨rt, Sf, σ, 1, pool, wp0, tb + addrOf workerIdDtpoffLabel, tb,
      { coldScratch tb off line0 with lines := l }, kindOf t,
      fa4 (onFoot a m0) (winsB (onFoot a m0) wins) t m0 g s.data.dmem, m, some n⟩ n → _ := fun m hm ↦
    hcf v (kindOf t) hv σ 1 pool wp0 { coldScratch tb off line0 with lines := l }
      (fa4 (onFoot a m0) (winsB (onFoot a m0) wins) t m0 g s.data.dmem) n Stp rfl ⟨hst.panic.imp_left (·.ops)⟩ m hm.1
          hm.2
  rw [← hf (·.fill)] at hsp
  refine call_leafS (Stp := fun s ↦ Stp s ∨ Gs s) A.pc hsp
    ⟨fill_entry h hSf ht A.sg A.row A.regs, C.fill hSf ht A.sg A.regs A.row⟩ (fun st2 h1 h2 hQ ↦ .done _ ?_)
    fun _ h ↦ .done _ (.inr (.inr h))
  rcases hQ with ⟨hr, hQ⟩ | ⟨σ1, σ', p, wp, m, me, M, hQ⟩
  · refine .inl ⟨hr.imp_right fun hle h5 ↦ ?_, A.ret h hSf ht hA h1 h2 hQ⟩
    subst h5
    have hle : stepsOf (onFoot a m0) ≤ 32 := hle
    have := A.sg.steps_ge
    omega
  · obtain ⟨d', V⟩ := C.restart hSf ht A.sg A.regs M hPl
    exact .inr (.inl ⟨l 0, _, movedRt σ0 σ1 σ' (lineBlock line0 :: freed1 a) (lineBlock (l 0)), p, wp, setUpScratches σ'
        off (l 0), { m0 with dmem := d' }, rfl, rfl,
      congrFun (C.startG_same V) 16, V.keeps, V.start, C.ret_made hSf ht A M V hQ hA hmem h1 h2⟩)

end

section
variable {Stp : MachineState → Prop} {Sr Sp : Nat} (hp : PlacedBut 2656 code cd)
  (C : ColdIn rt S σ0 tb off prog img steps a n pool wp0 line0 m0) (hst : PanicOk Stp (onFoot a m0)) (hSf : Sf + 8 ≤ S)
  (hτ : TausFit a.layout) (hSr : Sr + 8 ≤ S) (hfree : FreeSpec rt Sr) (hnc : NCommittedSpec) (hSp : Sp + 8 ≤ S)
  (hpad : PaddingS Stp rt Sp)

include hp hst hSf hτ hSr hfree hnc hSp hpad in
/-- **The tables after a table's end, from a moved start**: to 2126, or a stop. -/
theorem moved_tables (hfs : TableFill.FillsSpecS rt Sf (tb + addrOf workerIdDtpoffLabel) tb off) {rt₀ : Runtime}
    {σn : RtState} {line : BitVec 64 × Nat} {m1 : MachineData} (ht : t ≤ 5)
    (W : WarmStart rt₀ S σn tb off prog img steps a.freeLanes n p wp (setUpScratches σn off line) m1)
    (hx : NextS none Q rt S σn n p wp (tb + addrOf workerIdDtpoffLabel) (setUpScratches σn off line)
      (onFoot a.freeLanes m1) cd tb m1 t [] s) :
    Eventually (step1 Host.exe) (fun s ↦ (∃ g', AtT cd m1 c2126 (PS4 none Q rt S σn n p wp
      (tb + addrOf workerIdDtpoffLabel) (setUpScratches σn off line) (onFoot a.freeLanes m1) cd tb m1 6 [] noS) g' s) ∨
      Stp s) s := by
  rcases hx with ⟨h5, g', hA⟩ | ⟨h5, hx⟩
  · exact loop_tablesP hp W.buildPre (panicOk_freed hst) hSr hSf hfree hnc hSp hpad hτ (hfs.on _) (4 - t) (t + 1) g' s (by
      omega)
      hA
  · subst h5
    exact .done _ (.inl hx)

variable (hmem : 0 < a.mem.len) {Gs : MachineState → Prop}
  (hcf : TableFill.ColdFillsSpecS rt Sf Si (tb + addrOf workerIdDtpoffLabel) tb off Pl Gs)
  (hPl : ∀ σ' line T p wp d, Pl σ' line T p wp d →
    PoolPlaced σ' T p wp (tb + addrOf workerIdDtpoffLabel) (setUpScratches σ' off line) d)
include hp C hst hSf hτ hSr hfree hnc hSp hpad hmem hcf hPl

/-- **A table, from a start with no pool**: to its end with no pool still, or from a moved start, or a stop. -/
theorem ColdIn.table_step (ht : t < 6)
    (hA : AtT cd m0 (cH t) (PS4 (some n) Q rt S σ0 1 pool wp0 (tb + addrOf workerIdDtpoffLabel)
      (coldScratch tb off line0) (onFoot a m0) cd tb m0 t (freed1 a) (HeadS m0)) g st) :
    Eventually (step1 Host.exe) (fun s ↦ ((n < 2 ∨ t ≠ 5) ∧ NextS (some n) Q rt S σ0 1 pool wp0
        (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line0) (onFoot a m0) cd tb m0 t (freed1 a) s) ∨
      (∃ line, MovedAt S σ0 (lineBlock line0 :: freed1 a) tb off prog img steps a.freeLanes n line m0 fun σn p wp sc
          m1 ↦
        NextS none Q rt S σn n p wp (tb + addrOf workerIdDtpoffLabel) sc (onFoot a.freeLanes m1) cd tb m1 t [] s) ∨
      Stp s ∨ Gs s) st := by
  have h := C.start.buildPre
  refine (count_step hp h C.start.eight hnc ht hA).bind fun _ ⟨_, hA⟩ ↦
    (pad_stepS hp h hSp hpad ht hA).bind fun _ hx ↦ hx.elim (fun ⟨_, hA⟩ ↦
      (C.fill_step hp hst hSf hτ hmem hcf hPl ht hA).bind fun s hx ↦ ?_) fun hx ↦ .done _ (.inr (.inr (.inl hx)))
  rcases hx with ⟨hn, _, hA⟩ | ⟨line, rt₀, σn, p, wp, sc, m1, e1, e2, e3, K, W, _, hA⟩ | hx
  · exact (done_step hp h hSr hfree ht hA).mono fun _ hx ↦ .inl ⟨hn, hx⟩
  · exact (done_step hp W.buildPre hSr hfree ht hA).mono fun _ hx ↦
      .inr (.inl ⟨line, rt₀, σn, p, wp, sc, m1, e1, e2, e3, K, W, hx⟩)
  · exact .done _ (.inr (.inr hx))

/-- **The tables from `t` on, from a start with no pool**: to 2126 from a moved start, or a stop; with one thread also
with no pool still. -/
theorem ColdIn.loop_tables (hfs : TableFill.FillsSpecS rt Sf (tb + addrOf workerIdDtpoffLabel) tb off) :
    ∀ k t g st, t + k = 5 →
    AtT cd m0 (cH t) (PS4 (some n) Q rt S σ0 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line0)
      (onFoot a m0) cd tb m0 t (freed1 a) (HeadS m0)) g st →
    Eventually (step1 Host.exe) (fun s ↦ (n < 2 ∧ ∃ g', AtT cd m0 c2126 (PS4 (some n) Q rt S σ0 1 pool wp0
        (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line0) (onFoot a m0) cd tb m0 6 (freed1 a) noS) g' s) ∨
      (∃ line, MovedAt S σ0 (lineBlock line0 :: freed1 a) tb off prog img steps a.freeLanes n line m0 fun σn p wp sc
          m1 ↦ ∃ g', AtT cd m1 c2126
        (PS4 none Q rt S σn n p wp (tb + addrOf workerIdDtpoffLabel) sc (onFoot a.freeLanes m1) cd tb m1 6 [] noS) g'
        s) ∨ Stp s ∨ Gs s) st := by
  intro k
  induction k with
  | zero =>
    intro t g st hk hA
    refine (C.table_step hp hst hSf hτ hSr hfree hnc hSp hpad hmem hcf hPl (by omega) hA).bind fun s hx ↦ ?_
    rcases hx with ⟨hn, ⟨h5, -⟩ | ⟨h5, hx⟩⟩ | ⟨line, rt₀, σn, p, wp, sc, m1, rfl, e2, e3, K, W, hx⟩ | hx
    · omega
    · subst h5; exact .done _ (.inl ⟨hn.resolve_right fun h ↦ h rfl, hx⟩)
    · exact (moved_tables hp hst hSf hτ hSr hfree hnc hSp hpad hfs (by omega) W hx).mono fun _ hx ↦ hx.elim
        (fun hx ↦ .inr (.inl ⟨line, rt₀, σn, p, wp, _, m1, rfl, e2, e3, K, W, hx⟩)) fun hx ↦ .inr (.inr (.inl hx))
    · exact .done _ (.inr (.inr hx))
  | succ k ih =>
    intro t g st hk hA
    refine (C.table_step hp hst hSf hτ hSr hfree hnc hSp hpad hmem hcf hPl (by omega) hA).bind fun s hx ↦ ?_
    rcases hx with ⟨-, ⟨-, g', hx⟩ | ⟨h5, -⟩⟩ | ⟨line, rt₀, σn, p, wp, sc, m1, rfl, e2, e3, K, W, hx⟩ | hx
    · exact ih (t + 1) g' s (by omega) hx
    · omega
    · exact (moved_tables hp hst hSf hτ hSr hfree hnc hSp hpad hfs (by omega) W hx).mono fun _ hx ↦ hx.elim
        (fun hx ↦ .inr (.inl ⟨line, rt₀, σn, p, wp, _, m1, rfl, e2, e3, K, W, hx⟩)) fun hx ↦ .inr (.inr (.inl hx))
    · exact .done _ (.inr (.inr hx))

/-- **The tables' fills in a process with no pool and two threads or more** (2009 to 2126): the back part's facts from a
moved start, or a stop. -/
theorem ColdIn.fills (hfs : TableFill.FillsSpecS rt Sf (tb + addrOf workerIdDtpoffLabel) tb off) (h2 : 2 ≤ n)
    (hL : a.LanesHeld)
    (hx : At2009 (some n) Stp Q rt S σ0 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line0)
      (onFoot a m0) cd tb m0 st) :
    Eventually (step1 Host.exe) (fun s ↦ (∃ line, MovedAt S σ0 (lineBlock line0 :: freed1 a) tb off prog img steps
        a.freeLanes n line m0
      fun σn p wp sc m1 ↦ ∃ g', AtT cd m1 c2126 (BackF Q rt S σn n p wp (tb + addrOf workerIdDtpoffLabel) sc
        (onFoot a.freeLanes m1) cd tb m1 (fun _ b ↦ b) []) g' s) ∨ Stp s ∨ Gs s) st := by
  have h := C.start.buildPre
  have hS8 := C.start.eight
  rcases start_at h hL hS8 hmem hx with hx | ⟨g, hA⟩
  · exact .done _ (.inr (.inl hx))
  refine (start_step hp h hSr hfree hA).bind fun s ⟨g, hA⟩ ↦ ?_
  refine (f1_step hp h hL hSr hfree hA).bind fun s ⟨g, hA⟩ ↦ ?_
  refine (f2_step hp h hS8 hA).bind fun s ⟨g, hA⟩ ↦ ?_
  refine (C.loop_tables hp hst hSf hτ hSr hfree hnc hSp hpad hmem hcf hPl hfs 5 0 g s rfl hA).mono fun s hx ↦ ?_
  rcases hx with ⟨hn, -⟩ | ⟨line, rt₀, σn, p, wp, sc, m1, e1, e2, e3, K, W, g', hA⟩ | hx
  · omega
  · exact .inl ⟨line, rt₀, σn, p, wp, sc, m1, e1, e2, e3, K, W, g', back_of hA⟩
  · exact .inr hx

end

end

#guard_axioms ColdIn.ret_made
#guard_axioms ColdIn.fill_step
#guard_axioms ColdIn.loop_tables
#guard_axioms ColdIn.fills

end ProverAsm.Layout.X64.Build.S4
