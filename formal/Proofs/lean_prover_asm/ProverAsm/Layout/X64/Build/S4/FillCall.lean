module

public import ProverAsm.Layout.X64.Build.S4.Entry
public import ProverAsm.Layout.X64.Build.S2Kit
public import ProverAsm.Layout.X64.Build.Stops
public import ProverAsm.Layout.X64.Build.S2ACuts
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import NativeRustcProverX64.Transcript.Proof.Common
public import ProverAsm.Layout.X64.Build.WalkFast

/-!
# The tables' fills (S4): the call of a fill (2076 to 2113)

- `taus_g`, `prog_len`: the tables' heights (ghosts 44 to 49) and the program's length (ghost 21), the start's words.
- `regs_of`: a leaf at the call that passes `fillOk` has `FillRegs`.
- `sg_core`: the witness after a fill, for any runtime state that keeps its blocks live.
- `sg_fill`: the state after a fill.
- `fill_walk`, `AtFill`: the state at the fill's call.
- `AtFill.ret`: the state after it.
- `fill_step`: from after `padding` to after `fill`, or a stop.
-/

namespace ProverAsm.Layout.X64.Build.S4

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open LeanVM.Parameters LeanVM.Protocol.Verifier
open ProverAsm.Model.Witness.Columns
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3 ProverAsm.Layout.X64.Build.Disp
    ProverAsm.Layout.X64.Build.Back

set_option Elab.async false

@[expose] public section

/-- After a fill: ghost 221 is the program's buffer, `filled` (226) the column count (222); the padding row's block is
S4's own. -/
abbrev DoneS [Kraken.Labels] (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (t : Nat)
    (fr : List (BitVec 64 × Nat)) :
    (Nat → BitVec 64 × Nat) → BufAddrs → Bufs → RtState → (Nat → BitVec 64) → MachineData → Prop :=
  fun l ba bP σ g _ ↦ g 221 = progB m0 ∧ g 226 = g 222 ∧ OwnB σ0 T sc m0 fr l ba bP σ g (g 224, rowBytes t)

/-- Table `t`'s fill as a call of the walk: `filled` is ghost 226, and only its slot changes in the cut's regions. -/
abbrev fillT (t : Nat) : Tgt :=
  { e := { B := cFl t, call := some (methodOf t (·.fill)), resM := [(0, 1448, 226)], clim := [(0, 1448, 1456)] } }

/-- **The state `s` at the call of table `t`'s fill**, from the cut `cPd t` at `st`, by the leaf `lf` of its walk. -/
structure AtFill [Host] (cold : Option Nat) (Q : BitVec 64 × BitVec 64) (rt : Runtime) (S : Nat) (σ0 : RtState)
    (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches) (a : BuildArgs) (cd : Nat) (tb : BitVec 64) (m0 : MachineData) (t : Nat)
    (wins : Array Win) (bP : Bufs) (l : Nat → BitVec 64 × Nat) (ba : BufAddrs) (σ : RtState) (g : Nat → BitVec 64)
    (lf : Leaf) (st s : MachineState) : Prop where
  sg : SG cold Q rt S σ0 T pool wp cell sc a cd tb m0 t (freed1 a) wins bP l ba σ g s.data
  row : RowS σ0 T sc m0 t (freed1 a) l ba bP σ g s.data
  regs : FillRegs tb a m0 (winsB a wins) t g s.data
  base : BaseK (threadsOf cold T) cd a tb (tb + addrOf inTaskDtpoffLabel) m0 g st.data
  hm : Match ((cPd t).envAt cd g st.data) lf.S s.data
  ok : callT (cPd t) limF (fillT t) lf.S = true
  pc : Stop.Ok ((cPd t).envAt cd g st.data) cd s (.call (methodOf t (·.fill)) 2113)
  len : (cFl t).rs.length ≤ pB (σB (fillT t).e lf.S) (exOf (fillT t).e.res (fillT t).e.resM) (cPd t) (cFl t)
  old : ∀ q ∈ σB (fillT t).e lf.S, 227 ≤ q.1

end

public section

variable {Stp : MachineState → Prop}

theorem shl_one : ∀ s < 64, BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 s) = BitVec.ofNat 64 (2 ^ s) :=
    by decide +kernel

theorem shl_fifty : ∀ s < 64, BinOp.apply .shl .W64 (BitVec.ofNat 64 50) (BitVec.ofNat 64 s) = BitVec.ofNat 64
    (50 * 2 ^ s) := by decide +kernel

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S Sf : Nat} {σ0 σ σ2 : RtState} {T : Nat}
    {cold : Option Nat}
    {pool wp cell tb it : BitVec 64}
    {sc : Scratches} {a : BuildArgs} {cd t : Nat}
  {m0 d d2 : MachineData} {l : Nat → BitVec 64 × Nat} {wins : Array Win} {bP : Bufs} {ba : BufAddrs}
      {fr : List (BitVec 64 × Nat)}
  {g g' : Nat → BitVec 64} {st st1 : MachineState} {q : BitVec 64}

/-- **Table `t`'s log-height** (ghost `44 + t`), the start's word. -/
theorem taus_g (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hB : PB cd it m0 g d)
    (ht : t < 6) :
    g (44 + t) = BitVec.ofNat 64 (a.layout.taus.toList.getD t 0) := by
  obtain ⟨-, -, -, -, hσ, -⟩ := hB
  have hb : (c0.envAt cd (startG it m0) m0).base 0 = rspOf m0 - BitVec.ofNat 64 8 := by
    show ((c0.regions (startG it m0))[0]?.map (·.1)).getD 0 = _
    rw [c0_regions]
    rfl
  have ha : ∀ o, (c0.envAt cd (startG it m0) m0).base 0 + BitVec.ofNat 64 (2440 + o) = off (proveBuildLoc.layout m0)
      o := fun o ↦ by
    rw [hb, Fragment.fragBase_add m0 (by omega), show 2440 + o - 8 = 2432 + o by omega, BitVec.ofNat_add,
        ← BitVec.add_assoc]
    rfl
  have hoff : off (off (proveBuildLoc.layout m0) 112) (8 * t) = off (proveBuildLoc.layout m0) (112 + 8 * t) := by
    unfold off
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, htau, -⟩ := h.args
  have hs : sv ProverAsm.Layout.X64.Build.σ0 (44 + t) = .load 0 (2440 + (112 + 8 * t)) 8 := by
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [hσ (44 + t) (by omega) (by omega), hs]
  refine (NativeRustcProverX64.Transcript.load_word (w := (a.layout.taus[t]).toUInt64) ?_).trans ?_
  · rw [ha, ← hoff]
    exact (htau t ht).2
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using ht), Option.getD_some,
      Vector.getElem_toList]
    rfl

/-- **The program's length** (ghost 21), the start's word. -/
theorem prog_len (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hB : PB cd it m0 g d) :
    (g 21).toNat = a.prog.size := by
  obtain ⟨-, -, -, -, hσ, -⟩ := hB
  obtain ⟨-, ⟨pb, ⟨cap, -, -, p3, -⟩, -⟩, -⟩ := h.args
  have hin : frameWord m0 112 = wordOf m0.dmem (off (reg m0 .r12) 16) 8 := h.2.2.2.2.2.1
  rw [hσ 21 (.inl rfl) (by omega), show sv ProverAsm.Layout.X64.Build.σ0 21 = .var 21 from rfl]
  show (word m0.dmem (frameAt m0 112)).toNat = _
  have h1 : wordOf m0.dmem (frameAt m0 112) 8 = a.prog.size := hin.trans (ProverAsm.Bus.X64.wordAt_of_usizeAt p3).2
  have h2 : WordAt m0.dmem (frameAt m0 112) 8 a.prog.size := by
    refine ⟨fun i hi ↦ ?_, h1⟩
    rw [frameAt, off, add_ofNat_add]
    exact h.frame.2.2.1 _ (by omega)
  rw [ProverAsm.Bus.X64.word_of_usizeAt (ProverAsm.Bus.X64.usizeAt_of_wordAt h2 p3.1), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt p3.1]

/-- **A leaf at the call of table `t`'s fill** that passes `fillOk`: its arguments, the `FillCtx`, `IN_TASK`. -/
theorem regs_of (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hτ : TausFit a.layout) (ht : t < 6) {P : (Nat → BitVec 64) →
    MachineData → Prop}
    (hA : AtT cd m0 (cPd t) P g st) (H : SG cold Q rt S σ0 T pool wp cell sc a cd tb m0 t fr wins bP l ba σ g st.data)
    (h223 : g 223 = BitVec.ofNat 64 (kindOf t).padding.size) (h225 : g 225 = BitVec.ofNat 64 (kindOf t).padding.size)
    {lf : Leaf}
    (hm : Match ((cPd t).envAt cd g st.data) lf.S st1.data) (hrsp : lf.S.reg .rsp = some (.ptr 0 0))
    (hrdi : reg st1.data .rdi = (tableData.getD t (.lit 0)).eval ((cPd t).envAt cd g st.data))
    (hok : fillOk t lf = true) :
    FillRegs tb a m0 (winsB a wins) t g st1.data := by
  have hB := H.base.base
  simp only [fillOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hsi, hcx⟩, hdx⟩, hw⟩, hi⟩ := hok
  have hb0 : ((cPd t).envAt cd g st.data).base 0 = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.base0 hA rfl _
  have hreg0 : ((cPd t).envAt cd g st.data).regions[0]? = some (Fragment.fragBase m0, 2896) :=
      Fragment.region0 (size := 2888) hA rfl st.data
  have hb1 : ((cPd t).envAt cd g st.data).base 1 = proveBuildLoc.exec m0 := hB.2.1
  have hreg4 : ((cPd t).envAt cd g st.data).regions[4]? = some (tb + addrOf inTaskDtpoffLabel, 1) := by
    show some (g 56, 1) = _
    rw [hB.2.2.2.1]
  have hsz : (keccakInputsOf a.blocks (stepsOf a)).size = 50 * stepsOf a := Array.size_ofFn
  have hsteps : stepsOf a = 2 ^ a.stackLayout.taus.getD opKeccak 0 := rfl
  have hlt : 50 * stepsOf a < 2 ^ 64 := by
    have h1 := H.link.states
    have h2 := (H.link.fits 5)
    obtain ⟨b0, h3, -⟩ := H.link.ex
    have h4 := (split_win h3 5).2
    rw [show (bufs0 (g 94).toNat (stepsOf a)).q.size = (g 94).toNat from Array.size_replicate ..] at h4
    have h5 := (g 94).isLt
    have h6 : qkeccakSlots * stepsOf a = 50 * stepsOf a := rfl
    omega
  have hlog : ∀ {s : Nat}, 2 ^ s < 2 ^ 64 → s < 64 := fun hs ↦ (Nat.pow_lt_pow_iff_right (by decide)).1 hs
  refine ⟨ProverAsm.Commit.X64.Keep.rsp_frag hA rfl hm hrsp, fun x hx ↦ ?_, ?_, ?_, hm.regs _ _ hcx, ?_, inTask_zero hm
      hreg4 (beq_iff_eq.2 hi)⟩
  · rw [hrdi]
    unfold selfTables at hx
    split at hx
    · rename_i h0
      subst h0
      rw [List.mem_singleton.1 hx]
      rfl
    · split at hx
      · rename_i h1
        subst h1
        rw [List.mem_singleton.1 hx]
        rfl
      · exact absurd hx List.not_mem_nil
  · refine (hm.regs _ _ hsi).trans ?_
    show ((cPd t).envAt cd g st.data).base 0 + BitVec.ofInt 64 1352 = _
    rw [hb0]
    rfl
  · refine (hm.regs _ _ hdx).trans ?_
    show g 173 + BitVec.ofInt 64 _ = _
    rw [off, ← BitVec.ofInt_natCast]
    congr 1
  · have hc := ctxWords4 (t := t) (fa := fa4 a (winsB a wins) t m0 g st1.data.dmem) hm hreg0 hw h223 h225 ?_ ?_ ?_ ?_ ?_
    · have e1 : (Sym.ptr 1 56).eval ((cPd t).envAt cd g st.data) = off (proveBuildLoc.exec m0) 56 := by
        show ((cPd t).envAt cd g st.data).base 1 + _ = _
        rw [hb1]
        rfl
      have e2 : (Sym.ptr 1 0).eval ((cPd t).envAt cd g st.data) = proveBuildLoc.exec m0 := by
        show ((cPd t).envAt cd g st.data).base 1 + BitVec.ofInt 64 0 = _
        rw [hb1]
        exact BitVec.add_zero _
      rw [e1, e2] at hc
      exact hc
    · rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [kindOf, ProverAsm.Model.Witness.Tables.tables, ProverAsm.Model.Witness.Tables.TableKind.padding,
          ProverAsm.Model.Witness.Tables.TableKind.nCommittedColumns, ProverAsm.Model.Witness.Tables.keccakN]
      show keccakCnt + keccakCounts + 1 < 2 ^ 64
      decide
    · show (g 26).toNat = (gPowers a.run.span).size
      rw [span_eq h hB]
      exact Array.size_ofFn.symm
    · exact prog_len h hB
    · show (BinOp.apply .shl .W64 (BitVec.ofNat 64 50) (g 93)).toNat = (keccakInputsOf a.blocks (stepsOf a)).size
      rw [H.base.log, shl_fifty _ (hlog (by rw [← hsteps]; omega)), hsz, ← hsteps, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
          hlt]
    · show (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (g (44 + t))).toNat = 2 ^ a.layout.taus.toList.getD t 0
      have hs := hτ t ht
      rw [taus_g h hB ht, shl_one _ hs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hs)]

/-! ## After the fill -/

/-- **The witness after table `t`'s fill**: the ghosts' facts and the buffers with the table's columns, from what the
fill says of its windows (`hcols`) and that the witness's other bytes stay (`hs`). The runtime after it (`σ2`) has the
witness's blocks live. -/
theorem sg_core (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (ht : t < 6)
    (H : SG cold Q rt S σ0 T pool wp cell sc a cd tb m0 t (freed1 a) wins bP l ba σ g d)
    (R : RowS σ0 T sc m0 t (freed1 a) l ba bP σ g d)
    (E : TableFill.Entry (callOf cold rt Sf σ T pool wp cell tb sc a m0 (winsB a wins) t l g d)) {σ2 : RtState}
    (hcols : ∀ i (h : i < (fa4 a (winsB a wins) t m0 g d.dmem).windows.length),
      (fa4 a (winsB a wins) t m0 g d.dmem).windows[i].2 = (fa4 a (winsB a wins) t m0 g d.dmem).height →
      KsAt d2.dmem (fa4 a (winsB a wins) t m0 g d.dmem).windows[i].1
        (((kindOf t).fill ((fa4 a (winsB a wins) t m0 g d.dmem).ctx (kindOf t))
          (fa4 a (winsB a wins) t m0 g d.dmem).out).getD i #[]).toList)
    (hs : ∀ x ∈ blocksE g ba bP, ∀ q, InRange x.1 x.2 q →
      (∀ i < tableWidths.getD t 0, ¬ WinQ ba (tableWin (winsB a wins) t i) q) → d2.dmem.get? q = d.dmem.get? q)
    (hla : LiveApart σ2 d2.dmem) (hlive : ∀ b ∈ σ.live, b ∈ σ2.live) (hdf : d2.df = d.df)
    (he : ∀ j < 226, g' j = g j) (h226 : g' 226 = BitVec.ofNat 64 (kindOf t).nCommittedColumns) :
    BaseK (threadsOf cold T) cd a tb (tb + addrOf inTaskDtpoffLabel) m0 g' d2 ∧
      ((g' 94, g' 95) = Q ∧ g' 214 = BitVec.ofNat 64 (nStepsLog a.trace.keccak.size) ∧
        g' 204 = g' 95 + BitVec.ofNat 64 (8 * (wins.getD 5 Win.empty).off) ∧ LinkP a (g' 94).toNat wins bP) ∧
      BufMem σ0 m0 a g' ba (fillsTo bP (winsB a wins) a.fill (t + 1)) (winsB a wins) σ2 d2 ∧
      (∀ x, x ∈ blocksE g' ba bP ↔ x ∈ blocksE g ba bP) ∧ g' 221 = progB m0 ∧ g' 226 = g' 222 ∧
        g' 224 = g 224 := by
  have he2 : ∀ j < 200, g' j = g j := fun j hj ↦ he j (by omega)
  have hgb : ∀ q, InRange (gbOf g).1 (gbOf g).2 q → d2.dmem.get? q = d.dmem.get? q := fun q hq ↦
    hs (gbOf g) (by simp [blocksE]) q hq fun i _ ↦ H.head_win (x := gbOf g) (by simp) hq i
  have hlen : ∀ c, ((winsB a wins).getD c Win.empty).off + ((winsB a wins).getD c Win.empty).len ≤
      (fillsTo bP (winsB a wins) a.fill t).len ((winsB a wins).getD c Win.empty).buf := fun c ↦ by
    rw [(fillsTo_same bP (winsB a wins) a.fill t).1]
    exact H.link.fits c
  have hwl : (fa4 a (winsB a wins) t m0 g d.dmem).windows.length = (kindOf t).nCommittedColumns := E.winLen
  have hcol : ∀ i < tableWidths.getD t 0, ∀ j < (tableWin (winsB a wins) t i).len, KsAt d2.dmem
      (off (ba.at (tableWin (winsB a wins) t i).buf)
      (8 * ((tableWin (winsB a wins) t i).off + j))) [(a.fill t i).getD j 0] := fun i hi j hj ↦ by
    have hi' : i < (fa4 a (winsB a wins) t m0 g d.dmem).windows.length := by rw [hwl, nc_width ht]; exact hi
    have hwi : (fa4 a (winsB a wins) t m0 g d.dmem).windows[i] = (winAddr d.dmem (g 173) t i, (tableWin (winsB a wins) t
        i).len) := by
      simp [fa4, winsOf]
    have K := cols_of_post (d := d2.dmem) (taus := a.layout.taus.toList) (kindOf_get ht) rfl hwl E.winsH
        (fun c hc hk h1 h2 ↦ ?_) hcols hi'
      (by rw [hwi]; show (tableWin (winsB a wins) t i).len ≠ 0; omega)
    · rw [hwi] at K
      have K1 := K.1
      rw [show (winAddr d.dmem (g 173) t i, (tableWin (winsB a wins) t i).len).1 = winAddr d.dmem (g 173) t i from rfl,
        winAddr_eq H.bufs.wins (by omega)] at K1
      exact ksAt_window K1 K.2 hj
    · have hc' : (fa4 a (winsB a wins) t m0 g d.dmem).windows[c]! = (winAddr d.dmem (g 173) t c,
        (tableWin (winsB a wins) t c).len) := by
        rw [getElem!_pos _ c hc]
        simp [fa4, winsOf]
      rw [hc']
      have h5 := keccak_of ht hk
      subst h5
      have hb : globalColumnBases.getD opKeccak 0 = 73 :=
          by rw [ProverAsm.Model.Witness.Columns.globalColumnBases_eq]; rfl
      have e1 : keccakIn = 18 := rfl
      have e2 : keccakOut = 43 := rfl
      exact H.link.lanesEmpty h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (c :=
          globalColumnBases.getD opKeccak 0 + c)
        (by rw [hb]; omega) (by rw [hb]; omega)
  have hbl : ∀ x, x ∈ blocksE g ba (fillsTo bP (winsB a wins) a.fill t) ↔ x ∈ blocksE g ba bP := fun x ↦
      by rw [blocks_fills]
  refine ⟨H.base.keep he2 hdf hgb,
    ⟨by rw [he 94 (by omega), he 95 (by omega)]; exact H.sbuf, (he 214 (by omega)).trans H.rows, by
      rw [he 204 (by omega), he 95 (by omega)]; exact H.states, by rw [he 94 (by omega)]; exact H.link⟩, ?_,
    fun x ↦ by rw [blocks_ghosts he2], (he 221 (by omega)).trans R.prog, by
      rw [h226, he 222 (by omega), ← R.count, BitVec.ofNat_toNat, BitVec.setWidth_eq], he 224 (by omega)⟩
  rw [fillsTo_succ]
  exact H.bufs.table hlen hcol hla (fun x hx h0 ↦ hlive x (H.byte ((hbl x).1 hx) (q := x.1) (by
    simp [InRange, h0])).1) (fun x hx ↦ hs x ((hbl x).1 hx)) he2

/-- **The state after table `t`'s fill**, from its postcondition. -/
theorem sg_fill (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hSf : Sf + 8 ≤ S) (ht : t < 6)
    (H : SG cold Q rt S σ0 T pool wp cell sc a cd tb m0 t (freed1 a) wins bP l ba σ g d) (R : RowS σ0 T sc m0 t
    (freed1 a) l
    ba
    bP σ g d)
    (C : FillRegs tb a m0 (winsB a wins) t g d)
    (hQ : TableFill.FillPost (callOf cold rt Sf σ T pool wp cell tb sc a m0 (winsB a wins) t l g d) d2)
    (hdf : d2.df = d.df)
    (he : ∀ j < 226, g' j = g j) (h226 : g' 226 = BitVec.ofNat 64 (kindOf t).nCommittedColumns) :
    ∃ σ2, SG cold Q rt S σ0 T pool wp cell sc a cd tb m0 (t + 1) (freed1 a) wins bP l ba σ2 g' d2 ∧
      DoneS σ0 T sc m0 t (freed1 a) l ba bP σ2 g' d2 := by
  have hS8 : 8 ≤ S := by omega
  have E := fill_entry h hSf ht H R C
  have ws : ∀ {q}, InRegions (callOf cold rt Sf σ T pool wp cell tb sc a m0 (winsB a wins) t l g d).ws q →
      WsB tb m0 ba (winsB a wins) t q := fun {q} hq ↦ by
    refine ws_cls ht H.bufs.wins (d := d) (g := g) ?_
    rw [← C.rsi]
    exact hq
  obtain ⟨σ2, P2, hlive⟩ := fill_past h hSf H.past C.rsp (kind := kindOf t) (fa := fa4 a (winsB a wins) t m0 g d.dmem)
      (fun q hq ↦ by
    have hw : WsB tb m0 ba (winsB a wins) t q := ws (hq.elim (fun ⟨r, hr, hin⟩ ↦ ⟨r, List.mem_append_left _ hr, hin⟩)
        fun hq ↦
      ⟨_, List.mem_append_right _ List.mem_cons_self, hq⟩)
    rcases hw with ⟨i, -, hw⟩ | hw | hw
    · obtain ⟨x, hx, hin⟩ := H.win hw
      exact .inl (looseF_own (H.byte (blocks_mem (g := g) hx) hin).2.1)
    · obtain ⟨j, hj, rfl⟩ := inRange_eq hw
      rw [off, add_ofNat_add]
      exact .inr (h.frame.inFrag_iff.2 (by have := (frame_iff h).1 (ctx_frame h (i := 96 + j) (by omega)); omega))
    · -- `IN_TASK` is none of the windows and of `filled`
      exfalso
      rcases hq with ⟨r, hr, hin⟩ | hq
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (show y ∈ winsOf d.dmem (g 173) (winsB a wins) t from hy)
        rcases ws_cls (t := t) (tb := tb) (m0 := m0) ht H.bufs.wins (d := d) (g := g) (q := q) ⟨_, List.mem_append_left
            _ hr, hin⟩ with
          ⟨i, -, hx⟩ | hx | hx
        · obtain ⟨x, hx, hin⟩ := H.win hx
          exact (loose_nf h hS8 (looseF_own (H.byte (blocks_mem (g := g) hx) hin).2.1)).2 hw
        · obtain ⟨j, hj, rfl⟩ := inRange_eq hx
          rw [off, add_ofNat_add] at hw
          exact it_notFrag h hS8 (BarFix.one hw ▸ h.frame.inFrag_iff.2 (by
              have := (frame_iff h).1 (ctx_frame h (i := 96 + j) (by omega)); omega))
        · have hl : (tableWin (winsB a wins) t i).len ≠ 0 := fun h0 ↦ by
            have : (q - winAddr d.dmem (g 173) t i).toNat < 8 * (tableWin (winsB a wins) t i).len := hin
            omega
          have hin : InRange (winAddr d.dmem (g 173) t i) (8 * (tableWin (winsB a wins) t i).len) q := hin
          rw [winAddr_eq H.bufs.wins hl] at hin
          obtain ⟨x, hx, hin⟩ := H.win hin
          exact (loose_nf h hS8 (looseF_own (H.byte (blocks_mem (g := g) hx) hin).2.1)).2 hw
      · have hq : InRange (off (reg d .rsi) 96) 8 q := hq
        rw [C.rsi] at hq
        obtain ⟨j, hj, rfl⟩ := inRange_eq hq
        rw [off, add_ofNat_add] at hw
        exact it_notFrag h hS8 (BarFix.one hw ▸ h.frame.inFrag_iff.2 (by
            have := (frame_iff h).1 (ctx_frame h (i := 96 + j) (by omega)); omega))) hQ
  -- the witness's bytes off the windows stay
  have hs : ∀ x ∈ blocksE g ba bP, ∀ q, InRange x.1 x.2 q →
      (∀ i < tableWidths.getD t 0, ¬ WinQ ba (tableWin (winsB a wins) t i) q) →
      d2.dmem.get? q = d.dmem.get? q := fun x hx q hq hw ↦ by
    obtain ⟨hj, ho⟩ := H.job h hS8 hx hq
    have hn := loose_nf h hS8 (looseF_own (T := T) (sc := sc) (fr := a.taken) ho)
    exact TableFill.FillPost.same hQ (hj.usable h hSf H.past C.rsp).1 fun hx ↦ not_ws h hw hn.1 hn.2 (ws hx)
  obtain ⟨-, -, -, -, -, -, -, -, hcols, -⟩ := id hQ
  obtain ⟨c1, ⟨c2, c3, c4, c5⟩, c6, c7, c8, c9, c10⟩ := sg_core h ht H R E hcols hs P2.rt.1.2.1
    (fun b hb ↦ (hlive b).2 hb) hdf he h226
  refine ⟨σ2, ⟨c1, c2, c3, c4, c5, P2, fun x hx ↦ H.line x ((c7 x).1 hx), c6⟩, c8, c9, ?_⟩
  rw [c10]
  exact ⟨(hlive _).2 R.own.live, R.own.new, R.own.bytes, R.own.line, fun hx ↦ R.own.off ((c7 _).1 hx)⟩

omit [Host] in
/-- **The table's columns are among the windows**: the bound checks before a fill never fail. -/
theorem slice_dead [Kraken.Labels] {env : Env} (ht : t < 6) (h : (env.vars 222).toNat = (kindOf t).nCommittedColumns)
    {cs : List (SBool × Bool)} (hr : rfT t 2076 cs = true) (hc : CondsOk env cs) : False := by
  have hb : columnBases.getD t 0 + (kindOf t).nCommittedColumns ≤ 210 := by
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide
  rw [← h] at hb
  have hs : (BitVec.ofNat 64 (columnBases.getD t 0) + env.vars 222).toNat =
      columnBases.getD t 0 + (env.vars 222).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := columnBases.getD t 0) (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [rfT, show ((2076 : Nat) == 2113) = false from rfl, Bool.false_and, Bool.or_false, beq_self_eq_true,
    Bool.true_and, Bool.or_eq_true, List.contains_iff_mem] at hr
  rcases hr with hr | hr
  · have h1 : CmpOp.apply .addC .W64 (BitVec.ofNat 64 (columnBases.getD t 0)) (env.vars 222) = true :=
      mem_of_allOf hc hr
    simp only [CmpOp.apply, low_W64, bne_iff_ne, ne_eq, BitVec.unsigned] at h1
    have hn : (BitVec.ofNat 64 (columnBases.getD t 0) + env.vars 222).toNat =
        (BitVec.ofNat 64 (columnBases.getD t 0)).toNat + (env.vars 222).toNat := by
      rw [hs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := columnBases.getD t 0) (by omega)]
    exact h1 (congrArg Int.ofNat hn)
  · have h1 : (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 (columnBases.getD t 0)) (env.vars 222))
        (BitVec.ofNat 64 210) &&
        !CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 (columnBases.getD t 0)) (env.vars 222))
          (BitVec.ofNat 64 210)) = true := mem_of_allOf hc hr
    rw [ProverAsm.Bus.X64.Coarsen.add64, ProverAsm.Bus.X64.Coarsen.ult64, ProverAsm.Bus.X64.Coarsen.eq64] at h1
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq, hs,
      show (BitVec.ofNat 64 210).toNat = 210 from rfl] at h1
    refine h1.2 (BitVec.eq_of_toNat_eq ?_)
    rw [hs, show (BitVec.ofNat 64 210).toNat = 210 from rfl]
    omega

/-- **To the call of table `t`'s fill** (2076). -/
theorem fill_walk (hp : Placed code cd) (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hτ : TausFit a.layout) (hS8 : 8 ≤ S) (ht : t < 6)
    (hA : AtT cd m0 (cPd t) (PS4 cold Q rt S σ0 T pool wp cell sc a cd tb m0 t (freed1 a)
    (RowS σ0 T sc m0 t (freed1 a)))
      g st) {G : MachineState → Prop}
    (hc : ∀ wins bP l ba σ lf s, AtFill cold Q rt S σ0 T pool wp cell sc a cd tb m0 t wins bP l ba σ g lf st s →
      Eventually (step1 Host.exe) G s) : Eventually (step1 Host.exe) G st := by
  obtain ⟨wins, bP, l, ba, σ, H, R⟩ := id hA.p
  obtain ⟨v, hv, hf⟩ := tableKinds_at ht
  refine call_step hp hA (walks ht).2.2.1 (r := 2113) (fun i lf ↦ ?_) (fun i lf hk ↦ ?_)
      (fun _ ↦ slice_dead ht R.count) fun lf tg lb
      s htg hi C hk ↦ ?_
  · unfold edT
    split <;> rfl
  · unfold clT at hk
    split at hk <;> first | rfl | exact absurd hk Bool.false_ne_true
  obtain rfl := Option.some.inj htg
  simp only [clT, Bool.and_eq_true] at hk
  obtain ⟨hrsp, hrdi⟩ := C.args hk.1.2
  obtain rfl := Option.some.inj C.lab
  obtain ⟨H1, -⟩ := H.walk h hS8 hA rfl C.hl.1 C.writes (fun _ _ ↦ rfl)
  -- the padding row stays: the walk writes the frame and `IN_TASK`
  have hrow : ∀ q, InRange (g 224) (rowBytes t) q → s.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    C.hl.1.sameOutside_within hA.wf C.writes q fun hx ↦ by
      have hn := loose_nf h hS8 (loose_mono H.past.sub (R.own.bytes q hq))
      rcases H.lim h hA rfl hx with hx | hx
      · refine (frame_firm h hS8 (.inl hx)).2 (loose_mono H.past.sub (R.own.bytes q hq))
      · exact hn.2 hx
  have R1 : RowS σ0 T sc m0 t (freed1 a) l ba bP σ g s.data :=
    ⟨R.prog, R.count, R.cap, R.len, R.ptr, R.own, ksAt_agree R.row fun i hi ↦ hrow _ (inR _ (by simpa using hi))⟩
  have hrg := regs_of h hτ ht hA H R.cap R.len C.hl.1 hrsp hrdi hk.2
  exact hc wins bP l ba σ lf s ⟨H1, R1, hrg, H.base, C.hl.1, C.ok, C.pc, C.regs, C.old⟩

section
variable {lf : Leaf} {s : MachineState}

/-- **The ghosts after a fill**: the same below 226, which is `filled`'s value, the column count. -/
theorem AtFill.ghosts {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtT cd m0 (cPd t) P g st)
    (A : AtFill cold Q rt S σ0 T pool wp cell sc a cd tb m0 t wins bP l ba σ g lf st s)
    (hfld : UsizeAt d2.dmem (Fragment.fragBase m0 + BitVec.ofNat 64 1448) (kindOf t).nCommittedColumns)
    (hg' : g' = gC (σB (fillT t).e lf.S) [] [(0, 1448, 226)] ((cPd t).envAt cd g st.data) d2) :
    (∀ j < 226, g' j = g j) ∧ g' 226 = BitVec.ofNat 64 (kindOf t).nCommittedColumns := by
  subst hg'
  refine ⟨fun j hj ↦ (gC_gok _ _ _ _ d2 j (by simp [exOf]; omega)).trans (gOf_low A.old _ (by omega)), ?_⟩
  show word d2.dmem (((cPd t).envAt cd g st.data).base 0 + BitVec.ofNat 64 1448) = _
  rw [ProverAsm.Commit.X64.Keep.base0 hA rfl _]
  exact ProverAsm.Bus.X64.word_of_usizeAt hfld

/-- **After table `t`'s fill**, back from its call with its postcondition. -/
theorem AtFill.ret (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hSf : Sf + 8 ≤ S)
    (ht : t < 6)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtT cd m0 (cPd t) P g st)
    (A : AtFill cold Q rt S σ0 T pool wp cell sc a cd tb m0 t wins bP l ba σ g lf st s)
    (hpc2 : st1.pc = Host.addrOf (cd + 2113)) (hsp2 : rspOf st1.data = rspOf s.data + 8#64)
    (hQ : TableFill.FillPost (callOf cold rt Sf σ T pool wp cell tb sc a m0 (winsB a wins) t l g s.data) st1.data) :
    ∃ g', AtT cd m0 (cFl t) (PS4 cold Q rt S σ0 T pool wp cell sc a cd tb m0 (t + 1) (freed1 a)
      (DoneS σ0 T sc m0 t (freed1 a))) g' st1 := by
  have hS8 : 8 ≤ S := by omega
  have H1 := A.sg
  have R1 := A.row
  have hrg := A.regs
  have hrsp1 := hrg.rsp
  have P1 := H1.past
  have hreg0 := Fragment.region0 (size := 2888) hA rfl st.data
  have hF := h.frame
  obtain ⟨σ2, l2, ⟨-, ⟨hsv, hkept⟩, hdf2, hs2⟩, -, -, -, -, hfld, -⟩ := id hQ
  have e1448 : off (reg s.data .rsi) 96 = Fragment.fragBase m0 + BitVec.ofNat 64 1448 :=
      by rw [hrg.rsi, ctxP, off, add_ofNat_add]
  obtain ⟨he, h226⟩ := A.ghosts hA (d2 := st1.data) (by rw [← e1448]; exact hfld) rfl
  have hfb := Fragment.fragBase_toNat (m := m0) hF.1
  have hnwF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  refine ⟨_, hA.ret (P' := PS4 cold Q rt S σ0 T pool wp cell sc a cd tb m0 (t + 1) (freed1 a)
    (DoneS σ0 T sc m0 t (freed1 a))) (t := fillT t) A.hm A.ok hpc2 hsp2 ?_⟩
  refine ⟨fun q ↦ DispatchMem Sf σ pool wp T { sc with lines := l } s.data q ∨
      InRegions (fa4 a (winsB a wins) t m0 g s.data.dmem).regions q ∨
    InRange (off (reg s.data .rsi) 96) 8 q, fun q hq ↦ hs2 q fun hx ↦ hq (hx.imp (fun hx ↦ hx.1) id), fun q hq hmq ↦
        ?_, hsv, fun i b' n hr j hj hW ↦ ?_,
    fresh2_none A.len, fun _ hq ↦ absurd hq List.not_mem_nil, fun _ hq ↦ absurd hq List.not_mem_nil, ?_⟩
  · refine hkept q (fun hx ↦ hq ⟨.inl ?_, fun hin ↦ ?_⟩) hmq
    · rcases hx with hx | hx | ⟨i, hi, hx⟩
      · exact .inr (.inl hx)
      · exact .inr (.inr (.inl hx))
      · exact .inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hx⟩))))
    · have hf := Fragment.inFrag_of_inLim hreg0 hF.noWrap (lim := [(0, 1448, 1456)]) (by decide) hin
      have hfi := P1.inFrag h hS8 hf
      rcases hx with hx | hx | ⟨i, hi, hx⟩
      · exact hfi.1 hx
      · exact unm_none hx hfi.2.2
      · exact (frame_firm h hS8 (.inl hf)).2 (loose_mono P1.sub (P1.lines i hi q hx))
  · have hflim : InRange (off (reg s.data .rsi) 96) 8 (b' + BitVec.ofNat 64 j) →
        InLim ((cPd t).envAt cd g st.data) [(0, 1448, 1456)] (b' + BitVec.ofNat 64 j) := fun hW ↦ by
      rw [e1448, Sym.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hW
      exact ⟨_, List.mem_singleton_self _, _, _, hreg0, by simp only; omega, by simp only; omega⟩
    have wcl : InRegions (fa4 a (winsB a wins) t m0 g s.data.dmem).regions (b' + BitVec.ofNat 64 j) →
        LooseA σ0 T sc a m0 (b' + BitVec.ofNat 64 j) ∧
        ∀ x ∈ [gbOf g, (g 98, 864), (g 99, 648), (g 173, 16 * nCols)], ¬ InRange x.1 x.2 (b' + BitVec.ofNat 64 j) :=
            fun ⟨r, hr', hin⟩ ↦ by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (show y ∈ winsOf s.data.dmem (g 173) (winsB a wins) t from hy)
      have hl : (tableWin (winsB a wins) t c).len ≠ 0 := fun h0 ↦ by
        have : (b' + BitVec.ofNat 64 j - winAddr s.data.dmem (g 173) t c).toNat < 8 * (tableWin (winsB a wins) t c).len
            := hin
        omega
      have hin : InRange (winAddr s.data.dmem (g 173) t c) (8 * (tableWin (winsB a wins) t c).len)
          (b' + BitVec.ofNat 64 j) := hin
      rw [winAddr_eq H1.bufs.wins hl] at hin
      obtain ⟨x, hx, hin'⟩ := H1.win hin
      exact ⟨looseF_own (H1.byte (blocks_mem (g := g) hx) hin').2.1, fun x hx hq ↦ H1.head_win hx hq c hin⟩
    rcases reg_cls hA rfl rfl A.base hr hj with hx | ⟨x, hx, hin⟩
    · have hnl := keep_loose h hS8 hx
      rcases hW with hW | hW | hW
      · exact absurd hW (kept_disp h hSf P1 hrsp1 hx)
      · exact absurd (wcl hW).1 hnl
      · exact hflim hW
    · have hx4 : x ∈ [gbOf g, (g 98, 864), (g 99, 648), (g 173, 16 * nCols)] := by
        simp only [keptB, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        tauto
      rcases hW with hW | hW | hW
      · have hjb := H1.job h hS8 (x := x) (List.mem_append_left (ba.blocks bP) hx4) hin
        exact absurd hW (hjb.1.disp h hSf P1 hrsp1)
      · exact absurd hin ((wcl hW).2 x hx4)
      · exact hflim hW
  · obtain ⟨σ3, h1, h2⟩ := sg_fill h hSf ht H1 R1 hrg hQ (hdf2.trans H1.base.base.1.symm) he h226
    exact ⟨wins, bP, l, ba, σ3, h1, h2⟩

end

/-- **`fill`** (2076 to 2113). -/
theorem fill_step (hp : Placed code cd) (h : BuildPreAt none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hst : StopOk Stp a) (hτ : TausFit a.layout) (hSf : Sf + 8 ≤ S)
    (hfs : TableFill.FillsSpecS rt Sf cell tb sc.off) (ht : t < 6)
    (hA : AtT cd m0 (cPd t) (PS4 none Q rt S σ0 T pool wp cell sc a cd tb m0 t (freed1 a)
    (RowS σ0 T sc m0 t (freed1 a)))
      g st) :
    Eventually (step1 Host.exe) (fun s ↦ (∃ g', AtT cd m0 (cFl t) (PS4 none Q rt S σ0 T pool wp cell sc a cd tb m0
        (t + 1)
        (freed1 a) (DoneS σ0 T sc m0 t (freed1 a))) g' s) ∨ Stp s) st := by
  obtain ⟨v, hv, hf⟩ := tableKinds_at ht
  refine fill_walk hp h hτ (by omega) ht hA fun wins bP l ba σ lf s A ↦ ?_
  have hsp := fun m ↦ hfs v (kindOf t) hv σ T pool wp { sc with lines := l } (fa4 a (winsB a wins) t m0 g s.data.dmem)
      Stp rfl ⟨hst.panic.imp_left (·.ops)⟩ m
  rw [← hf (·.fill)] at hsp
  exact call_leafS A.pc hsp (fill_entry h hSf ht A.sg A.row A.regs)
    (fun st2 h1 h2 hQ ↦ .done _ (.inl (A.ret h hSf ht hA h1 h2 hQ))) fun _ h ↦ .done _ (.inr h)

end

end

#guard_axioms taus_g
#guard_axioms prog_len
#guard_axioms AtFill.ret
#guard_axioms fill_step

end ProverAsm.Layout.X64.Build.S4
