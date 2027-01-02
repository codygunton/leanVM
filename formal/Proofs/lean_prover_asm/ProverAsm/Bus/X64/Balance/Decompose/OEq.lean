module

public import ProverAsm.Bus.X64.Balance.Decompose.OAlloc
public import ProverAsm.Bus.X64.Balance.Decompose.OConst
public import ProverAsm.Bus.X64.Balance.Decompose.OElem
public import ProverX64V3Clmul.Mle.EqEval.Contract
import ProverAsm.Mle.Eq
import ProverAsm.Bus.X64.Balance.LayoutsPre
import ProverAsm.Bus.X64.Balance.Forms.Step
import ProverAsm.Bus.X64.Balance.Forms.StepA
import ProverAsm.Bus.X64.LayoutTables.Kit
import ProverAsm.Bus.X64.LayoutTables.Extend.Entry
import ProverAsm.Bus.X64.LayoutTables.Pair.Frame

/-!
# `decompose_prove`'s owned blocks: the call of `eq_eval`

With all the selector's bits in the buffer the code calls `eq_eval(bits, ζ[κ..])`, its result in the frame at `976`. `eq_call`: from a cut whose leaf makes the call (`cbEq`), the side's facts after the leaf given
(`SelQ` with all the bits), to `cE s` with `eq_hi`'s limbs at ghosts 105 to 107. `eq_eval` writes only its result, so the runtime and the blocks are as they were. `ro_leaf`: the constants it reads are in place after
the leaf.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Prover
open ProverX64V3Clmul.Mle (EqEval.EqEvalPre EqEval.EqEvalPost EqEval.oneConst EqEval.spillConst EqEval.spillWord)
open ProverAsm.Runtime.Fragment (not_apart)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverAsm.Bus.X64.LayoutTables (word_of_usizeAt)
open ProverAsm.Bus.X64.LayoutTables.Extend (usizeAt_of_wordAt)

@[expose] public section

/-- **The dirty ranges of a cut** lie in the frame, the result or a born region. -/
def DirtyOk (c : Cut2) : Prop := ∀ q ∈ c.dirty, (q.1 = 0 ∧ q.2.2 ≤ fsz + 72) ∨ (q.1 = 1 ∧ q.2.2 ≤ 120) ∨ (q.1 ∈ c.born ∧ ∃ j n, c.rs[q.1]? = some (j, n) ∧ q.2.2 ≤ n)

/-- A cut of the blocks loop has those of the function's start. -/
theorem bCut_dirty {s i ret : Nat} {blk : Sym} {extra : List (Nat × Nat)} {regs : List (Reg64 × Sym)} {words : List Write} {ro : List Nat} {al : List (Sym × Nat × Int)} {born : List Nat} :
    DirtyOk (bCut s i blk extra regs words ro al born ret) := by
  have h : ∀ q ∈ (cD s).dirty, (q.1 = 0 ∧ q.2.2 ≤ fsz + 72) ∨ (q.1 = 1 ∧ q.2.2 ≤ 120) := by
    show ∀ q ∈ (cD 0).dirty, _
    decide
  exact fun q hq => (h q hq).imp_right .inl

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {o : Origin} {m0 : MachineData}

omit [Host] in
theorem mid_mem {A B C : List (BitVec 64 × Nat)} {x : BitVec 64 × Nat} (hx : x ∈ A ++ C) : x ∈ A ++ B ++ C :=
  (List.mem_append.mp hx).elim (fun h => List.mem_append_left _ (List.mem_append_left _ h)) fun h => List.mem_append_right _ h

/-- **A read-only range is as at the entry after a leaf** that writes the entry's stack and blocks handed out since. -/
theorem ro_leaf (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {A : Cut2} {H : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A H g st (rtRel (widen a σ0).own)) {ext : List (Nat × Nat)} (hArs : A.rs = c0.rs ++ ext) (hAlab : A.labels = c0.labels) (hd : DirtyOk A)
    (hso : SameOutside st.data.dmem st1.data.dmem fun p => scratchRet m0 S p ∨ (widen a σ0).own p ∨ Unm m0 p) {b : BitVec 64} {n : Nat}
    (hoff : OffStack m0 S b n) (hown : ∀ i < n, ¬σ0.own (off b i)) (hap : ∀ x ∈ preRs m0 a, Apart b n x.1 x.2) (hmap : Mapped m0.dmem b n) :
    ∀ i < n, st1.data.dmem.get? (b + BitVec.ofNat 64 i) = m0.dmem.get? (b + BitVec.ofNat 64 i) := fun i hi => by
  refine (hso _ fun hc => ?_).trans (ro_kept h hS hA hArs hAlab hd hoff hown hap hmap i hi)
  rcases hc with hc | hc
  · exact offStack_not_ret h.toBalanceEntry hoff hi hc
  · refine not_srcW (hmap i hi) (hown i hi) (fun ⟨x, hx, hr⟩ => ?_) hc
    have hx' : x ∈ preRs m0 a := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (pb_mem (m0 := m0) hx))
    exact not_apart hoff.1 (h.regionsRo.1.1 x (List.mem_append_left _ hx')).1.1 (inRange_off hi) hr (hap x hx')

/-- **A constant is in place after such a leaf**: the number that its bytes spell. -/
theorem word_leaf (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {A : Cut2} {H : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A H g st (rtRel (widen a σ0).own)) {ext : List (Nat × Nat)} (hArs : A.rs = c0.rs ++ ext) (hAlab : A.labels = c0.labels) (hd : DirtyOk A)
    (hso : SameOutside st.data.dmem st1.data.dmem fun p => scratchRet m0 S p ∨ (widen a σ0).own p ∨ Unm m0 p) {l : Label} {bs : List UInt8} (ht : (l, bs) ∈ balanceRodata) :
    WordAt st1.data.dmem (addrOf l) bs.length (ProverX64V3Clmul.Mle.MleEval.bytesVal bs) ∧ (addrOf l).toNat % tableAlign l = 0 ∧ NoWrap (addrOf l) bs.length := by
  obtain ⟨⟨hmap, hv⟩, hal, hnw⟩ := ProverX64V3Clmul.Mle.MleEval.tableWord h.tables ht
  have hy := table_mem ht
  obtain ⟨hoff, hown, -⟩ := h.regionsRo.entry (List.mem_append_right _ hy)
  have hk := ro_leaf h hS hA hArs hAlab hd hso hoff hown (fun x hx => Or.comm.mp (tables_apart h (List.mem_append_left _ hx) hy)) hmap
  refine ⟨⟨fun i hi => by
    have := hk i hi
    dsimp only at this
    rw [show addrOf l = (Kraken.label! l).toBitVec from rfl, this]
    exact hmap i hi, ?_⟩, hal, hnw⟩
  rw [← hv]
  unfold Runtime.wordOf
  exact congrArg List.sum (List.map_congr_left fun i hi => by
    have := hk i (List.mem_range.mp hi)
    dsimp only at this
    rw [show addrOf l = (Kraken.label! l).toBitVec from rfl, this])

/-- The point's last `μ - κ` scalars' address. -/
theorem zetaHi_eval {env : Env} {kap : Nat} (h93 : (env.vars 93).toNat = kap) : zetaHi.eval env = off (env.vars 55) (24 * kap) := by
  show BinOp.apply .add .W64 (env.vars 55) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (env.vars 93) (BinOp.apply .mul .W64 (env.vars 93) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  exact off24 h93

/-- **The call of `eq_eval`** (5090), from a cut `A` whose leaf makes it with all the bits in the buffer: `eq_hi` at `cE s`. -/
theorem eq_call (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) (heq : ∀ r x, Spec (Kraken.label! eqEvalSym) (EqEval.EqEvalPre r x) (fun m m' => EqEval.EqEvalPost r x m m' ∧ m'.df = m.df)) {s b : Nat} (hs : s < 3) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A P g st (rtRel (widen a σ0).own))
    {ext : List (Nat × Nat)} (hArs : A.rs = c0.rs ++ (140, 16) :: ext) (hAlab : A.labels = c0.labels) (hd : DirtyOk A) (hborn : ∀ r ∈ A.born, 8 ≤ r) (h140 : g 140 = nibAt)
    {lf : Leaf} {ws : List Write} (hok : leafOk A (.callTo (cbEq s ws)) lf = true) {st1 : MachineState} (hl : lf.Holds (A.envAt k g st.data) k st1) (hstop : lf.stop = .call eqEvalSym 5091)
    (hso : SameOutside st.data.dmem st1.data.dmem fun p => scratchRet m0 S p ∨ (widen a σ0).own p ∨ Unm m0 p)
    (hP1 : PSide rt S σ0 m0 a o s (oW a s b) (SelQ m0 a s b (selLen a s b) (acc0 a s b)) g st1.data)
    (h8 : ∀ σ, RtAt rt (widen a σ0) m0 σ st1.data → ∀ L, Blocks (widen a σ0) m0 σ st1.data (oW a s b g ++ L) → ∀ r b n, 8 ≤ r → (A.regions g)[r]? = some (b, n) → ∀ i < n, ¬σ.own (b + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (b + BitVec.ofNat 64 i)) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cE s) (PEq rt S σ0 m0 a o s b (acc0 a s b)) g' st2 (rtRel (widen a σ0).own)) st1 := by
  obtain ⟨hS0, hS1⟩ := stack_facts h.toBalanceEntry
  have hfz : fsz = 2464 := rfl
  have hlf := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
  obtain ⟨-, -, -, hrsp⟩ := leafOk_call_low hok
  have hσ := leafOk_call_sigma (c := cbEq s ws) rfl hok
  have hm := hl.1
  have h0 : A.rs[0]? = some (17, fsz + 72) := by rw [hArs, c0_rs]; rfl
  have hb0 := Balance.region0 hA h0 (d := st.data)
  have hrsp1 := call_rsp hA h0 hm hrsp
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  obtain ⟨hdf1, hin1, hag1, σ, hPI⟩ := id hP1
  obtain ⟨hrt1, hk01, w, beta, zeta, sp, bytes, hM, hDS, hDL, fs, cs, sp', bytes', L, hrun, hT, hWf, hB, hC, hF, hOE, hq⟩ := id hPI
  have hq' := hq
  obtain ⟨⟨hbf, -, -, h93, -⟩, h102, hbits⟩ := hq
  obtain ⟨hzl, hkl, hmu⟩ := hbf.zeta h.bounded hs
  rw [List.take_of_length_le (by rw [selBits_length])] at hbits
  set bits := selBits (blkSel a s b) (selLen a s b) with hbd
  have hbl : bits.length = selLen a s b := selBits_length _ _
  have hz := hDS.1
  have h56 := hDS.2.2.1
  have hzl' : zeta.length = (sideLay a s).mu := hzl
  have hxl : (zeta.drop (blkOf a s b).kappa).length = selLen a s b := by rw [List.length_drop, hzl']; rfl
  have hN := selN_eval (env := A.envAt k g st.data) (g := g) rfl (h56.trans hzl') h93 hkl
  have hNe : selN.eval (A.envAt k g st.data) = BitVec.ofNat 64 (selLen a s b) := by rw [show selLen a s b = _ from hN.symm, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have harg : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ (cbEq s ws).args → reg st1.data r = v.eval (A.envAt k g st.data) := fun hr => hm.regs _ _ (leafOk_call_arg hok hr)
  have hrdi : reg st1.data .rdi = rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 984 := by
    rw [harg (v := .ptr 0 984) (by simp [cbEq])]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 984 = _
    rw [Env.base_eq hb0]; rfl
  have hrsi : reg st1.data .rsi = g 100 := (harg (v := .var 100) (by simp [cbEq])).trans rfl
  have hrdx : reg st1.data .rdx = BitVec.ofNat 64 (selLen a s b) := (harg (v := selN) (by simp [cbEq])).trans hNe
  have hr8 : reg st1.data .r8 = BitVec.ofNat 64 (selLen a s b) := (harg (v := selN) (by simp [cbEq])).trans hNe
  have hrcx : reg st1.data .rcx = off (g 55) (24 * (blkOf a s b).kappa) := (harg (v := zetaHi) (by simp [cbEq])).trans (zetaHi_eval h93)
  -- the two buffers end below `2 ^ 64`
  have hbw : (g 100).toNat + 24 * bits.length < 2 ^ 64 := by
    rw [hbl]
    by_cases h0' : selLen a s b = 0
    · rw [h0']; exact (g 100).isLt
    · have hx : (g 100, 24 * selLen a s b) ∈ oW a s b g ++ claimsW g ++ L :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by unfold selB; rw [ite_eq_right h0']; exact List.mem_singleton_self _)))
      exact (hrt1.2.1.1.2.2 _ (hB.2 _ hx).2.2).2.2.2.2.2
  have hzw : 24 * zeta.length ≠ 0 → (g 55).toNat + 24 * zeta.length < 2 ^ 64 := fun hne => by
    obtain ⟨K, hK, hlv, -⟩ := hDS.2.1.resolve_left hne
    have := (hrt1.2.1.1.2.2 _ hlv).2.2.2.2.2
    dsimp only at this
    omega
  have hcx : (off (g 55) (24 * (blkOf a s b).kappa)).toNat + 24 * (zeta.drop (blkOf a s b).kappa).length < 2 ^ 64 := by
    by_cases h0' : selLen a s b = 0
    · rw [hxl, h0']; exact BitVec.isLt _
    · have hz0 : 24 * zeta.length ≠ 0 := by unfold selLen at h0'; omega
      have := hzw hz0
      rw [toNat_off (by omega), List.length_drop]
      omega
  have hone := word_leaf h hS hA hArs hAlab hd hso (l := ".LCPI763_2") (bs := [1, 0, 0, 0]) (by simp [balanceRodata])
  have hspl := word_leaf h hS hA hArs hAlab hd hso (l := ".LCPI763_1") (bs := reduceNibbles) (by simp [balanceRodata])
  have hfrm : ∀ t < 24, scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 984 + BitVec.ofNat 64 t) := fun t ht => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact frame_scr h hS (by omega)
  have hkm := hk01.mem
  have hpre : EqEval.EqEvalPre bits (zeta.drop (blkOf a s b).kappa) st1.data := by
    refine ⟨?_, by rw [hrdx, hbl], by rw [hrsi]; exact hbw, ?_, by rw [hr8, hxl], by rw [hrcx]; exact hcx, hone.1, hone.2.2, hspl.1, hspl.2.1, hspl.2.2, ?_, ?_, ?_, ?_⟩
    · rw [hrsi]; exact ProverX64V3Clmul.Mle.MleEval.esAt_of_flatMap hbits.1 hbits.2
    · rw [hrcx]; exact ProverX64V3Clmul.Mle.MleEval.EsAt.drop (ProverX64V3Clmul.Mle.MleEval.esAt_of_flatMap hz.1 hz.2) _
    · rw [hrdi]
      exact fun t ht => hkm.getRt (fun ho => stack_srcW h (hfrm t ht) (.inl ho)) (stack_entry h (hfrm t ht)).1
    · rw [hrdi]; unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · exact (callee_rtPreW (Sr := 0) h (by omega) hrsp1 hkm hrt1).1
    · rw [hrdi, hrsp1]; unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
  have he : callEntry (A.envAt k g st.data) lf.stop = some (Kraken.Labels.label! eqEvalSym) := by rw [hstop]; rfl
  set G : BitVec 64 → Prop := InRange (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 984) 24 with hG
  have hGs : ∀ q, G q → scratchRet m0 S q := fun q hq => by obtain ⟨t, ht, rfl⟩ := range_byte hq; exact hfrm t ht
  refine (Balance.At2.callStep (Stp := fun _ => False) hA hok hl he (Qc := fun m m' => EqEval.EqEvalPost bits (zeta.drop (blkOf a s b).kappa) m m' ∧ m'.df = m.df)
    (fun m hm => (heq bits _ m hm).mono fun _ h => .inl h) hpre
    (Rc := fun q => σ.own q ∨ scratch st1.data 0 q ∨ False ∨ (st1.data.dmem.get? q).isNone)
    (H' := Hp σ0 m0) (P' := PEq rt S σ0 m0 a o s b (acc0 a s b)) (fun _ _ h => .inl h) fun st2 hq2 => ?_).mono fun _ h => h.elim (fun h => ⟨_, h⟩) False.elim
  obtain ⟨⟨hres, hsm, hsav⟩, hdf2⟩ := hq2
  rw [hrdi] at hres hsm
  have hrt2 : RtAt rt (widen a σ0) m0 σ st2.data := hrt1.frame hsm hsav.2
    (fun q hq ho => stack_srcW h (hGs q hq) (hrt1.2.2 q ho)) fun l hl i hi hq => (pre_rt h.toBalanceEntry).2.2.2.2.2 l hl i hi (hGs _ hq)
  have hpost : RtPostGive rt 0 σ σ G (InBlk []) st1.data st2.data :=
    ⟨⟨hsav.1, fun q _ hq => hsav.2 q hq⟩, hrt2.1, hrt2.2.1.1, fun q hq => hsm q fun hc => hq (.inr (.inr (.inl hc))), fun _ h => .inl h, hrt2.got, rfl, rfl⟩
  have hnoX : ∀ q, ¬InBlk ([] : List (BitVec 64 × Nat)) q := fun q ⟨_, hx, _⟩ => by cases hx
  have hlim : ∀ q, G q → InLim (A.envAt k g st.data) (cbEq s ws).clim q := fun q hq => by
    obtain ⟨t, ht, rfl⟩ := range_byte hq
    refine ⟨_, List.mem_singleton_self _, _, _, hb0, ?_⟩
    dsimp only
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
    omega
  have hcall := rt_call_eff_mixW (B := cE s) (g' := (cbEq s ws).ghosts A lf.S (A.envAt k g st.data) st2.data)
    (p := 8) h (by omega) hA h0 hrsp1 hk1 hrt1 hpost (Gx := fun _ => False) (clim := (cbEq s ws).clim) (fun q hq => .inl (hlim q hq)) (fun _ h => h.elim) (fun q hq => hnoX q hq) (fun _ _ _ _ _ _ hc => hc)
    (regs_ok h hS hArs hAlab hborn hA h140 hrt1 fun r b' n h8' hb' t ht => h8 σ hrt1 (claimsW g ++ L) (by rw [← List.append_assoc]; exact hB) r b' n h8' hb' t ht)
  have gv : ∀ j, j ≠ 105 → j ≠ 106 → j ≠ 107 → (cbEq s ws).ghosts A lf.S (A.envAt k g st.data) st2.data j = g j := fun j h1 h2 h3 => by
    show gC (sigmaOf A (cbEq s ws).B lf.S (exOf (cbEq s ws).res (cbEq s ws).resM)) (cbEq s ws).res (cbEq s ws).resM _ _ j = _
    rw [hσ]
    simp [gC, cbEq, Ne.symm h1, Ne.symm h2, Ne.symm h3]
    rfl
  have gm : ∀ l < 3, (cbEq s ws).ghosts A lf.S (A.envAt k g st.data) st2.data (105 + l) = lw (eqHi a (w, beta, zeta) s b) l := fun l hl => by
    have hl' : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    have hhi : eqHi a (w, beta, zeta) s b = ProverAsm.Mle.eqEvalM bits (zeta.drop (blkOf a s b).kappa) := (ProverAsm.Mle.eqEvalM_eq _ _).symm
    rw [hhi]
    obtain ⟨e0, e1, e2⟩ := hres
    show gC (sigmaOf A (cbEq s ws).B lf.S (exOf (cbEq s ws).res (cbEq s ws).resM)) (cbEq s ws).res (cbEq s ws).resM _ _ _ = _
    rw [hσ]
    rcases hl' with rfl | rfl | rfl
    · show word st2.data.dmem ((A.envAt k g st.data).base 0 + BitVec.ofInt 64 984) = _
      rw [Env.base_eq hb0, show BitVec.ofInt 64 984 = BitVec.ofNat 64 984 by decide]
      exact (word_of_usizeAt (usizeAt_of_wordAt e0 (BitVec.isLt _))).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl)
    · show word st2.data.dmem ((A.envAt k g st.data).base 0 + BitVec.ofInt 64 992) = _
      rw [Env.base_eq hb0, show BitVec.ofInt 64 992 = BitVec.ofNat 64 984 + 8#64 by decide, ← BitVec.add_assoc]
      exact (word_of_usizeAt (usizeAt_of_wordAt e1 (BitVec.isLt _))).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl)
    · show word st2.data.dmem ((A.envAt k g st.data).base 0 + BitVec.ofInt 64 1000) = _
      rw [Env.base_eq hb0, show BitVec.ofInt 64 1000 = BitVec.ofNat 64 984 + 16#64 by decide, ← BitVec.add_assoc]
      exact (word_of_usizeAt (usizeAt_of_wordAt e2 (BitVec.isLt _))).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl)
  have h140' := (gv 140 (by decide) (by decide) (by decide)).trans h140
  have hab := bCut_ab h hS (B := cE s) (extra := []) (al := []) (g' := (cbEq s ws).ghosts A lf.S (A.envAt k g st.data) st2.data) (k := k) (d := st2.data) rfl rfl rfl
    ((gv 17 (by decide) (by decide) (by decide)).trans (base17 hA)) h140' (fun _ hq => nomatch hq)
  refine ⟨hcall, fun q hq => by simp [cbEq] at hq, fresh2_none (by show ((cD s).rs ++ [(140, 16)]).length ≤ 8; rw [List.length_append, show (cD s).rs = c0.rs from rfl, c0_rs]; decide), hab.1, hab.2, ?_⟩
  have hh : HoleKept st1.data st2.data := fun q _ hn => by
    rw [hsm q fun hc => ?_]
    · exact hn
    have hm : (st1.data.dmem.get? q).isSome := hkm.getRt (fun ho => stack_srcW h (hGs q hc) (.inl ho)) (stack_entry h (hGs q hc)).1
    rw [Option.isNone_iff_eq_none.mp hn] at hm
    cases hm
  have hW' : oW a s b ((cbEq s ws).ghosts A lf.S (A.envAt k g st.data) st2.data) = oW a s b g :=
    oW_ghosts (gv 82 (by decide) (by decide) (by decide)) (gv 84 (by decide) (by decide) (by decide)) (gv 100 (by decide) (by decide) (by decide))
  have hC' : claimsW ((cbEq s ws).ghosts A lf.S (A.envAt k g st.data) st2.data) = claimsW g := claimsW_ghosts (gv 34 (by decide) (by decide) (by decide)) (gv 35 (by decide) (by decide) (by decide))
  have hBWC : (oW a s b g ++ claimsW g).Nodup := nodup_of_apart (hB.1.sublist (List.sublist_append_left _ _)) fun x hx => (hB.2 x (List.mem_append_left _ hx)).1
  have hPI' : PSideGIn rt S σ0 m0 a o s (fun r => sidesRun a r s) claimsW (oW a s b) noObs (fun r cs L g d => SelQ m0 a s b (selLen a s b) (acc0 a s b) r cs L g d ∧ r = (w, beta, zeta)) σ g st1.data :=
    ⟨hrt1, hk01, w, beta, zeta, sp, bytes, hM, hDS, hDL, fs, cs, sp', bytes', L, hrun, hT, hWf, hB, hC, hF, hOE, hq', rfl⟩
  refine PSideG.call h (Sr := 0) (by omega) (by omega) hPI' hin1 hag1 (hdf2.trans hdf1) hrsp1 hpost hh (X := []) (W' := oW a s b) (C' := claimsW)
    (fun _ h => by cases h) (fun q hq => .inl (hGs q hq)) (fun q hq ho => absurd (hrt1.2.2 q ho) (stack_srcW h (hGs q hq))) (fun x hx _ => hx) (fun x hx => .inl hx) (by rw [hW', hC']; exact hBWC)
    (fun x hx => .inl ⟨by rw [hW', hC'] at hx; exact hx, by simp⟩) (fun j hj _ _ _ => gv j (by omega) (by omega) (by omega)) ?_ ?_ ?_
  · intro cs L hB' hK hCl
    rw [hC']
    exact (ClaimsInP.keep hB'.right_mid.nw (fun q hq => hK q (by rw [List.append_assoc]; exact hq.right) (hnoX q))
      (fun _ h => List.mem_append_right _ h) hCl).ghosts (gv 34 (by decide) (by decide) (by decide)) (gv 35 (by decide) (by decide) (by decide)) (gv 36 (by decide) (by decide) (by decide))
  · intro cs L hB' hK hCl hE
    exact hE.stay hB' hK (fun q _ => hnoX q) hCl (fun l hl => gv _ (by omega) (by omega) (by omega)) (gv 35 (by decide) (by decide) (by decide))
  · intro r cs' L' hDS' hB' hK ⟨hq'', hr⟩
    have hK' : ∀ q, InBlk (oW a s b g ++ L') q → st2.data.dmem.get? q = st1.data.dmem.get? q := fun q hq => hK q (InBlk.mono (fun _ hy => mid_mem hy) hq) (hnoX q)
    have h102' := gv 102 (by decide) (by decide) (by decide)
    refine ⟨⟨(hq''.keep hs (fun j hj => gv j (by omega) (by omega) (by omega)) (gv 93 (by decide) (by decide) (by decide)) (gv 98 (by decide) (by decide) (by decide)) (gv 99 (by decide) (by decide) (by decide))
      (gv 100 (by decide) (by decide) (by decide)) (gv 101 (by decide) (by decide) (by decide)) h102' (fun x hx => hB'.nw x (mid_mem hx)) hK').1, by rw [h102']; exact hq''.2.1⟩, ?_⟩
    rw [hr]
    exact gm

end

end

end ProverAsm.Bus.X64.Balance.Decompose
