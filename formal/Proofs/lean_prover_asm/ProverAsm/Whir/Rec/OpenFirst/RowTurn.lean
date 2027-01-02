module

public import ProverAsm.Whir.Rec.OpenFirst.RowBlock
public import ProverAsm.Whir.Rec.Kit.Cuts
public import ProverAsm.Whir.Rec.Kit.Step
public import ProverAsm.Whir.Rec.Kit.Heap
import all ProverAsm.Whir.Rec.OpenFirst.RowWalks
import ProverAsm.Whir.Rec.OpenFirst.Fill
import ProverAsm.Whir.Rec.OpenFirst.FillRow
import ProverX64V3Clmul.Whir.Open.HeapWalk.Block
import ProverAsm.Whir.Rec.OpenLater.Back
import ProverAsm.Heavy

/-!
# The openings of level 0: a turn of the loop over the opened leaves (x86-64)

- `row_block`: from directive 3838 the row's block is allocated and the lanes are copied to it, up to directive 3807. Or the block was refused.
- `row_put`: the block goes to the list of the rows, and the loop goes on or ends.
- `row_turn`: a turn of the loop, from 3817 to 3817 or to 3977.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option linter.unusedSectionVars false

public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 mA : MachineData} {lines : Nat → BitVec 64 × Nat} {own R : List (BitVec 64 × Nat)} {k : Nat} {s0 st : MachineState} {sp gp rp tp : BitVec 64} {cS cX cG : Nat} {Q X G idx : Nat → Nat}
  {l n w N tag i : Nat} {Z : MachineState → Prop}
variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k)
  (C : RowCx ps m0 own R sp gp rp tp cS cX cG Q X G idx l n w N tag mA)
include H hAr hS hp C

local notation "Head'" => HeadAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own R sp gp tp l N i mA
local notation "Go" => Eventually (step1 Host.exe)

/-- **The row's block**, allocated and with the lanes of the row in it. -/
theorem row_block (halloc : RustAllocSpec rt Sr) (hSr0 : Sr + (recFrame + 16) ≤ S) (hN : i < N) (hpc : st.pc = Host.addrOf (k + 3838)) (h : Head' st.data) (hax : reg st.data .rax = BitVec.ofNat 64 (Q i))
    (h12 : reg st.data .r12 = BitVec.ofNat 64 (idx i)) (hr : Reaches s0 st) (stop : ∀ st', StageStop (recStage k) s0 st' → Z st')
    (cont : ∀ st' σ2 b, st'.pc = Host.addrOf (k + 3807) → CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ2 lines ((b, 8 * n) :: own) st'.data → (b, 8 * n) ∉ own →
      FrSame m0 recFrame (recFrame + 8 + 8) [(0, 8)] mA.dmem st'.data.dmem → OwnSame ((ps, proverStateBytes) :: own) mA.dmem st'.data.dmem → Has n (fun t ↦ G (laneStart w n idx i + t)) b st'.data →
      reg st'.data .rax = b → reg st'.data .r10 = BitVec.ofNat 64 N → reg st'.data .r11 = tp → reg st'.data .r13 = BitVec.ofNat 64 i → reg st'.data .rbp = sp → reg st'.data .rbx = BitVec.ofNat 64 l →
      reg st'.data .rdx = BitVec.ofNat 64 (8 * n) → reg st'.data .rdi = gp → reg st'.data .r14 = reg mA .r14 → Reaches s0 st' → Go Z st') : Go Z st := by
  have hfr : recFrame = 7816 := rfl
  have hSr : Sr + (recFrame + 8) ≤ S := by omega
  obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := C.sizes
  obtain ⟨l1, l2, l3⟩ := C.lane hN
  obtain ⟨i1, i2⟩ := C.mem i hN
  obtain ⟨hE, hO, hw, hlt⟩ := head_num H h ⟨C.hR _ C.bX.1, C.bX.2⟩ C.hX i1
  rw [i2] at hw hlt
  have e1 : w * (idx i + 1) = w * idx i + w := Nat.mul_succ _ _
  have e2 : idx i * w = w * idx i := Nat.mul_comm _ _
  let es : List (BitVec 64 × Nat) := [(gp + BitVec.ofNat 64 (8 * idx i), 8)]
  let rs : List (BitVec 64) := [BitVec.ofNat 64 (Q i), 0, BitVec.ofNat 64 N, tp, BitVec.ofNat 64 i, sp, BitVec.ofNat 64 l, gp, BitVec.ofNat 64 (idx i)]
  let ws : List (BitVec 64) := [BitVec.ofNat 64 (Q i)]
  have hA : Mid8At m0 es u38 (mg m0 mA es rs ws) := rfl
  let E := u38.envAt k (mg m0 mA es rs ws) st.data
  have b1 : E.base 1 = gp + BitVec.ofNat 64 (8 * idx i) := base8' (i := 0) hA rfl
  have f : ∀ p ∈ rowW gp rp l n w N tag, (NativeRustcX64.Sym.var (1000 + p.1)).eval E = BitVec.ofNat 64 p.2 := fun p hp ↦ gfv.trans (by rw [show fv m0 mA p.1 = p.2 from (C.words p hp).2])
  have f16 := f (16, w) (List.mem_of_getElem? (i := 0) rfl)
  have f560 := f (560, w * l) (List.mem_of_getElem? (i := 10) rfl)
  have f368 := f (368, n) (List.mem_of_getElem? (i := 8) rfl)
  have f680 := f (680, 8 * n) (List.mem_of_getElem? (i := 12) rfl)
  have v26 : (NativeRustcX64.Sym.var 26).eval E = BitVec.ofNat 64 (idx i) := rfl
  have eM := nv_mulv v26 f16
  have q1 := nv_eq (a := .var 40) (b := .var 18) (E := E) (x := Q i) (y := Q i) rfl rfl hlt hlt
  have q2 := nv_lt f560 eM (by show w * l < _; omega) (by show idx i * w < _; omega)
  have eS := nv_sub f560 eM (by show idx i * w ≤ w * l; omega)
  have q3 := nv_lt f16 eS (by show w < _; omega) (by show w * l - _ < _; omega)
  have q3' := nv_eq f16 eS (by show w < _; omega) (by show w * l - _ < _; omega)
  have q5 := nv_eq f368 (b := .lit 0) (y := 0) rfl (by show n < _; omega) (by decide)
  have f1 : (SBool.cmp .eq .W64 (.var 40) (.var 18)).not.eval E = false := (nv_not q1).trans (by simp)
  have f3 : ((SBool.cmp .ult .W64 (.var 1016) (.bin .sub .W64 (.var 1560) (.bin .mul .W64 (.var 26) (.var 1016)))).not.and (SBool.cmp .eq .W64 (.var 1016) (.bin .sub .W64 (.var 1560) (.bin .mul .W64 (.var 26) (.var 1016)))).not).eval E = false :=
    (congrArg₂ and (nv_not q3) (nv_not q3')).trans (by
      have : w < w * l - idx i * w ∨ w = w * l - idx i * w := by omega
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not]
      exact this)
  refine mid_walk8 H hAr h.mid hS hp y38 hA hE hO hpc (us := [16, 560, 368, 680]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨h.r10, h.r11, h.r13, h.rbp, h.rbx, h.rdi, hax, h12, trivial⟩
    ⟨⟨rfl, ?_⟩, trivial⟩ ⟨?_, trivial⟩ trivial ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩ hr
    ⟨fun st' hl _ ↦ ?_, fun st' hl _ ↦ ?_, fun st' hl _ ↦ ?_, fun st' hl _ ↦ ?_, fun st1 hl1 hr1 ↦ ?_, trivial⟩
  · show WordAt st.data.dmem (E.base 1 + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 (Q i)).toNat
    rw [b1, toNat64 hlt]
    exact hw
  · refine (pv_add (i := 0) (a := .var 25) (E := E) (p0 gp) (nv_mul v26 8) (n := 8 * idx i) (by omega)).trans ?_
    show _ = E.base 1 + 0#64
    rw [b1, BitVec.add_zero]
  · exact absurd (f1.symm.trans hl.2.1.1) (by decide)
  · have : w * l < idx i * w := isT q2 hl.2.1.1
    omega
  · exact absurd (f3.symm.trans hl.2.1.1) (by decide)
  · have : n = 0 := isT q5 hl.2.1.1
    omega
  obtain ⟨hM1, -⟩ := mid_leaf8 (f' := recFrame + 8) (o := 0) (lim := [(0, 0, 8)]) H hAr h.mid hS hA hE hO (fun b hb ↦ List.mem_cons.mp hb) hl1 rfl (by omega) rfl rfl ⟨.inl ⟨rfl, by decide⟩, trivial⟩
  have hk1 := hM1.kept
  have hdiN : (reg st1.data .rdi).toNat = 8 * n := by rw [leaf_reg hl1 (v := .var (1000 + 680)) rfl]; exact (congrArg BitVec.toNat f680).trans (toNat64 (by show 8 * n < _; omega))
  have hsi1 : (reg st1.data .rsi).toNat = 1 := by rw [leaf_reg hl1 (v := .lit 1) rfl]; rfl
  refine lib_step (halloc σ') hl1.2.2.1 ⟨hk1.rtPre H (by omega) hSr, by rw [hdiN]; omega, by rw [hsi1]; exact ⟨0, rfl⟩, hk1.rule H (by decide) (by omega)⟩ hr1 fun st2 hpc2 hsp2 hq2 hr12 hr2 ↦ ?_
  have hret2 : retOf st1.data = Host.addrOf (k + (3856 + 1)) := hl1.2.2.2
  obtain ⟨⟨σ2, hal⟩, hdf2⟩ := hq2
  rw [hdiN, hsi1] at hal
  obtain ⟨hf2, hs2, hsv2, hcase⟩ := alloc_back H hAr hk1 (by omega) hSr hal hdf2 (ProverAsm.Whir.Rec.OpenLater.rsp_ret hk1.rsp hsp2)
  have hpc2' := hpc2
  rw [hret2] at hpc2
  have r13 : reg st2.data .r13 = BitVec.ofNat 64 i := (hsv2 .r13 rfl).trans (leaf_reg hl1 (v := .var 22) rfl)
  have rbp : reg st2.data .rbp = sp := (hsv2 .rbp rfl).trans (leaf_reg hl1 (v := .var 23) rfl)
  have rbx : reg st2.data .rbx = tp := (hsv2 .rbx rfl).trans (leaf_reg hl1 (v := .var 21) rfl)
  have r12 : reg st2.data .r12 = BitVec.ofNat 64 (idx i) := (hsv2 .r12 rfl).trans (leaf_reg hl1 (v := .var 26) rfl)
  have r15 : reg st2.data .r15 = BitVec.ofNat 64 (idx i * w) := (hsv2 .r15 rfl).trans ((leaf_reg hl1 rfl).trans eM)
  have F2 : FrSame m0 recFrame (recFrame + 8 + 8) [(0, 8)] mA.dmem st2.data.dmem := (hM1.frame.trans hf2).mono (by decide)
  have O2 := hM1.same.trans hs2
  rcases hcase with ⟨h0, hk2⟩ | ⟨h0, -, hno, hk2⟩
  · -- Refused.
    have hM := Mid.start (L := []) (R := []) hk2
    let rs2 : List (BitVec 64) := [reg st2.data .rax, 0, 0, tp, BitVec.ofNat 64 i, sp, 0, BitVec.ofNat 64 (idx i), BitVec.ofNat 64 (idx i * w)]
    have hA2 : Mid8At m0 [] u57 (mg m0 st2.data [] rs2 []) := rfl
    have bad : ∀ {P : Prop}, (SBool.cmp .eq .W64 (.bin .and .W64 (.var 18) (.var 18)) (.lit 0)).eval (u57.envAt k (mg m0 st2.data [] rs2 []) st2.data) = false → P := fun {P} hc ↦ by
      exact absurd ((nv_eq (a := .bin .and .W64 (.var 18) (.var 18)) (b := .lit 0) (E := u57.envAt k (mg m0 st2.data [] rs2 []) st2.data) (x := 0) (y := 0) ((and_same _).trans h0) rfl (by decide) (by decide)).symm.trans hc) (by decide)
    refine mid_walk8 H hAr hM hS hp y57 hA2 extra_nil .nil hpc2 (us := [176, 368, 40, 7824, 216, 16, 224, 680, 360, 2592, 2600]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl
      ⟨rfl, r13, rbp, rbx, r12, r15, trivial⟩ trivial trivial trivial ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ (.refl st2)
      ⟨fun st3 hl3 hr3 ↦ ?_, fun _ hl _ ↦ bad hl.2.1.2.2.2.1, fun _ hl _ ↦ bad hl.2.1.2.2.2.1, fun _ hl _ ↦ bad hl.2.1.2.2.1, fun _ hl _ ↦ bad hl.2.1.2.1, trivial⟩
    obtain ⟨hM3, -⟩ := mid_leaf8 (f' := recFrame) (o := 8) (lim := []) H hAr hM hS hA2 extra_nil .nil (fun _ h ↦ absurd h List.not_mem_nil) hl3 rfl (by omega) rfl rfl trivial
    exact refused_row H hAr hS hp hM3.kept hl3.2.2 hr3 fun st4 hx h24 ↦ .done _ (stop _ (rec_lib (fails := (· = 0)) site_row rfl hr1 hl1.2.2.1 hret2 hr12 hpc2' hsp2 h0 h24 hx))
  · obtain ⟨v, hv⟩ : ∃ v : Fin 5 → BitVec 64, v 0 = BitVec.ofNat 64 N ∧ v 1 = tp ∧ v 2 = BitVec.ofNat 64 i ∧ v 3 = sp ∧ v 4 = BitVec.ofNat 64 l := ⟨![BitVec.ofNat 64 N, tp, BitVec.ofNat 64 i, sp, BitVec.ofNat 64 l], rfl, rfl, rfl, rfl, rfl⟩
    refine row_copy H hAr hS hp C hv hN hk2 (C.keep F2 (by decide) (O2.sub fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (C.hR b hb)) (fun _ h ↦ h) C.hR C.bT)
      ⟨List.mem_cons_self, fun hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ hk2.own_ps H List.mem_cons_self (q := (reg st2.data .rax)) (inRange_self (by show 0 < 8 * n; omega)) (by rw [Prod.mk.injEq] at e; rw [e.1]; exact inRange_self (by decide))) hno⟩ (fun _ h ↦ List.mem_cons_of_mem _ h) h0 hpc2 rfl r13 rbp rbx r12 r15 hr2 fun st3 hpc3 h3 hdx hdi hr3 ↦ ?_
    have g128 : BitVec.ofNat 64 (fv m0 st2.data 128) = gp := by
      rw [show fv m0 st2.data 128 = gp.toNat from (F2.frWord (o := 128) (C.words (128, gp.toNat) (List.mem_of_getElem? (i := 4) rfl)) (by decide) (by decide)).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact cont st3 σ2 _ hpc3 h3.mid.kept hno ((F2.trans h3.mid.frame).mono (by decide)) (O2.trans h3.mid.same) h3.out h3.rax (h3.r10.trans hv.1) (h3.r11.trans hv.2.1) (h3.r13.trans hv.2.2.1) (h3.rbp.trans hv.2.2.2.1) (h3.rbx.trans hv.2.2.2.2) hdx (hdi.trans g128) (h3.mid.r14.trans ((hsv2 .r14 rfl).trans hM1.r14)) hr3

omit C in
/-- **The block goes to the list**, and the loop goes on or ends. `F` are the blocks that stay. -/
theorem row_put {σ2 : RtState} {own' F : List (BitVec 64 × Nat)} {b : BitVec 64} {lm : Nat} (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ2 lines own' st.data) (hT : (tp, 24 * N) ∈ own')
    (hF : ∀ x ∈ F, x ∈ own' ∧ x ≠ (tp, 24 * N)) (hN : i < N) (hNs : N ≤ 1000) (w680 : FrWord m0 680 lm st.data) (w96 : FrWord m0 96 N st.data) (hlm : lm < 2 ^ 64)
    (hpc : st.pc = Host.addrOf (k + 3807)) (hax : reg st.data .rax = b) (h10 : reg st.data .r10 = BitVec.ofNat 64 N) (h11 : reg st.data .r11 = tp) (h13 : reg st.data .r13 = BitVec.ofNat 64 i) (hbp : reg st.data .rbp = sp)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 l) (hdx : reg st.data .rdx = BitVec.ofNat 64 lm) (hdi : reg st.data .rdi = gp) (hr : Reaches s0 st)
    (cont : ∀ st', CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ2 lines own' st'.data → FrSame m0 recFrame (recFrame + 8 + 8) [] st.data.dmem st'.data.dmem → OwnSame ((ps, proverStateBytes) :: F) st.data.dmem st'.data.dmem →
      (∀ x < 24 * N, x < 24 * i ∨ 24 * i + 24 ≤ x → st'.data.dmem.get? (tp + BitVec.ofNat 64 x) = st.data.dmem.get? (tp + BitVec.ofNat 64 x)) →
      (WordAt st'.data.dmem (tp + BitVec.ofNat 64 (24 * i)) 8 lm ∧ WordAt st'.data.dmem (tp + BitVec.ofNat 64 (24 * i + 8)) 8 b.toNat ∧ WordAt st'.data.dmem (tp + BitVec.ofNat 64 (24 * i + 16)) 8 lm) →
      reg st'.data .r10 = BitVec.ofNat 64 N → reg st'.data .rbp = sp → reg st'.data .r14 = reg st.data .r14 → Reaches s0 st' →
      (i + 1 < N ∧ st'.pc = Host.addrOf (k + 3817) ∧ reg st'.data .r11 = tp ∧ reg st'.data .r13 = BitVec.ofNat 64 (i + 1) ∧ reg st'.data .rbx = BitVec.ofNat 64 l ∧ reg st'.data .rdi = gp ∨
        i + 1 = N ∧ st'.pc = Host.addrOf (k + 3977) ∧ FrWord m0 72 (reg st'.data .rbx).toNat st'.data ∧ reg st'.data .r8 = BitVec.ofNat 64 N) → Go Z st') : Go Z st := by
  have hM := Mid.start (L := []) (R := (ps, proverStateBytes) :: F) hk
  have hR : ∀ x ∈ (ps, proverStateBytes) :: F, x = (ps, proverStateBytes) ∨ x ∈ own' := fun x hx ↦ (List.mem_cons.mp hx).imp_right fun h ↦ (hF x h).1
  have p2 := part_ok hk hT (o := 24 * i) (n := 24) (by show _ ≤ 24 * N; omega) (by decide)
  let es : List (BitVec 64 × Nat) := [(tp + BitVec.ofNat 64 (24 * i), 24)]
  let rs : List (BitVec 64) := [b, 0, BitVec.ofNat 64 N, tp, BitVec.ofNat 64 i, sp, BitVec.ofNat 64 l, gp, 0, 0, BitVec.ofNat 64 lm]
  have hE : Extra S m0 st.data es := extra_of H hk (fun r hr ↦ by
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨Nat.succ_pos 23, _, hT, 24 * i, rfl, by show 24 * i + 24 ≤ 24 * N; omega⟩) (List.pairwise_singleton _ _)
  have hO : InOwn own' es := fun r hr ↦ by
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨_, hT, p2.2.2.2.2⟩
  have hA : Mid8At m0 es u07 (mg m0 st.data es rs []) := rfl
  let E := u07.envAt k (mg m0 st.data es rs []) st.data
  have b1 : E.base 1 = tp + BitVec.ofNat 64 (24 * i) := base8' (i := 0) hA rfl
  have f680 : (NativeRustcX64.Sym.var (1000 + 680)).eval E = BitVec.ofNat 64 lm := gfv.trans (by rw [show fv m0 st.data 680 = lm from w680.2])
  have f96 : (NativeRustcX64.Sym.var (1000 + 96)).eval E = BitVec.ofNat 64 N := gfv.trans (by rw [show fv m0 st.data 96 = N from w96.2])
  have v22 : (NativeRustcX64.Sym.var 22).eval E = BitVec.ofNat 64 i := rfl
  have i1 := nv_add v22 (b := .lit 1) (y := 1) rfl
  have q := nv_eq i1 (b := .var 20) (y := N) rfl (by omega) (by omega)
  have tl : (BitVec.ofNat 64 lm).toNat = lm := toNat64 hlm
  have next : ∀ {lf : Leaf} {st' : MachineState}, lf.Holds E k st' → lf.S.reg .rsp = some (.ptr 0 (8 : Nat)) → writesWithin lf.S [(1, 0, 24)] = true → lf.S.reg .r14 = some (.reg .r14) →
      hasWord u07 lf.S 1 0 (.var (1000 + 680)) = true ∧ hasWord u07 lf.S 1 8 (.var 18) = true ∧ hasWord u07 lf.S 1 16 (.var 28) = true →
      CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ2 lines own' st'.data ∧ FrSame m0 recFrame (recFrame + 8 + 8) [] st.data.dmem st'.data.dmem ∧ OwnSame ((ps, proverStateBytes) :: F) st.data.dmem st'.data.dmem ∧
      (∀ x < 24 * N, x < 24 * i ∨ 24 * i + 24 ≤ x → st'.data.dmem.get? (tp + BitVec.ofNat 64 x) = st.data.dmem.get? (tp + BitVec.ofNat 64 x)) ∧
      (WordAt st'.data.dmem (tp + BitVec.ofNat 64 (24 * i)) 8 lm ∧ WordAt st'.data.dmem (tp + BitVec.ofNat 64 (24 * i + 8)) 8 b.toNat ∧ WordAt st'.data.dmem (tp + BitVec.ofNat 64 (24 * i + 16)) 8 lm) ∧ reg st'.data .r14 = reg st.data .r14 := fun {lf st'} hl hsp hw h14 hg ↦ by
    obtain ⟨hm, hsame⟩ := mid_leaf8 (f' := recFrame) (o := 8) (lim := [(1, 0, 24)]) H hAr hM hS hA hE hO hR hl hsp (by omega) hw rfl
      ⟨.inr ⟨0, _, rfl, rfl, Nat.le_refl _, _, hT, fun hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ hk.own_ps H hT (q := tp) (inRange_self (by show 0 < 24 * N; omega)) (by rw [Prod.mk.injEq] at e; rw [e.1]; exact inRange_self (by decide)))
        fun h ↦ (hF _ h).2 rfl, p2.2.2.2.2⟩, trivial⟩ h14
    refine ⟨hm.kept, hm.frame, hm.same, fun x hx hx' ↦ ?_, ⟨?_, ?_, ?_⟩, hm.r14⟩
    · have hq := part_ok hk hT (o := x) (n := 1) (by show _ ≤ 24 * N; omega) (by decide)
      refine hsame _ (hk.own_stk H hT (hq.2.2.2.2 _ (inRange_self (by decide)))) fun y hy i' r e1 e2 ↦ ?_
      obtain rfl := List.mem_singleton.mp hy
      obtain rfl : i' = 0 := by simpa using e1.symm
      cases e2
      show ¬ ((tp + BitVec.ofNat 64 (24 * i)).toNat + 0 ≤ _ ∧ _)
      rw [p2.2.2.1, hq.2.2.1]
      show ¬ (tp.toNat + 24 * i + 0 ≤ tp.toNat + x ∧ tp.toNat + x < tp.toNat + 24 * i + 24)
      omega
    · have := word8 hA hl (i := 0) (o := 0) hg.1 rfl
      rw [show NativeRustcX64.Sym.eval _ (.var (1000 + 680)) = _ from f680, tl] at this
      rwa [show tp + BitVec.ofNat 64 (24 * i) = tp + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm]
    · have := word8 hA hl (i := 0) (o := 8) hg.2.1 rfl
      rw [HeapWalk.shift_add] at this
      exact this
    · have := word8 hA hl (i := 0) (o := 16) hg.2.2 rfl
      rw [HeapWalk.shift_add, show NativeRustcX64.Sym.eval _ (.var 28) = BitVec.ofNat 64 lm from rfl, tl] at this
      exact this
  refine mid_walk8 H hAr hM hS hp y07 hA hE hO hpc (us := [680, 72, 96]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨hax, h10, h11, h13, hbp, hbx, hdx, hdi, trivial⟩ trivial ⟨?_, trivial⟩ trivial
    ⟨trivial, trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
  · refine (pv_add (a := .var 21) (E := E) (i := 0) (p0 tp) (nv_mul (nv_add v22 (nv_mul v22 2)) 8) (n := 24 * i) (by omega)).trans ?_
    show _ = E.base 1 + 0#64
    rw [b1, BitVec.add_zero]
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := next hl rfl rfl rfl ⟨rfl, rfl, rfl⟩
    refine cont st' a1 a2 a3 a4 a5 (leaf_reg hl (v := .var 20) rfl) (leaf_reg hl (v := .var 23) rfl) a6 hr' (.inr ⟨isT q hl.2.1.1, hl.2.2, ?_, (leaf_reg hl (v := .var (1000 + 96)) rfl).trans f96⟩)
    rw [leaf_reg hl (v := .var (1000 + 72)) rfl]
    exact fr8 hA hl (o := 72) (v := .var (1000 + 72)) rfl
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := next hl rfl rfl rfl ⟨rfl, rfl, rfl⟩
    have hc := isF q hl.2.1.1
    exact cont st' a1 a2 a3 a4 a5 (leaf_reg hl (v := .var 20) rfl) (leaf_reg hl (v := .var 23) rfl) a6 hr' (.inl ⟨by omega, hl.2.2, leaf_reg hl (v := .var 21) rfl, (leaf_reg hl rfl).trans i1, leaf_reg hl (v := .var 24) rfl, leaf_reg hl (v := .var 25) rfl⟩)

end

end

end ProverAsm.Whir.Rec.OpenFirst
