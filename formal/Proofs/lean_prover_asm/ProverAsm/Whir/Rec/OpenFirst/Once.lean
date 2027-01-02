module

public import ProverAsm.Whir.Rec.OpenFirst.Local
public import ProverAsm.Whir.Rec.OpenFirst.Groups
public import ProverAsm.Whir.Rec.OpenFirst.LocalClimb
import ProverAsm.Whir.Rec.OpenFirst.FillRow
public import ProverAsm.Whir.Rec.OpenFirst.Order.Inline
public import ProverAsm.Whir.Rec.Kit.Memcpy
public import ProverAsm.Whir.Rec.Kit.WideWalk
public import ProverAsm.Whir.Rec.Rounds.FreeWalk
public import ProverAsm.Whir.Rec.OpenFirst.LeafWalks
import all ProverAsm.Whir.Rec.OpenFirst.LeafWalks
import ProverX64V3Clmul.Whir.Open.HeapWalk.Block
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The openings of level 0: the opened leaves, each once

`once_sorted`: from directive 3725, where the local tree is built, to directive 3754, where a new block has the opened leaves in ascending order, each once (`OnceAt`). Or the block was refused.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit
open ProverAsm.Whir.Rec.OpenFirst.Order (sortedOnce)
open ProverAsm.Model.Merkle (flatStart)
open ProverAsm.Whir.Rec.Rounds (gh toNat64 wide_w off_stack)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.Whir.Open.HeapWalk (isT isF)

set_option linter.unusedSectionVars false

@[expose] public section

/-- **Directive 3754, block `_582`: the opened leaves are sorted**, in the buffer `sp`. RDI is their number, RBP the buffer, RBX the codeword's tag, which the frame has at 72. -/
structure OnceAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp' tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 mQ : MachineData) (own : List (BitVec 64 × Nat))
    (qs : List Nat) (v2 : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (gp rp vp wp lp sp : BitVec 64) (gc rc wc : Nat) (m : MachineData) : Prop where
  since : Since rt S σ T pool wp' tb cell sc a m0 mQ own ((sp, 8 * qs.length) :: (localBs a qs lp ++ openBs qs wp vp rp gp wc rc gc)) recFrame σ' lines m
  stay : Stay a m0 qs v2 gp rp vp gc rc m
  groups : GroupVec a m0 qs wp wc m
  rowsPtr : FrWord m0 224 rp.toNat m
  rowsLen : FrWord m0 560 (rowWordsOf a.nLanes * (leaves a qs).length) m
  row : FrWord m0 16 (rowWordsOf a.nLanes) m
  n : FrWord m0 440 (leaves a qs).length m
  nodesPtr : FrWord m0 168 lp.toNat m
  nodesLen : FrWord m0 120 (flatStart (leaves a qs).length (cutOf (dom a))) m
  nodes : LocalAt a qs lp m.dmem
  size : FrWord m0 520 (2 ^ dom a) m
  list : UsizesAt m.dmem sp (sortedOnce qs)
  rbp : reg m .rbp = sp
  rdi : (reg m .rdi).toNat = (sortedOnce qs).length
  rbx : FrWord m0 72 (reg m .rbx).toNat m

/-- The ranges of the frame that the stretch may write. -/
def onceL : List (Nat × Nat) := [(0, 8), (40, 48), (96, 104), (520, 528)]

end

public section

section
variable [Host] {rt : Runtime} {S Sr Sm So : Nat} {σ σ1 : RtState} {T : Nat} {pool wp' tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 mQ : MachineData} {own : List (BitVec 64 × Nat)} {k : Nat} {qs : List Nat} {v2 gc rc wc qc : Nat} {qp gp rp vp wp lp : BitVec 64} {lines : Nat → BitVec 64 × Nat} {s0 st : MachineState}

theorem sortedOnce_one (q : Nat) : sortedOnce [q] = [q] := by simp [sortedOnce, ProverAsm.Model.Merkle.dedupAdjacent]

theorem popcnt_pow : ∀ d < 64, UnOp.apply .popcnt .W64 (BitVec.ofNat 64 (2 ^ d)) = 1 := by decide +kernel

/-- The refused block of 9379. -/
theorem refused_copy (hp : Placed recCode k) (hS8 : recFrame + 8 ≤ S) {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} (H : Home rt S σ T pool wp' tb cell sc blocks ps m0) (hAr : Args σ T pool wp' tb cell sc blocks ps m0 8)
    (hk : CallKept rt S σ T pool wp' tb cell sc recFrame blocks ps m0 σ1 lines own st.data) (hpc : st.pc = Host.addrOf (k + 9379)) (hr : Reaches s0 st)
    {Q : MachineState → Prop} (cont : ∀ st', RefusedExit st' → Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hM := Mid.start (L := []) (R := []) hk
  have hA : Mid8At m0 [] t79 (mg m0 st.data [] [] []) := rfl
  refine mid_walk8 H hAr hM hS8 hp x79 hA extra_nil .nil hpc (us := []) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl trivial trivial trivial trivial ⟨rfl, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, trivial⟩
  refine cont st' (.inl ⟨hl.2.2.1, ?_⟩) hr'
  rw [leaf_reg hl (v := .lit 8) rfl]
  exact (show BitVec.ofNat 64 8 ≠ 0 by decide)

/-- From the end of `dedup` to directive 3754. -/
theorem sorted_end (hp : Placed recCode k) (hS8 : recFrame + 8 ≤ S) {blocks : List (BitVec 64 × Nat)} {ps sp : BitVec 64} {own1 : List (BitVec 64 × Nat)} (H : Home rt S σ T pool wp' tb cell sc blocks ps m0)
    (hAr : Args σ T pool wp' tb cell sc blocks ps m0 8) (hk : CallKept rt S σ T pool wp' tb cell sc recFrame blocks ps m0 σ1 lines own1 st.data) (hpc : st.pc = Host.addrOf (k + 7102)) (hbp : reg st.data .rbp = sp) (hr : Reaches s0 st)
    {Q : MachineState → Prop} (cont : ∀ st', st'.pc = Host.addrOf (k + 3754) → CallKept rt S σ T pool wp' tb cell sc recFrame blocks ps m0 σ1 lines own1 st'.data → FrSame m0 recFrame (recFrame + 8 + 8) [] st.data.dmem st'.data.dmem →
      OwnSame ((ps, proverStateBytes) :: own1) st.data.dmem st'.data.dmem → reg st'.data .rbp = sp → reg st'.data .rdi = reg st.data .rdi → FrWord m0 72 (reg st'.data .rbx).toNat st'.data → reg st'.data .r14 = reg st.data .r14 → Reaches s0 st' → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  have hM := Mid.start (L := []) (R := (ps, proverStateBytes) :: own1) hk
  obtain ⟨rv, hrv⟩ : ∃ rv, rv = reg st.data .rdi := ⟨_, rfl⟩
  have hA : Mid8At m0 [] t102 (mg m0 st.data [] [rv, sp] []) := rfl
  refine mid_walk8 H hAr hM hS8 hp x102 hA extra_nil .nil hpc (us := [72, 7824]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨hrv.symm, hbp, trivial⟩ trivial trivial trivial ⟨trivial, trivial⟩ hr
    ⟨fun st' hl hr' ↦ ?_, trivial⟩
  obtain ⟨hM7, -⟩ := mid_leaf8 (f' := recFrame) (o := 8) (lim := []) H hAr hM hS8 hA extra_nil .nil (fun b hb ↦ List.mem_cons.mp hb) hl rfl (by decide) rfl rfl trivial
  refine cont st' hl.2.2 hM7.kept hM7.frame hM7.same (leaf_reg hl (v := .var 19) rfl) ((leaf_reg hl (v := .var 18) rfl).trans hrv) ?_ hM7.r14 hr'
  rw [leaf_reg hl (v := .var 1072) rfl]
  exact fr8 hA hl (o := 72) (v := .var 1072) rfl

theorem site_copy : (3736, some rustAllocLabel) ∈ callsIn recCode 0 recCode.length := by decide +kernel

/-- Numbers whose bytes are copied. -/
theorem usizes_copied {d d' : DataMem} {p q : BitVec 64} {xs : List Nat} (hb : BytesAt d' p (NativeRustcX64.bytesOf d q (8 * xs.length))) (hm : Mapped d q (8 * xs.length)) (hw : NoWrap p (8 * xs.length)) (h : UsizesAt d q xs) :
    UsizesAt d' p xs := by
  have e : ∀ j < 8 * xs.length, d'.get? (p + BitVec.ofNat 64 j) = d.get? (q + BitVec.ofNat 64 j) := fun j hj ↦ by
    have h1 := hb j (by simpa [NativeRustcX64.bytesOf] using hj)
    have h2 := hm j hj
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h2
    rw [h1, hx]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    rw [hx]
    rfl
  refine ⟨hw, fun i hi ↦ ?_⟩
  have h1 := ProverAsm.Bus.X64.wordAt_of_usizeAt (h.2 i hi)
  have hlt := h1.2 ▸ ProverX64V3Clmul.Whir.Open.word_lt d (off q (8 * i))
  have e' : ∀ t < 8, d'.get? (off p (8 * i) + BitVec.ofNat 64 t) = d.get? (off q (8 * i) + BitVec.ofNat 64 t) := fun t ht ↦ by
    unfold off
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact e _ (by omega)
  exact ProverAsm.Bus.X64.usizeAt_of_wordAt ⟨fun t ht ↦ by rw [e' t ht]; exact h1.1 t ht, (ProverX64V3Clmul.Whir.Open.HeapWalk.word_moved e').trans h1.2⟩ (by omega)

/-- A list of numbers in a block that stays. -/
theorem usizes_stay {d d' : DataMem} {p : BitVec 64} {c : Nat} {xs : List Nat} {R : List (BitVec 64 × Nat)} (h : UsizesAt d p xs) (hs : OwnSame R d d') (hb : (p, c) ∈ R) (hc : 8 * xs.length ≤ c) : UsizesAt d' p xs :=
  ⟨h.1, fun i hi ↦ by
    have h1 := ProverAsm.Bus.X64.wordAt_of_usizeAt (h.2 i hi)
    have hlt := h1.2 ▸ ProverX64V3Clmul.Whir.Open.word_lt d (off p (8 * i))
    refine ProverAsm.Bus.X64.usizeAt_of_wordAt (h1.of_agree fun t ht ↦ hs _ hb _ ?_) (by omega)
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega)⟩

set_option maxHeartbeats 1000000 in
/-- **The opened leaves are sorted, each once.** -/
theorem once_sorted (hp : Placed recCode k) (halloc : RustAllocSpec rt Sr) (hSr0 : Sr + (recFrame + 16) ≤ S) (hmc : MemcpySpec rt Sm) (hSm : Sm + (recFrame + 8) ≤ S) (hsort : ProverX64V3Clmul.Whir.Sorts.UsizeSpec rt So)
    (hSo : So + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp' tb cell sc a W m0) (hI : RecImage S σ T pool wp' tb cell sc a m0) (htb : sc.tbs 0 = tb) (hC : OpenCx a m0 mQ own qp qc qs)
    (hT : TreeAt rt S σ T pool wp' tb cell sc a m0 mQ own qp qs v2 σ1 lines gp rp vp wp lp gc rc wc st.data) (hpc : st.pc = Host.addrOf (k + 3725)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (Reaches s0 st' ∧ st'.pc = Host.addrOf (k + 3754) ∧ ∃ σ' sp, OnceAt rt S σ T pool wp' tb cell sc a m0 mQ own qs v2 σ' lines gp rp vp wp lp sp gc rc wc st'.data) ∨
      StageStop (recStage k) s0 st') st := by
  have hfr : recFrame = 7816 := rfl
  have hSr : Sr + (recFrame + 8) ≤ S := by omega
  have hS8 : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨d1, d2, -⟩ := dom_facts hE
  obtain ⟨own1, hown1⟩ : ∃ o, o = (localBs a qs lp ++ openBs qs wp vp rp gp wc rc gc) ++ own := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = qs.length := ⟨_, rfl⟩
  have hn0 : 0 < n := hn ▸ List.length_pos_iff.mpr hC.some
  have hn1 : n ≤ 1000 := hn ▸ hC.few
  have hk : CallKept rt S σ T pool wp' tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ1 lines own1 st.data := hown1 ▸ hT.since.kept
  have hR1 : ∀ b ∈ (a.ps, proverStateBytes) :: own1, b = (a.ps, proverStateBytes) ∨ b ∈ own1 := fun b hb ↦ List.mem_cons.mp hb
  obtain ⟨hq1, hq2, hq3, -⟩ := hC.queries
  have hqo : (qp, qc) ∈ own1 := hown1 ▸ List.mem_append_right _ hq1
  have hqs : UsizesAt st.data.dmem qp qs := usizes_stay hq3 hT.since.same (List.mem_cons_of_mem _ hq1) hq2
  -- What a state at 3754 needs.
  have finish : ∀ (st' : MachineState) (σ' : RtState) (sp : BitVec 64), st'.pc = Host.addrOf (k + 3754) → CallKept rt S σ T pool wp' tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines ((sp, 8 * n) :: own1) st'.data →
      FrSame m0 recFrame (recFrame + 8 + 8) onceL st.data.dmem st'.data.dmem → OwnSame ((a.ps, proverStateBytes) :: own1) st.data.dmem st'.data.dmem → FrWord m0 520 (2 ^ dom a) st'.data → UsizesAt st'.data.dmem sp (sortedOnce qs) →
      reg st'.data .rbp = sp → (reg st'.data .rdi).toNat = (sortedOnce qs).length → FrWord m0 72 (reg st'.data .rbx).toNat st'.data → reg st'.data .r14 = reg st.data .r14 → Reaches s0 st' →
      Eventually (step1 Host.exe) (fun st' ↦ (Reaches s0 st' ∧ st'.pc = Host.addrOf (k + 3754) ∧ ∃ σ' sp, OnceAt rt S σ T pool wp' tb cell sc a m0 mQ own qs v2 σ' lines gp rp vp wp lp sp gc rc wc st'.data) ∨
        StageStop (recStage k) s0 st') st' := fun st' σ' sp e1 e2 e3 e4 e5 e6 e7 e8 e9 e11 e10 ↦ by
    rw [hown1, hn] at e2
    rw [hown1] at e4
    have kw : ∀ {o v : Nat}, FrWord m0 o v st.data → clear onceL o = true → o + 8 ≤ recFrame + 8 + 8 → FrWord m0 o v st'.data := fun hw hc ho ↦ e3.frWord hw hc ho
    refine .done _ (.inl ⟨e10, e1, σ', sp, ⟨⟨e2, (hT.since.frame.trans e3).mono (by decide), hT.since.same.trans (e4.sub fun b hb ↦ ?_)⟩, hT.stay.keep e3 (by decide) e4 (by simp [openBs]) (by simp [openBs]) (by simp [openBs]) e11,
      hT.groups.keep e3 (by decide) e4 (by simp [openBs]), kw hT.live.rowsPtr (by decide) (by decide), kw hT.live.rowsLen (by decide) (by decide), kw hT.live.row (by decide) (by decide), kw hT.live.n (by decide) (by decide),
      kw hT.nodesPtr (by decide) (by decide), kw hT.nodesLen (by decide) (by decide), fun l hl i hi ↦ ?_, e5, e6, e7, e8, e9⟩⟩)
    · exact (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hb)
    · obtain ⟨v, hv, hb⟩ := hT.nodes l hl i hi
      refine ⟨v, hv, fun t ht ↦ ?_⟩
      rw [← hb t ht]
      have hc0 : cutOf (dom a) ≠ 0 := by omega
      have ht' : t < 32 := by rwa [NativeProver.Transcript.length_digestBytes] at ht
      have hc4 : cutOf (dom a) = 4 := ((cut_cases a).resolve_left fun h ↦ hc0 h.1).1
      have hfl := climb_before (n := (leaves a qs).length) (g := (groupsOf a qs).length) (l := l) (t := 3) (by rw [leaves_length, hc4]; omega) (by omega) (by decide)
      rw [show 3 + 1 = cutOf (dom a) from hc4.symm] at hfl
      refine e4 (lp, 32 * flatStart (leaves a qs).length (cutOf (dom a))) (by simp [localBs, hc0]) _ ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_lt' (by omega)
  -- The check of the codeword's length, and the block for the copy.
  have hM := Mid.start (L := onceL) (R := (a.ps, proverStateBytes) :: own1) hk
  let rs : List (BitVec 64) := [BitVec.ofNat 64 n]
  have hA : Mid8At m0 [] t25 (mg m0 st.data [] rs []) := rfl
  let E0 := t25.envAt k (mg m0 st.data [] rs []) st.data
  have gs := gvw (A := t25) (es := []) (rs := rs) (ws := []) (d := st.data) (k := k) hT.stay.leafs
  have q1 : (SBool.not (.cmp .eq .W32 (.un .popcnt .W64 (.var 2656)) (.lit 1))).eval E0 = false := by
    show (!CmpOp.apply .eq .W32 (UnOp.apply .popcnt .W64 ((NativeRustcX64.Sym.var (1000 + 1656)).eval E0)) 1) = false
    rw [gs, popcnt_pow _ (by omega)]
    decide
  have q2 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 18) (.var 18)) (.lit 0)).eval E0 = false := by
    have := nv_eq (E := E0) (nv_self (show (NativeRustcX64.Sym.var 18).eval E0 = BitVec.ofNat 64 n from rfl)) (nv_lit 0) (by omega) (by decide)
    rw [this]
    exact decide_eq_false (by omega)
  refine mid_walk8 H hAr hM hS8 hp x25 hA extra_nil .nil hpc (us := [1656]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl
    ⟨BitVec.eq_of_toNat_eq (by rw [hT.rbp, ← hn]; exact (toNat64 (by omega)).symm), trivial⟩ trivial trivial trivial ⟨trivial, trivial, rfl, trivial⟩ hr
    ⟨fun st1 hl1 _ ↦ absurd (hl1.2.1.1.symm.trans q1) (by decide), fun st1 hl1 _ ↦ absurd (hl1.2.1.1.symm.trans q2) (by decide), fun st1 hl1 hr1 ↦ ?_, trivial⟩
  obtain ⟨hM1, -⟩ := mid_leaf8 (f' := recFrame + 8) (o := 0) (lim := [(0, 0, 8), (0, 528, 536)]) H hAr hM hS8 hA extra_nil .nil hR1 hl1 rfl (by omega) rfl rfl ⟨.inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, trivial⟩
  obtain ⟨hM1', -⟩ := mid_leaf8 (f' := recFrame + 8) (o := 0) (lim := [(0, 0, 8), (0, 528, 536)]) H hAr (Mid.start (L := [(520, 528)]) (R := (a.ps, proverStateBytes) :: own1) hk) hS8 hA extra_nil .nil hR1 hl1 rfl (by omega) rfl rfl
    ⟨.inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, trivial⟩
  have hk1 := hM1.kept
  have w520 : FrWord m0 520 (2 ^ dom a) st1.data := by
    have := fr8 hA hl1 (o := 520) (v := .var 2656) rfl
    rwa [show (NativeRustcX64.Sym.var 2656).eval (t25.envAt k (mg m0 st.data [] rs []) st.data) = _ from gs, toNat64 (Nat.pow_lt_pow_right (by decide) (by omega))] at this
  have e8 : (NativeRustcX64.Sym.bin .mul .W64 (.var 18) (.lit 8)).eval E0 = BitVec.ofNat 64 (8 * n) := (nv_mul (a := .var 18) (x := n) rfl 8).trans (by rw [Nat.mul_comm])
  have hdiN : (reg st1.data .rdi).toNat = 8 * n := by rw [leaf_reg hl1 rfl, e8, toNat64 (by omega)]
  have hsi1 : (reg st1.data .rsi).toNat = 8 := by rw [leaf_reg hl1 (v := .lit 8) rfl]; rfl
  refine lib_step (halloc σ1) hl1.2.2.1 ⟨hk1.rtPre H (by omega) hSr, by rw [hdiN]; omega, by rw [hsi1]; exact ⟨3, rfl⟩, hk1.rule H (by decide) (by omega)⟩ hr1 fun st2 hpc2 hsp2 hq2 hr12 hr2 ↦ ?_
  have hret2 : retOf st1.data = Host.addrOf (k + (3736 + 1)) := hl1.2.2.2
  obtain ⟨⟨σ2, hal⟩, hdf2⟩ := hq2
  rw [hdiN, hsi1] at hal
  obtain ⟨hf2, hs2, hsv2, hcase⟩ := alloc_back H hAr hk1 (by omega) hSr hal hdf2 (ProverAsm.Whir.Rec.OpenLater.rsp_ret hk1.rsp hsp2)
  have hpc2' := hpc2
  rw [hret2] at hpc2
  obtain ⟨sp, hsp⟩ : ∃ sp, sp = reg st2.data .rax := ⟨_, rfl⟩
  rw [← hsp] at hcase
  have rbp2 : reg st2.data .rbp = BitVec.ofNat 64 n := (hsv2 .rbp rfl).trans (leaf_reg hl1 (v := .var 18) rfl)
  have rbx2 : reg st2.data .rbx = BitVec.ofNat 64 (8 * n) := (hsv2 .rbx rfl).trans ((leaf_reg hl1 rfl).trans e8)
  have F2 : FrSame m0 recFrame (recFrame + 8 + 8) onceL st.data.dmem st2.data.dmem := (hM1.frame.trans hf2).mono (by decide)
  have O2 : OwnSame ((a.ps, proverStateBytes) :: own1) st.data.dmem st2.data.dmem := hM1.same.trans hs2
  have y40 : FrWord m0 40 qp.toNat st2.data := (hM1'.frame.trans hf2).frWord hT.live.queries (by decide) (by decide)
  have y520 : FrWord m0 520 (2 ^ dom a) st2.data := hf2.frWord w520 (by decide) (by decide)
  obtain ⟨g, hg⟩ : ∃ g, g = gh (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [gotAddr "memcpy", sp, BitVec.ofNat 64 n, BitVec.ofNat 64 (8 * n), qp] := ⟨_, rfl⟩
  have hA2 : WideAt m0 recFrame [(gotAddr "memcpy", 8)] t37 g := by rw [hg]; rfl
  have b1 : ∀ {d : MachineData}, (t37.envAt k g d).base 1 = gotAddr "memcpy" := fun {d} ↦ wide_base' (i := 0) (r := (gotAddr "memcpy", 8)) hA2 rfl
  have v19 : (NativeRustcX64.Sym.var 19).eval (t37.envAt k g st2.data) = sp := by rw [hg]; rfl
  have v20 : (NativeRustcX64.Sym.var 20).eval (t37.envAt k g st2.data) = BitVec.ofNat 64 n := by rw [hg]; rfl
  have v21 : (NativeRustcX64.Sym.var 21).eval (t37.envAt k g st2.data) = BitVec.ofNat 64 (8 * n) := by rw [hg]; rfl
  have v22 : (NativeRustcX64.Sym.var 22).eval (t37.envAt k g st2.data) = qp := by rw [hg]; rfl
  have walk37 : ∀ {own' : List (BitVec 64 × Nat)}, CallKept rt S σ T pool wp' tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ2 lines own' st2.data → ∀ {R : MachineState → Prop} {s1 : MachineState}, Reaches s1 st2 →
      AllOf (fun lf : Leaf ↦ ∀ st', lf.Holds (t37.envAt k g st2.data) k st' → Reaches s1 st' → Eventually (step1 Host.exe) R st')
        [⟨[(.cmp .eq .W64 (.bin .and .W64 (.var 19) (.var 19)) (.lit 0), true)], x37.S0, .at 9379⟩, ⟨[(.cmp .eq .W64 (.bin .and .W64 (.var 19) (.var 19)) (.lit 0), false)], x37.S1, .call "memcpy" 3745⟩] →
      Eventually (step1 Host.exe) R st2 := fun {own'} hk' {R s1} hr' hc ↦ by
    obtain ⟨hEx, hgw⟩ := got_region H hk' (l := "memcpy") (by decide)
    refine wide_walk H hk' hS8 hp x37 hA2 hEx hpc2 (fun p hp' ↦ ?_) (fun w hw ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
      ⟨trivial, rfl, trivial⟩ hr' hc
    · have hp' : p ∈ [(Reg64.rsp, NativeRustcX64.Sym.ptr 0 8), (.rax, .var 19), (.rbp, .var 20), (.rbx, .var 21)] := hp'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl
      · refine hk'.rsp.trans ((wide_ptr hA2 0).trans ?_).symm
        simp [slot]
      · exact hsp.symm.trans v19.symm
      · exact rbp2.trans v20.symm
      · exact rbx2.trans v21.symm
    · have hw : w ∈ [fw 40 (.var 22), ⟨1, 0, 8, .label "memcpy"⟩] := hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact wide_w hA2 (by rw [v22]; exact y40)
      · refine ⟨rfl, ?_⟩
        show WordAt _ ((t37.envAt k g st2.data).base 1 + _) 8 _
        rw [b1]
        exact hgw
    · obtain rfl := List.mem_singleton.mp (show p ∈ [("memcpy@GOTPCREL", 1)] from hp')
      exact b1
  have qz : ∀ {c : Bool}, (SBool.cmp .eq .W64 (.bin .and .W64 (.var 19) (.var 19)) (.lit 0)).eval (t37.envAt k g st2.data) = c → (c = true ↔ sp = 0) := fun {c} hc ↦ by
    rw [← hc]
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((NativeRustcX64.Sym.var 19).eval (t37.envAt k g st2.data)) ((NativeRustcX64.Sym.var 19).eval (t37.envAt k g st2.data))) 0 = true ↔ _
    rw [v19, and_same]
    simp [CmpOp.apply, low, Width.bits]
  rcases hcase with ⟨h0, hk2⟩ | ⟨h0, -, hno, hk2⟩
  · refine walk37 hk2 (.refl st2) ⟨fun st3 hl3 hr3 ↦ ?_, fun st3 hl3 _ ↦ absurd ((qz hl3.2.1.1).mpr h0) (by decide), trivial⟩
    obtain ⟨hk3, -, -⟩ := wide_leaf (f' := recFrame) (o := 8) (lim := []) H hAr hk2 (by omega) hS8 hA2 (got_region H hk2 (l := "memcpy") (by decide)).1 hl3 rfl (by omega) rfl fun _ h ↦ absurd h List.not_mem_nil
    exact refused_copy hp hS8 H hAr hk3 hl3.2.2 hr3 fun st4 hx hr4 ↦ .done _ (.inr (rec_lib (fails := (· = 0)) site_copy rfl hr1 hl1.2.2.1 hret2 hr12 hpc2' hsp2 (hsp ▸ h0) hr4 hx))
  refine walk37 hk2 hr2 ⟨fun st3 hl3 _ ↦ absurd ((qz hl3.2.1.1).mp rfl) h0, fun st3 hl3 hr3 ↦ ?_, trivial⟩
  obtain ⟨hk3, hf3, hx3⟩ := wide_leaf (f' := recFrame + 8) (o := 0) (lim := [(0, 0, 8)]) H hAr hk2 (by omega) hS8 hA2 (got_region H hk2 (l := "memcpy") (by decide)).1 hl3 rfl (by omega) rfl fun p hp' ↦ by
    obtain rfl := List.mem_singleton.mp hp'
    exact .inl ⟨rfl, by decide⟩
  have hs3 : OwnSame ((a.ps, proverStateBytes) :: (sp, 8 * n) :: own1) st2.data.dmem st3.data.dmem := ownSame_off (fun q hq ↦ hx3 q hq fun p hp' i r e ↦ by
    obtain rfl := List.mem_singleton.mp hp'
    cases e) (off_stack H hk2)
  have O3 : OwnSame ((a.ps, proverStateBytes) :: own1) st.data.dmem st3.data.dmem := O2.trans (hs3.sub fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
  refine memcpy_step hmc H hAr hk3 (by decide) (by decide) hSm hl3.2.2.1 hr3 ((leaf_reg hl3 rfl).trans v19) ((leaf_reg hl3 rfl).trans v22) (by rw [leaf_reg hl3 rfl, v21, toNat64 (by omega)]) hqo (by omega) fun st4 hpc4 hk4 hb4 hf4 hs4 hsv4 hr4 ↦ ?_
  rw [hl3.2.2.2] at hpc4
  have F4 : FrSame m0 recFrame (recFrame + 8 + 8) onceL st.data.dmem st4.data.dmem := ((F2.trans hf3).trans hf4).mono (by decide)
  have O4 := O3.trans hs4
  have y520' : FrWord m0 520 (2 ^ dom a) st4.data := (hf3.trans hf4).frWord y520 (by decide) (by decide)
  have hlq := hk3.la.2.2 _ (hk3.own.live _ (List.mem_cons_of_mem _ hqo))
  have hls := hk4.la.2.2 _ (hk4.own.live _ List.mem_cons_self)
  have hq3' : UsizesAt st3.data.dmem qp qs := usizes_stay hqs O3 (List.mem_cons_of_mem _ hqo) hq2
  have hl4 : UsizesAt st4.data.dmem sp qs := usizes_copied (hn ▸ hb4) (fun i hi ↦ hlq.1 i (Nat.lt_of_lt_of_le hi hq2)) (hn ▸ hls.2.1) hq3'
  have rbp4 : reg st4.data .rbp = sp := (hsv4 .rbp rfl).trans ((leaf_reg hl3 rfl).trans v19)
  have r124 : reg st4.data .r12 = BitVec.ofNat 64 n := (hsv4 .r12 rfl).trans ((leaf_reg hl3 rfl).trans v20)
  have r144 : reg st4.data .r14 = reg st.data .r14 := (hsv4 .r14 rfl).trans ((leaf_reg hl3 (v := .reg .r14) rfl).trans ((hsv2 .r14 rfl).trans hM1.r14))
  -- One query, or the sort.
  have hM4 := Mid.start (L := onceL) (R := (a.ps, proverStateBytes) :: own1) hk4
  have hR4 : ∀ b ∈ (a.ps, proverStateBytes) :: own1, b = (a.ps, proverStateBytes) ∨ b ∈ (sp, 8 * n) :: own1 := fun b hb ↦ (hR1 b hb).imp_right (List.mem_cons_of_mem _)
  let rs4 : List (BitVec 64) := [BitVec.ofNat 64 n, sp]
  have hA4 : Mid8At m0 [] t45 (mg m0 st4.data [] rs4 []) := rfl
  have q4 := nv_not (nv_eq (E := t45.envAt k (mg m0 st4.data [] rs4 []) st4.data) (a := .var 18) (x := n) rfl (nv_lit 1) (by omega) (by decide))
  refine mid_walk8 H hAr hM4 hS8 hp x45 hA4 extra_nil .nil hpc4 (us := [72]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨r124, rbp4, trivial⟩ trivial trivial trivial ⟨trivial, trivial, trivial⟩ hr4
    ⟨fun st5 hl5 hr5 ↦ ?_, fun st5 hl5 hr5 ↦ ?_, trivial⟩
  · have hne := isT q4 hl5.2.1.1
    obtain ⟨hM5, -⟩ := mid_leaf8 (f' := recFrame) (o := 8) (lim := []) H hAr hM4 hS8 hA4 extra_nil .nil hR4 hl5 rfl (by omega) rfl rfl trivial
    have hM5' := mid_leaf8 (f' := recFrame) (o := 8) (lim := []) H hAr (Mid.start (L := onceL) (R := (a.ps, proverStateBytes) :: (sp, 8 * n) :: own1) hk4) hS8 hA4 extra_nil .nil (fun b hb ↦ List.mem_cons.mp hb) hl5 rfl (by omega) rfl rfl trivial
    have F5 : FrSame m0 recFrame (recFrame + 8 + 8) onceL st.data.dmem st5.data.dmem := (F4.trans hM5.frame).mono (by decide)
    have O5 := O4.trans hM5.same
    have w80 : FrWord m0 80 qs.length st5.data := F5.frWord hT.stay.count (by decide) (by decide)
    have y5 : FrWord m0 520 (2 ^ dom a) st5.data := by
      have := fr8 hA4 hl5 (o := 72) (v := .var 1072) rfl
      exact (mid_leaf8 (f' := recFrame) (o := 8) (lim := []) H hAr (Mid.start (L := []) (R := (a.ps, proverStateBytes) :: own1) hk4) hS8 hA4 extra_nil .nil hR4 hl5 rfl (by omega) rfl rfl trivial).1.frame.frWord y520' (by decide) (by decide)
    have hl5' : UsizesAt st5.data.dmem sp qs := usizes_stay hl4 hM5'.1.same (List.mem_cons_of_mem _ List.mem_cons_self) (by omega)
    refine Order.sort_leaves (S0 := So) hp hsort hSo H hAr (hn ▸ hM5.kept) (by omega) hl5.2.2 (leaf_reg hl5 (v := .var 19) rfl) hl5' w80 hr5 fun st6 σ6 hpc6 hk6 rbp6 rdi6 hl6 hle6 hf6 hs6 r146 hr6 ↦ ?_
    rw [← hn] at hk6
    have F6 : FrSame m0 recFrame (recFrame + 8 + 8) onceL st.data.dmem st6.data.dmem := (F5.trans hf6).mono (by decide)
    have O6 := O5.trans hs6
    have y6 : FrWord m0 520 (2 ^ dom a) st6.data := hf6.frWord y5 (by decide) (by decide)
    refine sorted_end hp hS8 H hAr hk6 hpc6 rbp6 hr6 fun st7 hpc7 hk7 hf7 hs7 rbp7 rdi7 w7 r147 hr7 ↦ ?_
    exact finish st7 σ6 sp hpc7 hk7 ((F6.trans hf7).mono (by decide)) (O6.trans (hs7.sub fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)))
      (hf7.frWord y6 (by decide) (by decide)) (usizes_stay hl6 hs7 (List.mem_cons_of_mem _ List.mem_cons_self) (by omega)) rbp7 ((congrArg BitVec.toNat rdi7).trans rdi6) w7 (r147.trans (r146.trans (hM5.r14.trans r144))) hr7
  · have he : n = 1 := not_not.mp (isF q4 hl5.2.1.1)
    obtain ⟨hM5, -⟩ := mid_leaf8 (f' := recFrame) (o := 8) (lim := []) H hAr (Mid.start (L := []) (R := (a.ps, proverStateBytes) :: (sp, 8 * n) :: own1) hk4) hS8 hA4 extra_nil .nil (fun b hb ↦ List.mem_cons.mp hb) hl5 rfl (by omega) rfl rfl trivial
    obtain ⟨q, hq⟩ : ∃ q, qs = [q] := List.length_eq_one_iff.mp (hn ▸ he)
    have hso : sortedOnce qs = qs := by rw [hq]; exact sortedOnce_one q
    refine finish st5 σ2 sp hl5.2.2 hM5.kept ((F4.trans hM5.frame).mono (by decide)) (O4.trans (hM5.same.sub fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)))
      (hM5.frame.frWord y520' (by decide) (by decide)) ?_ (leaf_reg hl5 (v := .var 19) rfl) ?_ ?_ (hM5.r14.trans r144) hr5
    · rw [hso]
      exact usizes_stay hl4 hM5.same (List.mem_cons_of_mem _ List.mem_cons_self) (by omega)
    · rw [leaf_reg hl5 (v := .lit 1) rfl, hso, ← hn, he]
      rfl
    · rw [leaf_reg hl5 (v := .var 1072) rfl]
      exact fr8 hA4 hl5 (o := 72) (v := .var 1072) rfl

end

end

#guard_axioms once_sorted

end ProverAsm.Whir.Rec.OpenFirst
