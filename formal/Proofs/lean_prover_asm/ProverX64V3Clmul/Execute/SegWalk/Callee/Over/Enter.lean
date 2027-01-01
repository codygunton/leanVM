module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Body
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.SeedProbe
public import ProverAsm.Runtime.X64.CallRule

/-!
# `Segment::over` (x86-64): from the entry to the seeds

- `entry_stage` (`0` to `37`): the pushes, the flags, `abandoned |= foreign`, the hash.
- `probe_stage` (`37` to `201` or `70`): the overlay's probe.
- `miss_stage` (`70` to `81` or `133`): room for one more entry, `reserve_rehash` called when there
  is none; the seeds' probe only when there are seeds.
- `exit_stage` (`201`): the cell's address, the pops, the return.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.Over

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Segments (foldHash SegMem)
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegmentOver
open ProverX64V3Clmul.Execute.SegWalk (base_off)
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt)
open ProverX64V3Clmul.Hints (inRange_off0)
open ProverX64V3Clmul.Execute.WalkMem.Spread (onesL)

@[expose] public section

/-- The seeds' probe, about to start. -/
def SeedStart (c : OCtx) (sc : BitVec 64) (t : ProverAsm.Model.Segments.RawTable Cell) (x : Nat)
    (m : MachineData) : Prop :=
  SeedProbeAt c.E c.F c.a sc t x m ∧ (reg m .r8).toNat &&& t.mask = foldHash x &&& t.mask ∧ reg m .rdx = 0

/-- **Room for one more entry**: at the seeds' probe, or past it when there are no seeds. -/
def Ready [Host] (k : Nat) (c : OCtx) (m0 : MachineData) (σ0 : RtState) (ctrl0 : BitVec 64) (g0 : OverG)
    (s : SegMem GPow) (x : Nat) (sc : BitVec 64) (t : ProverAsm.Model.Segments.RawTable Cell)
    (pgt : BitVec 64) (n : Nat) (ab : Bool) (st : MachineState) : Prop :=
  ∃ σ ctrl g, Run c m0 σ0 ctrl0 g0 s.seg.overlay ab σ ctrl g st.data ∧ 1 ≤ g.growth ∧
    Body c m0 s x pgt n st.data ∧
    ((st.pc = Host.addrOf (k + 133) ∧ t.items = 0) ∨
      (st.pc = Host.addrOf (k + 81) ∧ SeedStart c sc t x st.data))

end

public section

variable [Host] {k : Nat} {c : OCtx} {m0 : MachineData} {σ0 σ : RtState} {ctrl0 ctrl : BitVec 64}
  {g0 g : OverG} {s : SegMem GPow} {x : Nat} {sc : BitVec 64}
  {t : ProverAsm.Model.Segments.RawTable Cell} {pg : Nat → BitVec 64} {pgt : BitVec 64} {n : Nat}
  {ab : Bool}

omit [Host] in
theorem ofNat_toNat' (v : BitVec 64) : BitVec.ofNat 64 v.toNat = v := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The entry.** -/
theorem entry_stage (hE : c.E.Ok) (hp : Placed code k) (Φ : Fix c m0 σ0 ctrl0 g0 s x sc t pg pgt n)
    (hrsp : rspOf m0 = c.F + 176#64) (hdi : reg m0 .rdi = c.a) (hdf : m0.df = false)
    (hx : (reg m0 .rsi).toNat % 2 ^ 32 = x) :
    Eventually c.E.tr (fun st ↦ st.pc = Host.addrOf (k + 37) ∧
      Run c m0 σ0 ctrl0 g0 s.seg.overlay (s.seg.abandoned || s.foreign x) σ0 ctrl0 g0 st.data ∧
      Body c m0 s x pgt n st.data ∧ ProbeAt c.E c.F c.a ctrl0 (segO g0) x st.data ∧
      (reg st.data .r8).toNat = foldHash x ∧ reg st.data .rdx = 0) ⟨m0, Host.addrOf k⟩ := by
  have G := Φ.G
  have hB := Φ.h0.base G
  let env := oenv c.F c.a m0 [] []
  have hwf : env.WFRo := oenv_wf hB (by simp) (.inl (by simp))
  have hin : OIn c.E env := oenv_in hB (by simp) (by simp)
  have b0 : env.base 0 = c.F := oenv_base0
  have b1 : env.base 1 = c.a := oenv_base1
  have hmt : Match env entryS m0 :=
    match_ofMachine_ro (m := m0) (regions := [(c.F, 184), (c.a, 272)]) (vars := fun _ ↦ 0) (ret := 0)
      (ro := []) (sregions := [frameBytes, 272]) (known := [(.rsp, .ptr 0 176), (.rdi, .ptr 1 0)])
      (labels := []) (bounds := []) (aliases := []) ⟨rfl, rfl, trivial⟩
      ⟨hrsp, by
        show reg m0 .rdi = c.a + BitVec.ofInt 64 0
        rw [hdi, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero], trivial⟩
      trivial trivial trivial
  refine walk_exp hE hp walk_entry hwf hin (by simp [entryE, AllOf, Stop.RetOk]) (i := 0) rfl hmt
    ⟨fun S hS st1 hm _ hpc ↦ ?_, trivial⟩
  have O := OkAt.of hm hS
  -- The segment's words.
  have hw : ∀ {o k v}, WordAt m0.dmem (c.a + BitVec.ofNat 64 o) k v →
      WordAt env.mem0 (env.base 1 + BitVec.ofNat 64 o) k v := fun h ↦ b1.symm ▸ h
  have hld : ∀ {o v}, WordAt m0.dmem (c.a + BitVec.ofNat 64 o) 8 v →
      (Sym.load 1 o 8).eval env = BitVec.ofNat 64 v := fun h ↦
    ProverX64V3Clmul.Pool.Fixups.load_eval (hw h)
  have hsi : (env.regs .rsi).toNat % 2 ^ 32 = x := hx
  have hfo := fo_val hsi (hw Φ.next0) (hw Φ.next1) (hw Φ.parLo)
  have hfo' : low .W8 (foS.eval env) = bit (s.foreign x) := hfo
  -- The writes.
  have hr0 : env.regions[0]? = some (c.F, 184) := rfl
  have hr1 : env.regions[1]? = some (c.a, 272) := rfl
  have hk : Kept m0.dmem st1.data.dmem := hm.kept_ro hwf
  have hs : SameOutside m0.dmem st1.data.dmem fun p ↦
      InRange c.stk.1 (c.S + 176) p ∨ InRange (c.a + BitVec.ofNat 64 264) 1 p := by
    intro p hn
    refine hm.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hn ?_
    rw [O.mem] at hw
    simp only [saves, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hr1, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      exact .inr (inRange_add h1 h2)
    all_goals
      rw [hr0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      dsimp only at h1 h2
      exact .inl (stk_of (e := 176) G (by omega) (by omega) le_rfl)
  obtain ⟨hst, hh⟩ := Φ.h0.keep G hk hs
  have hsi1 : (reg st1.data .rsi).toNat % 2 ^ 32 = x := by
    rw [O.ks _ (List.mem_singleton_self _)]; exact hx
  have hr14 : (reg st1.data .r14).toNat = (ProverAsm.Model.Segments.h2 (foldHash x)).toNat := by
    rw [O.rv (.r14, h2S) (by simp)]; exact eval_h2S hsi
  have hsv : Sv c.F m0 st1.data.dmem := by
    intro q hq
    have hlt : (reg m0 q.2).toNat < 256 ^ 8 := (reg m0 q.2).isLt
    simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      refine word_of_write hm hr0 (by decide) (v := .reg _) (fun i hi ↦ ?_) rfl hlt
      rw [O.mem]
      simp only [saves, List.map_cons, List.map_nil]
      repeat rw [findWrite_cons, ite_eq_right (by dsimp only; omega)]
      exact findWrite_head hi
  have hab : WordAt st1.data.dmem (c.a + BitVec.ofNat 64 264) 1
      (if (s.seg.abandoned || s.foreign x) then 1 else 0) :=
    word_of_write hm hr1 (by decide) (v := .bin .or .W8 (.load 1 264 1) foS)
      (fun i hi ↦ by rw [O.mem]; exact findWrite_head hi) (ab_val (hw Φ.ab) hfo') (by split <;> decide)
  have hrsp1 : rspOf st1.data = c.F + 8#64 := by rw [O.rsp, b0]; rfl
  have hdi1 : reg st1.data .rdi = c.a := (O.rdi rfl).trans b1
  have hmm3 := h2At_h2L hsi (O.vr (.mm3, h2L) (by simp))
  have hmm0 := h2At_ones (O.vr (.mm0, onesL) (by simp))
  have hT := Φ.h0.tab.tab
  have eH : ∀ o : Nat, c.hdr + BitVec.ofNat 64 o = c.a + BitVec.ofNat 64 (120 + o) := fun o ↦ by
    rw [OCtx.hdr, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hrax : reg st1.data .rax = ctrl0 := by
    rw [O.rv (.rax, .load 1 120 8) (by simp), hld (o := 120) hT.ptr, ofNat_toNat']
  have hrcx : reg st1.data .rcx = BitVec.ofNat 64 g0.mask := by
    rw [O.rv (.rcx, .load 1 128 8) (by simp)]
    exact hld (o := 128) (eH 8 ▸ hT.mask)
  have hr8 : reg st1.data .r8 = BitVec.ofNat 64 (foldHash x) := by
    rw [O.rv (.r8, hashS) (by simp)]; exact eval_hashS hsi
  refine .done _ ⟨hpc, ⟨hst, hh, hab, fun h ↦ ⟨rfl, h⟩⟩,
    ⟨⟨hrsp1, hdi1, hsi1, hr14, hm.df.trans hdf, hsv⟩, ?_, ?_, ?_, ?_, ?_, ?_, hmm3⟩,
    hh.probeAt G hrsp1 hdi1 hrax hrcx hsi1 hmm3 hmm0, ?_, O.rv (.rdx, .lit 0) (by simp)⟩
  · rw [O.rv (.rbx, cS) (by simp)]; exact cS_eval hsi
  · rw [O.rv (.r15, hashS) (by simp)]; exact eval_hashS hsi
  · rw [O.rv (.r11, .load 1 72 8) (by simp), hld (o := 72) Φ.pagesP, ofNat_toNat']
  · rw [O.rv (.r13, .load 1 80 8) (by simp)]; exact hld (o := 80) Φ.pagesN
  · rw [O.rv (.rbp, bpS) (by simp)]; exact bp_val hsi (hw Φ.next0) (hw Φ.next1)
  · rw [O.rv (.r12, foS) (by simp)]; exact hfo'
  · rw [hr8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ProverAsm.Model.Segments.RawTable.foldHash_lt _)]

/-- **The overlay's probe.** -/
theorem probe_stage (hE : c.E.Ok) (hp : Placed code k) (Φ : Fix c m0 σ0 ctrl0 g0 s x sc t pg pgt n)
    {st : MachineState} (hA : ProbeAt c.E c.F c.a ctrl0 (segO g0) x st.data) (hpc : st.pc = Host.addrOf (k + 37))
    (hr8 : (reg st.data .r8).toNat = foldHash x) (hrdx : reg st.data .rdx = 0) :
    Eventually c.E.tr (fun st' ↦
      (∃ i, (segO g0).find x = some i ∧ Hit k st.data i st') ∨
      ((segO g0).find x = none ∧ Miss k st.data st')) st :=
  group_loop hE hp hA Φ.al ((segO g0).mask + 1) (foldHash x &&& (segO g0).mask) 0 st hpc (SameOn.refl _)
    (by rw [hr8]) (by rw [hrdx]; rfl)
    (seg_empty_reach Φ.h0.tab.rep rfl (fun _ ↦ rfl) (foldHash x))

/-- The seeds' items, in a run. -/
theorem seeds_items {m : MachineData} (Φ : Fix c m0 σ0 ctrl0 g0 s x sc t pg pgt n)
    (R : Run c m0 σ0 ctrl0 g0 s.seg.overlay ab σ ctrl g m) :
    WordAt m.dmem (c.a + BitVec.ofNat 64 112) 8 t.items ∧ WordAt m.dmem (c.a + BitVec.ofNat 64 88) 8 sc.toNat ∧
      WordAt m.dmem (c.a + BitVec.ofNat 64 96) 8 t.mask := by
  have h := Φ.seeds.hdr
  have e : ∀ o : Nat, c.a + 88#64 + BitVec.ofNat 64 o = c.a + BitVec.ofNat 64 (88 + o) := fun o ↦ by
    rw [BitVec.add_assoc, show (88#64 : BitVec 64) = BitVec.ofNat 64 88 from rfl, ← BitVec.ofNat_add]
  exact ⟨R.segW Φ.G Φ.h0 (o := 112) (e 24 ▸ h.items) (by decide) (by decide) (by decide),
    R.segW Φ.G Φ.h0 (o := 88) h.ptr (by decide) (by decide) (by decide),
    R.segW Φ.G Φ.h0 (o := 96) (e 8 ▸ h.mask) (by decide) (by decide) (by decide)⟩

/-- **The seeds' probe's facts.** -/
theorem Fix.seedAt {m : MachineData} (Φ : Fix c m0 σ0 ctrl0 g0 s x sc t pg pgt n)
    (R : Run c m0 σ0 ctrl0 g0 s.seg.overlay ab σ ctrl g m) (B : Body c m0 s x pgt n m)
    (hrax : reg m .rax = sc) (hrcx : reg m .rcx = BitVec.ofNat 64 t.mask)
    (h1 : ProverX64V3Clmul.Pool.Fixups.H2At (m.zmms.get512 .mm0) 0xFF) : SeedProbeAt c.E c.F c.a sc t x m := by
  obtain ⟨gb, -, hgm, -, hgc, -, -, _, hr, -⟩ := Φ.seedsGen
  refine ⟨R.base Φ.G, B.fr.rsp, B.fr.rdi, hrax, hrcx, B.fr.rsi, B.mm3, h1, fun j hj ↦ ?_, fun pos hpos ↦
    Φ.off R (Φ.grpX pos hpos).1 (by decide) (Φ.grpX pos hpos).2, fun i hi hf ↦ ?_, fun pos hpos j hj hf ↦ ?_,
    ?_⟩
  · -- A control byte is one of a group's.
    have hj' : ∃ pos ≤ t.mask, ∃ q < 16, j = pos + q := by
      by_cases h : j ≤ t.mask
      · exact ⟨j, h, 0, by decide, rfl⟩
      · exact ⟨t.mask, le_rfl, j - t.mask, by omega, by omega⟩
    obtain ⟨pos, hpos, q, hq, rfl⟩ := hj'
    rw [Φ.same R ((Φ.grpX pos hpos).2 _ ?_)]
    · exact Φ.seeds.hdr.ctrlBytes _ hj
    · rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact inRange_off0 hq
  · obtain ⟨hnw, hX⟩ := Φ.bktX i hi hf
    have hX4 : ∀ p, InRange (seedBucket sc i) 4 p → c.XR σ0 (ob ctrl0 g0) p := fun p hp ↦ hX p (inRange_mono (k := 40) hp (by decide))
    exact ⟨Φ.off R (by unfold NoWrap at hnw ⊢; omega) (by decide) hX4,
      Φ.word R (Φ.seeds.full i hi hf).1 hX4⟩
  · rw [← hgc] at hf ⊢
    rw [← hgm] at hpos ⊢
    have h := hr.shape.ctrl_full hpos hj hf
    rw [← h]; exact hf
  · exact lt_of_lt_of_le (ProverX64V3Clmul.Pool.Fixups.wordAt_lt Φ.seeds.hdr.mask) (by decide)

/-- The state at the seeds, from a leaf's registers. -/
theorem Fix.seedStart {m : MachineData} (Φ : Fix c m0 σ0 ctrl0 g0 s x sc t pg pgt n)
    (R : Run c m0 σ0 ctrl0 g0 s.seg.overlay ab σ ctrl g m) (B : Body c m0 s x pgt n m)
    (hrax : reg m .rax = sc) (hrcx : reg m .rcx = BitVec.ofNat 64 t.mask)
    (h1 : ProverX64V3Clmul.Pool.Fixups.H2At (m.zmms.get512 .mm0) 0xFF)
    (hr8 : reg m .r8 = reg m .r15) (hrdx : reg m .rdx = 0) : SeedStart c sc t x m := by
  refine ⟨Φ.seedAt R B hrax hrcx h1, ?_, hrdx⟩
  rw [hr8, B.r15, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ProverAsm.Model.Segments.RawTable.foldHash_lt _)]

omit [Host] in
theorem eq64_zero {v : Nat} (h : v < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 v) (BitVec.ofNat 64 0) = decide (v = 0) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- **`c` is not in the overlay**: room for one more entry made. -/
theorem miss_stage {Stp : MachineState → Prop} (hE : c.E.Ok) (hp : Placed code k) (hrh : OverRehashFor c.E Stp (2 ^ 32) c.S)
    (Φ : Fix c m0 σ0 ctrl0 g0 s x sc t pg pgt n) {st : MachineState}
    (R : Run c m0 σ0 ctrl0 g0 s.seg.overlay ab σ ctrl g st.data) (B : Body c m0 s x pgt n st.data)
    (hpc : st.pc = Host.addrOf (k + 70)) :
    Eventually c.E.tr (fun st' ↦ Ready k c m0 σ0 ctrl0 g0 s x sc t pgt n ab st' ∨ Stp st') st := by
  have G := Φ.G
  let env := oenv c.F c.a st.data [] []
  have hwf : env.WFRo := oenv_wf (R.base G) (by simp) (.inl (by simp))
  have hin : OIn c.E env := oenv_in (R.base G) (by simp) (by simp)
  have b1 : env.base 1 = c.a := oenv_base1
  have hmt : Match env segS st.data :=
    match_body (rs := []) (sizes := []) (al := []) trivial B.fr.rsp B.fr.rdi Φ.al trivial
  have hT := R.held.tab.tab
  have eH : ∀ o : Nat, c.hdr + BitVec.ofNat 64 o = c.a + BitVec.ofNat 64 (120 + o) := fun o ↦ by
    rw [OCtx.hdr, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hroom : zRoom.eval env = decide (g.growth = 0) := by
    show CmpOp.apply .eq .W64 ((Sym.load 1 136 8).eval env) (BitVec.ofNat 64 0) = _
    rw [ProverX64V3Clmul.Pool.Fixups.load_eval (v := g.growth) (by rw [b1]; exact eH 16 ▸ hT.growth)]
    exact eq64_zero R.held.growthLt
  obtain ⟨si, sp, sm⟩ := seeds_items Φ R
  have hseeds : zSeeds.eval env = decide (t.items = 0) := by
    show CmpOp.apply .eq .W64 ((Sym.load 1 112 8).eval env) (BitVec.ofNat 64 0) = _
    rw [ProverX64V3Clmul.Pool.Fixups.load_eval (v := t.items) (by rw [b1]; exact si)]
    exact eq64_zero (lt_of_lt_of_le (ProverX64V3Clmul.Pool.Fixups.wordAt_lt si) (by decide))
  refine walk_exp hE hp walk_miss hwf hin (by simp [missE, AllOf, Stop.RetOk]) hpc hmt
    ⟨fun S hS st1 hm hc hpc1 ↦ ?_, fun S hS st1 hm hc hpc1 ↦ ?_, fun S hS st1 hm hc hpc1 ↦ ?_, trivial⟩
  · -- No room: `reserve_rehash`.
    have O := OkAt.of hm hS
    obtain ⟨hk, hs⟩ := leaf_mem hwf hm O.mem rfl
    have R1 := R.frame G Φ.h0 hk hs
    have B1 := B.leaf G O (fun _ h ↦ h) (by simp) hs
    clear hS hm O hc
    let env2 := oenv c.F c.a st1.data [] [] (fun _ ↦ 0) (Host.addrOf (k + 127)).toBitVec
    have hwf2 : env2.WFRo := oenv_wf (R1.base G) (by simp) (.inl (by simp))
    have hin2 : OIn c.E env2 := oenv_in (R1.base G) (by simp) (by simp)
    have b20 : env2.base 0 = c.F := oenv_base0
    have b21 : env2.base 1 = c.a := oenv_base1
    have hmt2 : Match env2 segS st1.data := by
      have h := (match_ofMachine_ro (m := st1.data) (regions := [(c.F, 184), (c.a, 272)])
        (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + 127)).toBitVec) (ro := []) (sregions := [frameBytes, 272])
        (known := body) (labels := []) (bounds := frameAl) (aliases := []) ⟨rfl, rfl, trivial⟩
        ⟨oenv_rsp B1.fr.rsp, oenv_rdi B1.fr.rdi, trivial⟩ trivial
        (frameAl_ok (env := env2) (by rw [b20]; exact Φ.al)) trivial)
      exact (((h.withVReg .mm0 (vecOk_vreg .mm0)).withVReg .mm1 (vecOk_vreg .mm1)).withVReg .mm2
        (vecOk_vreg .mm2)).withVReg .mm3 (vecOk_vreg .mm3)
    refine walk_exp hE hp walk_rehash hwf2 hin2 (by simp [rehashE, AllOf, Stop.RetOk, env2]) hpc1 hmt2
      ⟨fun S hS st2 hm _ hpc2 ↦ ?_, trivial⟩
    have O := OkAt.of hm hS
    obtain ⟨hk, hs⟩ := leaf_mem hwf2 hm O.mem (by decide)
    have R2 := R1.frame G Φ.h0 hk hs
    have hsv2 := B1.fr.sv.frame G.top hs
    have hrsp2 : rspOf st2.data = c.F := by
      rw [O.rsp, b20, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have hrdi2 : reg st2.data .rdi = c.hdr := by
      rw [O.rv (.rdi, .ptr 1 120) (by simp)]
      show env2.base 1 + BitVec.ofInt 64 120 = _
      rw [b21]; rfl
    have hdf2 : st2.data.df = false := hm.df.trans B1.fr.df
    obtain ⟨hpcl, hret⟩ := hpc2
    -- The words spilled.
    have hr0 : env2.regions[0]? = some (c.F, 184) := rfl
    have w3h : WordAt st2.data.dmem (c.F + BitVec.ofNat 64 112) 8
        (lane64 (st1.data.zmms.get512 .mm3) 1).toNat :=
      word_of_write hm hr0 (by decide) (v := .vreg .mm3 1) (fun i hi ↦ by
        rw [O.mem]
        repeat rw [findWrite_cons, ite_eq_right (by dsimp only; omega)]
        exact findWrite_head hi) rfl (lane64 _ _).isLt
    have w3l : WordAt st2.data.dmem (c.F + BitVec.ofNat 64 104) 8
        (lane64 (st1.data.zmms.get512 .mm3) 0).toNat :=
      word_of_write hm hr0 (by decide) (v := .vreg .mm3 0) (fun i hi ↦ by
        rw [O.mem]
        repeat rw [findWrite_cons, ite_eq_right (by dsimp only; omega)]
        exact findWrite_head hi) rfl (lane64 _ _).isLt
    have w11 : WordAt st2.data.dmem (c.F + BitVec.ofNat 64 56) 8 pgt.toNat :=
      word_of_write hm hr0 (by decide) (v := .reg .r11) (fun i hi ↦ by
        rw [O.mem]
        repeat rw [findWrite_cons, ite_eq_right (by dsimp only; omega)]
        exact findWrite_head hi) (congrArg BitVec.toNat B1.r11) pgt.isLt
    have wsi : WordAt st2.data.dmem (c.F + BitVec.ofNat 64 20) 4 x :=
      word_of_write hm hr0 (by decide) (v := cS) (fun i hi ↦ by
        rw [O.mem]
        repeat rw [findWrite_cons, ite_eq_right (by dsimp only; omega)]
        exact findWrite_head hi) (by
          rw [cS_eval (env := env2) B1.fr.rsi, BitVec.toNat_ofNat]
          have := Φ.xlt; omega) Φ.xlt
    have wsa : WordAt st2.data.dmem (c.F + BitVec.ofNat 64 64) 8 c.a.toNat :=
      word_of_write hm hr0 (by decide) (v := .ptr 1 0) (fun i hi ↦ by
        rw [O.mem]
        repeat rw [findWrite_cons, ite_eq_right (by dsimp only; omega)]
        exact findWrite_head hi) (by
          show (env2.base 1 + BitVec.ofInt 64 0).toNat = _
          rw [b21, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]) c.a.isLt
    have hk2 : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st2.data r = reg st1.data r := O.ks
    clear hS hm O hk hs
    -- The call.
    have hcall := hrh σ ctrl _ _ R2.held.tab.items_le st2.data
      ⟨⟨R2.held.tablePre G hrsp2 (.of (by rw [hrsp2]; exact Φ.al) hdf2) hrdi2, OH.tblIn G R2.step Φ.thaw hrsp2 hrdi2⟩, OH.onStk G hrsp2⟩
    rw [show st2 = ⟨st2.data, Kraken.label! overRehashLabel⟩ from by rw [← hpcl]]
    refine hcall.bindR fun st3 h3 ↦ ?_
    rcases h3 with ⟨hpc3, hrsp3, hpost, hhole⟩ | h3
    swap
    · exact .done _ (.inr h3)
    rw [hret] at hpc3
    obtain ⟨σ', ctrl', g', hstep, hheld, hgr⟩ := R2.held.rehash G hrsp2 hrdi2 hpost hhole
    -- What it leaves alone.
    have hkeep : ∀ p, c.Core p → ¬ InRange c.stk.1 (c.S + 8) p → ¬ InRange c.hdr 32 p →
        st3.data.dmem.get? p = st2.data.dmem.get? p := by
      intro p hp h1 h2
      obtain ⟨hmap, hown, hblk⟩ := R2.held.off p (.inl hp)
      unfold HashTable.TablePost at hpost
      simp only [hrdi2] at hpost
      obtain ⟨-, _, _, _, hrp, -⟩ := hpost
      refine hrp.2.2.2.1 p ?_
      rintro (h | h | (h | h) | h)
      · exact hown h
      · unfold scratch at h
        rw [hrsp2] at h
        exact h1 (inRange_mono h (by omega))
      · exact h2 h
      · exact hblk h
      · exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome hmap h
    have hsv3 : (∀ r, calleeSaved r = true → st3.data.regs.get64 r = st2.data.regs.get64 r) ∧ st3.data.df = false := by
      unfold HashTable.TablePost at hpost
      simp only [hrdi2] at hpost
      obtain ⟨hd, _, _, _, hrp, -⟩ := hpost
      exact ⟨hrp.1.1, hd⟩
    have hfr : ∀ {o k v}, 8 ≤ o → 0 < k → o + k ≤ 184 → WordAt st2.data.dmem (c.F + BitVec.ofNat 64 o) k v →
        WordAt st3.data.dmem (c.F + BitVec.ofNat 64 o) k v := fun {o k v} ho hk0 hk hw ↦ by
      refine hw.of_agree fun i hi ↦ ?_
      have htop := G.top
      have hin := inRange_part (o := o) (k := k) G.top hk (inRange_off0 (b := c.F + BitVec.ofNat 64 o) hi)
      refine hkeep _ (.inl (OH.frame_stat G hin)) (fun h ↦ ?_) fun h ↦ ?_
      · have hS := G.S_le
        have hn := OH.stkNw G
        have hn8 : NoWrap c.stk.1 (c.S + 8) := by
          unfold NoWrap at hn ⊢; simp only [OCtx.stk] at hn ⊢; omega
        rw [ProverX64V3Clmul.Runtime.inRange_iff hn8, BitVec.add_assoc, ← BitVec.ofNat_add,
          toNat_add_of_lt (by omega)] at h
        simp only [OCtx.stk] at h
        rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hS] at h
        omega
      · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' (OH.stkNw G) G.selfNw G.stkSelf
          (OH.frame_stat G hin) (inRange_part (o := 120) (k := 32) G.selfNw (by decide) h)
    have hab3 : WordAt st3.data.dmem (c.a + BitVec.ofNat 64 264) 1 (if ab then 1 else 0) := by
      refine R2.ab.of_agree fun i hi ↦ ?_
      have hp := inRange_off0 (b := c.a + BitVec.ofNat 64 264) hi
      have hpa := inRange_part (o := 264) (k := 1) G.selfNw (by decide) hp
      refine hkeep _ (.inr (.inl hpa)) (fun h ↦ frame_seg G (inRange_mono h (by omega)) hpa) fun h ↦ ?_
      exact SegWalk.not_both_off (o' := 120) (k' := 32) G.selfNw (by decide) (by decide) (.inr (by decide)) hp h
    have R3 : Run c m0 σ0 ctrl0 g0 s.seg.overlay ab σ' ctrl' g' st3.data :=
      ⟨R2.step.trans Φ.h0.la Φ.h0.live hstep, hheld, hab3, fun h0 ↦ by
        have := (hheld.tab.rep.empty h0).2.1; omega⟩
    have hsv3' : Sv c.F m0 st3.data.dmem := fun q hq ↦ by
      have hw := hsv2 q hq
      simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hfr (by decide) (by decide) (by decide) hw
    have hk3 : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st3.data r = reg st1.data r :=
      fun r hr ↦ (hsv3.1 r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)).trans (hk2 r hr)
    have hrsp3' : rspOf st3.data = c.F + 8#64 := by rw [hrsp3, hrsp2]
    replace w3h := hfr (by decide) (by decide) (by decide) w3h
    replace w3l := hfr (by decide) (by decide) (by decide) w3l
    replace w11 := hfr (by decide) (by decide) (by decide) w11
    replace wsi := hfr (by decide) (by decide) (by decide) wsi
    replace wsa := hfr (by decide) (by decide) (by decide) wsa
    -- Back.
    let env3 := oenv c.F c.a st3.data [] []
    have hwf3 : env3.WFRo := oenv_wf (R3.base G) (by simp) (.inl (by simp))
    have hin3 : OIn c.E env3 := oenv_in (R3.base G) (by simp) (by simp)
    have b30 : env3.base 0 = c.F := oenv_base0
    have b31 : env3.base 1 = c.a := oenv_base1
    have hmt3 : Match env3 backS st3.data := by
      have h := (match_ofMachine_ro (m := st3.data) (regions := [(c.F, 184), (c.a, 272)])
        (vars := fun _ ↦ 0) (ret := 0) (ro := []) (sregions := [frameBytes, 272])
        (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := frameAl) (aliases := []) ⟨rfl, rfl, trivial⟩
        ⟨oenv_rsp hrsp3', trivial⟩ trivial
        (frameAl_ok (env := env3) (by rw [b30]; exact Φ.al)) trivial)
      have h' := (((h.withVReg .mm0 (vecOk_vreg .mm0)).withVReg .mm1 (vecOk_vreg .mm1)).withVReg .mm2
        (vecOk_vreg .mm2)).withVReg .mm3 (vecOk_vreg .mm3)
      refine { h' with known := fun w hw i hi ↦ ?_ }
      obtain rfl := List.mem_singleton.1 hw
      have := wsa.byte (i := i) hi
      show st3.data.dmem.get? (env3.base 0 + BitVec.ofNat 64 (64 + i)) =
        some (Sym.byteOf (env3.base 1 + BitVec.ofInt 64 0) i)
      rw [b30, b31, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.ofNat_add,
        ← BitVec.add_assoc, this, ProverX64V3Clmul.Hints.byteOf_eq']
    have hld : ∀ {o k v}, WordAt st3.data.dmem (c.F + BitVec.ofNat 64 o) k v →
        (Sym.load 0 o k).eval env3 = BitVec.ofNat 64 v := fun h ↦
      ProverX64V3Clmul.Pool.Fixups.load_eval (b30.symm ▸ h)
    obtain ⟨si3, sp3, sm3⟩ := seeds_items Φ R3
    have hld1 : ∀ {o v}, WordAt st3.data.dmem (c.a + BitVec.ofNat 64 o) 8 v →
        (Sym.load 1 o 8).eval env3 = BitVec.ofNat 64 v := fun h ↦
      ProverX64V3Clmul.Pool.Fixups.load_eval (b31.symm ▸ h)
    have hseeds3 : zSeeds.not.eval env3 = !decide (t.items = 0) := by
      show (!CmpOp.apply .eq .W64 ((Sym.load 1 112 8).eval env3) (BitVec.ofNat 64 0)) = _
      rw [hld1 si3, eq64_zero (lt_of_lt_of_le (ProverX64V3Clmul.Pool.Fixups.wordAt_lt si3) (by decide))]
    -- The leaves' bodies.
    have hbody : ∀ {st4 : MachineState} {vr rv S}, backV ⊆ vr → backR ⊆ rv →
        OkAt env3 true 8 [.rbx, .rbp, .r12, .r13, .r14, .r15] vr rv [] S st4.data →
        Run c m0 σ0 ctrl0 g0 s.seg.overlay ab σ' ctrl' g' st4.data ∧ Body c m0 s x pgt n st4.data := by
      intro st4 vr rv S hv hr O
      obtain ⟨hk, hs⟩ := leaf_mem hwf3 O.hm O.mem rfl
      have hkr : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st4.data r = reg st1.data r :=
        fun r hr ↦ (O.ks r hr).trans (hk3 r hr)
      have hv3 := O.vr _ (hv (List.mem_singleton_self _))
      refine ⟨R3.frame G Φ.h0 hk hs, ⟨by rw [O.rsp, b30]; rfl, (O.rdi rfl).trans b31, ?_, ?_,
        O.hm.df.trans hsv3.2, hsv3'.frame G.top hs⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [O.rv (.rsi, .load 0 20 4) (hr (by simp [backR])), hld wsi, BitVec.toNat_ofNat]
        have := Φ.xlt; omega
      · rw [hkr _ (by simp)]; exact B1.fr.r14
      · rw [hkr _ (by simp)]; exact B1.rbx
      · rw [hkr _ (by simp)]; exact B1.r15
      · rw [O.rv (.r11, .load 0 56 8) (hr (by simp [backR])), hld w11, ofNat_toNat']
      · rw [hkr _ (by simp)]; exact B1.r13
      · rw [hkr _ (by simp)]; exact B1.rbp
      · rw [hkr _ (by simp)]; exact B1.r12
      · intro q hq
        rw [← B1.mm3 q hq]
        unfold ProverX64V3Clmul.Pool.Fixups.vbyte
        rcases (by omega : q / 8 = 0 ∨ q / 8 = 1) with h | h
        · rw [h, hv3 0 (by decide)]
          show ((Sym.load 0 104 8).eval env3).toNat / _ % _ = _
          rw [hld w3l, ofNat_toNat']
        · rw [h, hv3 1 (by decide)]
          show ((Sym.load 0 112 8).eval env3).toNat / _ % _ = _
          rw [hld w3h, ofNat_toNat']
    refine walk_exp hE hp walk_back hwf3 hin3 (by simp [backE, AllOf, Stop.RetOk]) hpc3 hmt3
      ⟨fun S hS st4 hm4 hc hpc4 ↦ ?_, fun S hS st4 hm4 hc hpc4 ↦ ?_, trivial⟩
    · have O := OkAt.of hm4 hS
      obtain ⟨R4, B4⟩ := hbody (List.subset_cons_self _ _) (List.subset_append_left _ _) O
      refine .done _ (.inl ⟨σ', ctrl', g', R4, hgr, B4, .inr ⟨hpc4, Φ.seedStart R4 B4 ?_ ?_ ?_ ?_ ?_⟩⟩)
      · rw [O.rv (.rax, .load 1 88 8) (by simp [seedsR]), hld1 sp3, ofNat_toNat']
      · rw [O.rv (.rcx, .load 1 96 8) (by simp [seedsR])]; exact hld1 sm3
      · exact h2At_ones (O.vr (.mm0, onesL) (by simp))
      · rw [O.rv (.r8, .reg .r15) (by simp [seedsR]), O.ks _ (by simp)]; rfl
      · exact O.rv (.rdx, .lit 0) (by simp [seedsR])
    · have O := OkAt.of hm4 hS
      obtain ⟨R4, B4⟩ := hbody (fun _ h ↦ h) (fun _ h ↦ h) O
      have h0 := hc.1
      simp only at h0
      rw [hseeds3] at h0
      exact .done _ (.inl ⟨σ', ctrl', g', R4, hgr, B4, .inl ⟨hpc4, by simpa using h0⟩⟩)
  · -- Room, no seeds.
    have O := OkAt.of hm hS
    obtain ⟨hk, hs⟩ := leaf_mem hwf hm O.mem rfl
    have h1 := hc.1; have h2 := hc.2.1
    simp only at h1 h2
    rw [hseeds, decide_eq_true_eq] at h1
    rw [hroom, decide_eq_false_iff_not] at h2
    exact .done _ (.inl ⟨σ, ctrl, g, R.frame G Φ.h0 hk hs, by omega,
      B.leaf G O (fun _ h ↦ h) (by simp) hs, .inl ⟨hpc1, h1⟩⟩)
  · -- Room and seeds.
    have O := OkAt.of hm hS
    obtain ⟨hk, hs⟩ := leaf_mem hwf hm O.mem rfl
    have h2 := hc.2.1
    simp only at h2
    rw [hroom, decide_eq_false_iff_not] at h2
    have R1 := R.frame G Φ.h0 hk hs
    have B1 := B.leaf G O (fun _ h ↦ h) (by simp) hs
    have hld1 : ∀ {o v}, WordAt st.data.dmem (c.a + BitVec.ofNat 64 o) 8 v →
        (Sym.load 1 o 8).eval env = BitVec.ofNat 64 v := fun h ↦
      ProverX64V3Clmul.Pool.Fixups.load_eval (b1.symm ▸ h)
    refine .done _ (.inl ⟨σ, ctrl, g, R1, by omega, B1, .inr ⟨hpc1, Φ.seedStart R1 B1 ?_ ?_ ?_ ?_ ?_⟩⟩)
    · rw [O.rv (.rax, .load 1 88 8) (by simp [seedsR]), hld1 sp, ofNat_toNat']
    · rw [O.rv (.rcx, .load 1 96 8) (by simp [seedsR])]; exact hld1 sm
    · exact h2At_ones (O.vr (.mm0, onesL) (by simp))
    · rw [O.rv (.r8, .reg .r15) (by simp [seedsR]), O.ks _ (by simp [bodyK])]; rfl
    · exact O.rv (.rdx, .lit 0) (by simp [seedsR])

/-- **The exit**, from the cell's bucket's end in RAX. -/
theorem exit_stage (hE : c.E.Ok) (hp : Placed code k) (Φ : Fix c m0 σ0 ctrl0 g0 s x sc t pg pgt n) {st : MachineState}
    {mp : Nat → Option OverV} (R : Run c m0 σ0 ctrl0 g0 mp ab σ ctrl g st.data) (hrsp0 : rspOf m0 = c.F + 176#64)
    (hrsp : rspOf st.data = c.F + 8#64) (hdf : st.data.df = false) (hsv : Sv c.F m0 st.data.dmem) {i : Nat}
    (hrax : reg st.data .rax = (0 - BitVec.ofNat 64 (48 * i)) + ctrl) (hpc : st.pc = Host.addrOf (k + 201)) :
    Eventually c.E.tr (fun st' ↦ st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      st'.data.dmem = st.data.dmem ∧ st'.data.df = false ∧ (∀ r, calleeSaved r = true → st'.data.regs.get64 r = m0.regs.get64 r) ∧
      reg st'.data .rax = HashTable.bucketAt ctrl 48 i + 8#64) st := by
  have G := Φ.G
  have hB := R.base G
  let env : Env := { Env.ofMachine st.data [(c.F, 184)] (fun _ ↦ 0) 0 with roRegions := [] }
  have b0 : env.base 0 = c.F := by simp [env, Env.base, Env.ofMachine]
  have hget : ∀ r b k', env.regions[r]? = some (b, k') → r = 0 ∧ b = c.F ∧ k' = 184 := by
    intro r b k' h
    rcases r with _ | r
    · simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨rfl, h.1.symm, h.2.symm⟩
    · simp [env, Env.ofMachine] at h
  have hwf : env.WFRo := by
    refine ⟨fun r b k' h ↦ ?_, fun r b k' h ↦ ?_, fun r r' b b' k1 k2 _ hne h h' ↦ ?_⟩
    · obtain ⟨-, rfl, rfl⟩ := hget r b k' h; exact G.top
    · obtain ⟨-, rfl, rfl⟩ := hget r b k' h; exact hB.frame
    · exact absurd ((hget _ _ _ h).1.trans (hget _ _ _ h').1.symm) hne
  have hin : OIn c.E env := fun r b k' h i hi ↦ by
    obtain ⟨-, rfl, rfl⟩ := hget r b k' h
    exact (hB.own _ _ (.inl (inRange_off0 hi))).imp_right fun h _ ↦ h
  have hmt : Match env exitS st.data := by
    have h := match_ofMachine_ro (m := st.data) (regions := [(c.F, 184)]) (vars := fun _ ↦ 0) (ret := 0)
      (ro := []) (sregions := [frameBytes]) (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [])
      (aliases := []) ⟨rfl, trivial⟩ ⟨by
        show rspOf st.data = env.base 0 + BitVec.ofInt 64 8
        rw [hrsp, b0]; rfl, trivial⟩ trivial trivial trivial
    exact (((h.withVReg .mm0 (vecOk_vreg .mm0)).withVReg .mm1 (vecOk_vreg .mm1)).withVReg .mm2
      (vecOk_vreg .mm2)).withVReg .mm3 (vecOk_vreg .mm3)
  refine walk_exp hE hp walk_exit hwf hin (by simp [exitE, AllOf, Stop.RetOk]) hpc hmt
    ⟨fun S hS st1 hm _ hpc1 ↦ ?_, trivial⟩
  have O := OkAt.of hm hS
  have hd : st1.data.dmem = st.data.dmem := hm.dmem_eq_ro hwf O.mem
  -- The return address: the entry's.
  have hra : ∀ i < 8, st.data.dmem.get? (c.F + 176#64 + BitVec.ofNat 64 i) =
      m0.dmem.get? (c.F + 176#64 + BitVec.ofNat 64 i) := by
    intro i hi
    have hp := inRange_off0 (b := c.F + 176#64) hi
    have hstk := OH.frame_stat G (inRange_part (o := 176) (k := 8) G.top (by decide) hp)
    refine R.step.get (Φ.h0.off _ (.inl (.inl hstk))) ?_
    rintro (h | h | h)
    · have hS := G.S_le
      have hn := OH.stkNw G
      have hn' : NoWrap c.stk.1 (c.S + 176) := by
        unfold NoWrap at hn ⊢; simp only [OCtx.stk] at hn ⊢; omega
      have htop := G.top
      rw [ProverX64V3Clmul.Runtime.inRange_iff hn', BitVec.add_assoc,
        show (176#64 : BitVec 64) = BitVec.ofNat 64 176 from rfl, ← BitVec.ofNat_add,
        toNat_add_of_lt (by omega)] at h
      simp only [OCtx.stk] at h
      rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hS] at h
      omega
    · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' (OH.stkNw G) G.selfNw G.stkSelf hstk
        (inRange_part (o := 120) (k := 32) G.selfNw (by decide) h)
    · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' (OH.stkNw G) G.selfNw G.stkSelf hstk
        (inRange_part (o := 264) (k := 1) G.selfNw (by decide) h)
  have hld : ∀ {o v}, WordAt st.data.dmem (c.F + BitVec.ofNat 64 o) 8 v →
      (Sym.load 0 o 8).eval env = BitVec.ofNat 64 v := fun h ↦
    ProverX64V3Clmul.Pool.Fixups.load_eval (b0.symm ▸ h)
  refine .done _ ⟨?_, ?_, hd, hm.df.trans hdf, fun r hr ↦ ?_, ?_⟩
  · -- The entry's return address.
    have hmap : ∀ i < 8, st.data.dmem.get? (c.F + 176#64 + BitVec.ofNat 64 i) =
        some ((st.data.dmem.get? (c.F + 176#64 + BitVec.ofNat 64 i)).getD 0) := fun i hi ↦ by
      have hp := inRange_part (o := 176) (k := 8) G.top (by decide) (inRange_off0 (b := c.F + 176#64) hi)
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (R.held.off _ (.inl (.inl (OH.frame_stat G hp)))).1
      rw [hy]; rfl
    have h1 : st1.pc = Int64.ofBitVec (env.load 0 176 8) := hpc1
    rw [h1, retOf, hrsp0, ← loadInt_congr hra, loadInt_of_get? _ _ 8 _ hmap, Option.getD_some]
    unfold Env.load
    simp only [b0]
    congr 3
    refine List.map_congr_left fun i hi ↦ ?_
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl
  · rw [O.rsp, b0, hrsp0, BitVec.add_assoc]; rfl
  · have hq : ∃ o, (o, r) ∈ saves := by
      revert hr; cases r <;> simp [saves, calleeSaved]
    obtain ⟨o, hq⟩ := hq
    have h1 := O.rv (r, .load 0 o 8) (List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, hq, rfl⟩))
    show reg st1.data r = reg m0 r
    rw [h1, hld (hsv _ hq), ofNat_toNat']
  · rw [O.rv (.rax, .bin .add .W64 (.lit 18446744073709551576) (.reg .rax)) List.mem_cons_self]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551576) (reg st.data .rax) = _
    rw [hrax]
    simp only [BinOp.apply, low_W64, ext_W64, HashTable.bucketAt]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
    have := ctrl.isLt
    rw [show (0 : BitVec 64).toNat = 0 from rfl]
    omega

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.Over
