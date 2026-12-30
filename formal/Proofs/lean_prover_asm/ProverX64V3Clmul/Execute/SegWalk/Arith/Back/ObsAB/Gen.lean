module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.Cert

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back`'s observes: leaves for any cell

An inlined `observe(x)`'s leaves, for any cell `x` (its low `u32` in the ghost `xg`) and any cuts
of the piece's shape (`CutOk`), so that `written(a)`, `written(b)` and `written(c)` share them:

- `AtP.toNew`: a leaf at a cut with one new region (a slot, a cell, an event's element), its
  aliases given;
- `slot_alias`, `cellAl_alias`: the aliases of a slot's cut and of an own cell's;
- `AtP.callOver`: `Segment::over(x)`'s call, to a cut whose region 2 is the cell RAX points to;
- `AtP.callGrow`: `grow_one<Event>`'s call, to a cut over the frame and the segment.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (wordAt_lt toNat_ofNat_lt)
open ProverAsm.Model.Segments (SegMem inRange)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {r : PC} {A B : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st1 : MachineState} {S : SState} {s0 : SegMem GPow}

/-! ## A cut's new region -/

omit [Host] in
/-- The regions of a cut over the frame, the segment and one more region at the ghost `j`. -/
theorem regions_3 {j n : Nat} (hrs : B.rs = rsFS ++ [(j, n)]) {g' : Nat → BitVec 64}
    (hg : r.Gh g') : B.regions g' = [(r.c.R - 8#64, 2808), (r.c.sa, 272), (g' j, n)] := by
  simp [Cut.regions, hrs, rsFS, hg.base, hg.sa]

omit [Host] in
/-- **A cut's third region**, in `Fresh2`'s form (no outer memory, the entry's memory empty). -/
theorem fresh2_3 {d : MachineData} {g' : Nat → BitVec 64} {j n : Nat}
    (hrs : B.rs = rsFS ++ [(j, n)]) (hg : r.Gh g') (hmap : Mapped d.dmem (g' j) n)
    (hnw : NoWrap (g' j) n) (hF : Apart (r.c.R - 8#64) 2808 (g' j) n)
    (hS : Apart r.c.sa 272 (g' j) n) : Fresh2 r.m0 d (fun _ ↦ False) B g' 2 := by
  intro q hq b n' hb
  obtain ⟨h1, h2, h3⟩ := fresh_3 hrs hg hmap hnw hF hS q hq b n' hb
  exact ⟨h1, h2, h3, fun _ _ _ h ↦ h, fun _ _ _ ↦ .inr (r.m0_get _)⟩

/-- **A leaf at a cut with one new region** at the ghost `j` (`σ` gives it as `a`): data memory,
not wrapping, apart from the frame and the segment; `B`'s aliases given. -/
theorem AtP.toNew (hA : AtP k r A Q g st) {moreA : List (Nat × Nat)} (hAk : CutOk A moreA)
    {j n : Nat} (hBk : CutOk B [(j, n)]) (hg : r.Gh g)
    (hm : Match (A.envAt k g st.data) S st1.data) (hpc : st1.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B 2 S lim = true)
    (hσ : σ.lookup 17 = none ∧ σ.lookup 20 = none ∧ σ.lookup 56 = none ∧ σ.lookup 57 = none)
    {a : BitVec 64} (hj : gOf σ (A.envAt k g st.data) j = a)
    (hreg : Mapped st.data.dmem a n ∧ NoWrap a n ∧ Apart (r.c.R - 8#64) 2808 a n ∧
      Apart r.c.sa 272 a n)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st1.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hQ : rspOf st1.data = r.c.R → st1.data.df = st.data.df →
      reg st1.data .r12 = reg st.data .r12 → reg st1.data .rbp = reg st.data .rbp →
      reg st1.data .r15 = reg st.data .r15 →
      Q' (gOf σ (A.envAt k g st.data)) st1.data) :
    AtP k r B Q' (gOf σ (A.envAt k g st.data)) st1 := by
  have hg' := gh_of (k := k) (A := A) (d := st.data) hg hσ
  have hk := leaf_kept' hA hm
  obtain ⟨rm, rn, rf, rs⟩ := hreg
  exact AtP.step hA hm hpc hok hAk hBk (fresh_3 hBk.rs hg' (by rw [hj]; exact rm.of_kept hk)
    (by rw [hj]; exact rn) (by rw [hj]; exact rf) (by rw [hj]; exact rs)) hal hg' hQ

/-- **A slot's cut's alias** (`slotS (var 70) x`), region 2 at the slot `pt + 8 (c >> 16)`. -/
theorem slot_alias {xg c : Nat} {g' : Nat → BitVec 64} {d : MachineData} {pt : BitVec 64}
    (hB : B.aliases = [(slotS (.var 70) xg, 2, 0)]) (hrs : B.rs = rsFS ++ slotR)
    (hx : Lo32 (g' xg) c) (h70 : g' 70 = pt)
    (h60 : g' 60 = pt + BitVec.ofNat 64 (8 * (c / 65536))) :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g' d) = (B.envAt k g' d).base q.2.1 +
      BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [hB, List.mem_singleton] at hq
  subst hq
  show (slotS (.var 70) xg).eval _ = _ + BitVec.ofInt 64 0
  rw [base2 hrs, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, h60]
  exact slotS_eval (by rw [envAt_vars]; exact hx) h70

/-- **An own cell's cut's aliases** (`cellAl p v`), region 2 at the cell. -/
theorem cellAl_alias {p v c : Nat} {g' : Nat → BitVec 64} {d : MachineData} {ptr : BitVec 64}
    (hB : B.aliases = cellAl p v) (hrs : B.rs = rsFS ++ cellR)
    (hv : g' v = BitVec.ofNat 64 c) (hc : c < 2 ^ 64) (hp : g' p = ptr)
    (h63 : g' 63 = ptr + BitVec.ofNat 64 (32 * (c % 65536))) :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g' d) = (B.envAt k g' d).base q.2.1 +
      BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [hB, cellAl, List.mem_cons, List.not_mem_nil, or_false] at hq
  have hv' : (B.envAt k g' d).vars v = BitVec.ofNat 64 c := by rw [envAt_vars]; exact hv
  rcases hq with rfl | rfl <;> dsimp only <;>
    rw [base2 hrs, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, h63]
  · rw [eval_mkAdd64, offS_eval hv' hc]
    exact congrArg (· + _) hp
  · rw [eval_mkAdd64, eval_mkBin, offS_eval hv' hc]
    show _ + BinOp.apply .mul .W64 _ (BitVec.ofNat 64 1) = _
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.mul_one]
    exact congrArg (· + _) hp

/-! ## Calls -/

section
variable [Kraken.Labels]

omit [Host] in
theorem gC_rax {σ : List (Nat × Sym)} {env : Env} {d2 : MachineData} :
    gC σ [(.rax, 63)] [] env d2 63 = reg d2 .rax := by
  simp [gC]

end

/-- The frame's bytes at `R - 8`, as the cuts' region 0. -/
theorem frame_region (hg : r.Gh g) {more : List (Nat × Nat)} (hrs : A.rs = rsFS ++ more)
    {d : MachineData} : (A.envAt k g d).regions[0]? = some (frameReg r.c.R) := by
  rw [PC.regions_gh hrs hg]; rfl

omit [Host] in
/-- A whole region in a call's ranges. -/
theorem inLim_whole {env : Env} {clim : List (Nat × Nat × Nat)} {q n : Nat} {b a : BitVec 64}
    (hb : env.regions[q]? = some (b, n)) (hq : (q, 0, n) ∈ clim) (hnw : NoWrap b n)
    (ha : InRange b n a) : InLim env clim a := by
  unfold NoWrap at hnw
  have := (ProverX64V3Clmul.Runtime.inRange_iff hnw).1 ha
  exact ⟨_, hq, b, n, hb, by dsimp only; omega, by dsimp only; omega⟩

/-- A range of the frame (region 0) a piece writes: the return slot, `64(%rsp)`, `144(%rsp)` to
`176`, `472`. -/
@[expose] def FrLim (q : Nat × Nat × Nat) : Prop :=
  q.2.2 ≤ 8 ∨ (72 ≤ q.2.1 ∧ q.2.2 ≤ 76) ∨ (152 ≤ q.2.1 ∧ q.2.2 ≤ 184) ∨
    (480 ≤ q.2.1 ∧ q.2.2 ≤ 488)

instance (q : Nat × Nat × Nat) : Decidable (FrLim q) := by unfold FrLim; infer_instance

/-- **A leaf's writes** in `backW`: a range of region 0 inside `R - 8 .. R` or `R + 64 .. R + 68`. -/
theorem lim_backW (P : r.Pre) (hg : r.Gh g) {more : List (Nat × Nat)} (hrs : A.rs = rsFS ++ more)
    {d : MachineData} {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, q.1 = 0 ∧ FrLim q) {a : BitVec 64}
    (ha : InLim (A.envAt k g d) lim a) : backW r.c a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  obtain ⟨hq0, hr⟩ := hl q hq
  rw [hq0, frame_region hg hrs] at hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  have hfn := frame_nums P.op
  have e8 : (r.c.R - 8#64).toNat = r.c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) hfn.1
  change (r.c.R - 8#64).toNat + _ ≤ _ at h1
  change _ < (r.c.R - 8#64).toNat + _ at h2
  rw [e8] at h1 h2
  rcases hr with hr | hr | hr | hr
  · refine .inl ?_
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8]
    omega
  · refine .inr (.inl ?_)
    have e : (r.c.R + 64#64).toNat = r.c.R.toNat + 64 :=
      ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e]
    omega
  · refine .inr (.inr (.inl ?_))
    have e : (r.c.R + 144#64).toNat = r.c.R.toNat + 144 :=
      ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e]
    omega
  · refine .inr (.inr (.inr ?_))
    have e : (r.c.R + 472#64).toNat = r.c.R.toNat + 472 :=
      ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e]
    omega

/-- **A call leaf's machine**: RSP `R - 8`, the direction flag clear, R12, RBP the cut's, memory
changed only in `backW`. -/
theorem call_leaf_facts (P : r.Pre) (hA : AtP k r A Q g st) {more : List (Nat × Nat)}
    (hAk : CutOk A more) (hg : r.Gh g) (M : MulMid r.c r.aa r.ab r.ac s0 st.data)
    (hm : Match (A.envAt k g st.data) S st1.data) (hrsp : S.reg .rsp = some (.ptr 0 0))
    (h12 : S.reg .r12 = some (.var 12)) (hbp : S.reg .rbp = some (.var 7))
    (h15 : S.reg .r15 = some (.var 15))
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hl : ∀ q ∈ lim, q.1 = 0 ∧ FrLim q) :
    Kept st.data.dmem st1.data.dmem ∧ SameOutside st.data.dmem st1.data.dmem (backW r.c) ∧
      rspOf st1.data = r.c.R - 8#64 ∧ st1.data.df = false ∧
      reg st1.data .r12 = reg st.data .r12 ∧ reg st1.data .rbp = reg st.data .rbp ∧
      reg st1.data .r15 = reg st.data .r15 := by
  refine ⟨leaf_kept' hA hm, fun p hp ↦ leaf_same hA hm hw p fun h ↦ hp (lim_backW P hg hAk.rs hl h),
    ?_, hm.df.trans M.df, ?_, ?_, ?_⟩
  · show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [PC.base0 hAk.rs hg, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · exact (hm.regs .r12 _ h12).trans ((hA.fixed.regs .r12).trans (hA.reg_eq hAk.r12).symm)
  · exact (hm.regs .rbp _ hbp).trans ((hA.fixed.regs .rbp).trans (hA.reg_eq hAk.rbp).symm)
  · exact (hm.regs .r15 _ h15).trans ((hA.fixed.regs .r15).trans (hA.reg_eq hAk.r15).symm)

omit [Host] in
/-- **A cell's 29 stated bytes are data memory.** -/
theorem cellAt_mapped {d : DataMem} {a : BitVec 64} {x : ProverAsm.Model.Execute.Cell}
    (h : CellAt d a x) : Mapped d a 29 := by
  have sh : ∀ (o i : Nat), a + BitVec.ofNat 64 o + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (o + i) :=
    fun o i ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  intro i hi
  by_cases h0 : i < 8
  · exact h.c0.1 i h0
  by_cases h1 : i < 16
  · have := h.c1.1 (i - 8) (by omega)
    rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, sh, show 8 + (i - 8) = i by omega]
      at this
  by_cases h2 : i < 24
  · have := h.c2.1 (i - 16) (by omega)
    rwa [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, sh,
      show 16 + (i - 16) = i by omega] at this
  by_cases h3 : i < 28
  · have := h.count.1 (i - 24) (by omega)
    rwa [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, sh,
      show 24 + (i - 24) = i by omega] at this
  · have := h.state.1 (i - 28) (by omega)
    rwa [show (28#64 : BitVec 64) = BitVec.ofNat 64 28 from rfl, sh,
      show 28 + (i - 28) = i by omega] at this

omit [Host] in
theorem gC_sv [Kraken.Labels] {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {resM : List (Nat × Nat × Nat)} {env : Env} {d2 : MachineData} {j : Nat}
    (h1 : (exOf res resM).contains j = false) {v : Sym} (h2 : σ.lookup j = some v) :
    gC σ res resM env d2 j = v.eval env := by
  rw [gC_gok σ res resM env d2 j h1]
  simp only [sv, h2, Option.getD_some]

omit [Host] in
theorem callOk2_writes {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {resM : List (Nat × Nat × Nat)} {p : Nat} {lim clim cp : List (Nat × Nat × Nat)}
    (h : callOk2 σ res resM A B p S lim clim cp = true) : writesWithin S lim = true := by
  simp only [callOk2, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

/-! ## `Segment::over`'s call -/

/-- **After `over(x)`**, at a cell's cut: `Gh`, `MulMid` at the slot's machine, region 2 (ghost
63) RAX's cell, holding the slot's cell. -/
@[expose] def QO [Kraken.Labels] (r : PC) (s0 : SegMem GPow) (x : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  r.Gh g ∧ MulMid r.c r.aa r.ab r.ac (s0.slot x).2 d ∧ g 63 = reg d .rax ∧
    CellAt d.dmem (g 63) (s0.slot x).1 ∧ CellIn r s0 x d (g 63)

/-- **`Segment::over(x)`'s call leaf**, from a cut over the frame and the segment to a cell's cut
`B` (RAX the cell, ghost 63): `OverSpec`'s return at `B`, or a stop entry. -/
theorem AtP.callOver (Y : r.Run ρ) (hsr : SegMem.SameRanges r.s s0) (hO : OverE ρ r.c.rt r.c.S) (P : r.Pre) (hA : AtP k r A Q g st)
    (hAk : CutOk A []) (hBk : CutOk B cellR) (hg : r.Gh g)
    (M : MulMid r.c r.aa r.ab r.ac s0 st.data)
    (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call ProverX64V3Clmul.Execute.SegWalk.overLabel B.i))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ [(.rax, 63)] [] A B 2 S lim climS [] = true)
    (hσ : σ.lookup 17 = none ∧ σ.lookup 20 = none ∧ σ.lookup 56 = none ∧ σ.lookup 57 = none)
    (hl : ∀ q ∈ lim, q.1 = 0 ∧ FrLim q)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (h12 : S.reg .r12 = some (.var 12))
    (hbp : S.reg .rbp = some (.var 7)) (h15 : S.reg .r15 = some (.var 15))
    (hrdi : S.reg .rdi = some (.ptr 1 0))
    {x : Nat} (hx : s0.own x = false) (hrsi : u32Arg st1.data .rsi = x)
    (hal : B.aliases = []) {R : MachineState → Prop}
    (cont : ∀ st2, AtP k r B (QO r s0 x) (gC σ [(.rax, 63)] [] (A.envAt k g st.data) st2.data)
      st2 → Eventually ρ.tr R st2)
    (hstop : ∀ st2, ρ.Stp st2 → Eventually ρ.tr R st2) :
    Eventually ρ.tr R st1 := by
  obtain ⟨hk, hs, hr1, hdf1, h12', hbp', h15'⟩ :=
    call_leaf_facts P hA hAk hg M hm hrsp h12 hbp h15 (by
      exact callOk2_writes hok) hl
  have hdi : reg st1.data .rdi = r.c.sa := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show (A.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [PC.base1 hAk.rs hg, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hcall := MulMid.over Y.full Y.hin (Y.ranges.trans hsr) hO P.op M hk hs hr1 hdf1 h12' hbp' h15' hx hdi hrsi
  refine (At2.callSR hA (Stp := ρ.Stp) (Pc := fun m ↦ m = st1.data)
    (Qc := fun m1 m2 ↦ OverRet r.c r.aa r.ab r.ac s0 x m1 m2)
    (Rc := fun a ↦ ∀ (q : Nat) (b : BitVec 64) (n : Nat),
      (A.envAt k g st.data).regions[q]? = some (b, n) → ¬ InRange b n a) hm hpc
    (fun m hm1 ↦ hm1 ▸ hcall) rfl rfl hok fun st2 hq ↦ ?_).bindR
    fun st2 h ↦ h.elim (cont st2) (hstop st2)
  obtain ⟨M2, hcell, hsv, hsame, hnw, hapF, hapS, hblk⟩ := hq
  have hex : (exOf [(Reg64.rax, 63)] []).contains 17 = false ∧
      (exOf [(Reg64.rax, 63)] []).contains 20 = false ∧
      (exOf [(Reg64.rax, 63)] []).contains 56 = false ∧
      (exOf [(Reg64.rax, 63)] []).contains 57 = false := by decide
  have hg' := gh_call (k := k) (A := A) (d := st.data) (d2 := st2.data) hg hex hσ
  have h63 : gC σ [(.rax, 63)] [] (A.envAt k g st.data) st2.data 63 = reg st2.data .rax := gC_rax
  have hreg := PC.regions_gh (k := k) hAk.rs hg (d := st.data)
  refine ⟨callEff (r := r) hsv fun a q b n hb hin hnl ↦ ?_, (fun _ h ↦ by cases h),
    fresh2_3 hBk.rs hg' (by rw [h63]; exact (cellAt_mapped hcell))
      (by rw [h63]; unfold NoWrap at hnw ⊢; unfold cellN; omega)
      (by rw [h63]; unfold Apart at hapF ⊢; unfold cellN; unfold frameReg frameRegBytes at hapF; dsimp only at hapF; omega) (by rw [h63]; unfold Apart at hapS ⊢; unfold cellN; omega),
    (by rw [hal]; intro q hq; cases hq), bounds_ok hBk hg',
    fun _ _ ↦ .inr (.inl trivial), hg', M2, h63, (by rw [h63]; exact hcell), by rw [h63]; exact .inr hblk⟩
  rw [hreg] at hb
  have hq2 : q < 2 := (List.getElem?_eq_some_iff.mp hb).1
  rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;>
    simp only [List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
  · exact hsame a hin
  · exact absurd (inLim_whole (q := 1) (by rw [hreg]; rfl) (by simp [climS])
      (hA.wf.noWrap 1 _ _ (by rw [hreg]; rfl)) hin) hnl

/-! ## `grow_one<Event>`'s call -/

/-- **The events' room** at a cut: `Gh`, `MulMid`, the capacity at `0(sa)` above the length. -/
@[expose] def QG [Kraken.Labels] (r : PC) (s0 : SegMem GPow) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  r.Gh g ∧ MulMid r.c r.aa r.ab r.ac s0 d ∧
    ∃ cap, WordAt d.dmem r.c.sa 8 cap ∧ s0.seg.events.size < cap

/-- **`grow_one<Event>`'s call leaf**, from a cell's cut to a cut over the frame and the segment:
`GrowOneE ρ`'s return at `B` with room for one event, or a stop entry. `hcap`: the events' `Vec` is full; `hroom`: the segment's lists have
room. -/
theorem AtP.callGrow {align : Nat} (Y : r.Run ρ)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32
      align r.c.rt r.c.S)
    (P : r.Pre) (hA : AtP k r A Q g st) (hAk : CutOk A cellR) (hBk : CutOk B []) (hg : r.Gh g)
    (M : MulMid r.c r.aa r.ab r.ac s0 st.data) (hroom : Room ρ s0 1 1) (hcap : WordAt st.data.dmem r.c.sa 8 s0.seg.events.size)
    (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1
      (.call ProverAsm.Statement.RawVec.eventGrowOneSym B.i))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ [] [] A B 2 S lim climC [] = true)
    (hσ : σ.lookup 17 = none ∧ σ.lookup 20 = none ∧ σ.lookup 56 = none ∧ σ.lookup 57 = none)
    (hl : ∀ q ∈ lim, q.1 = 0 ∧ FrLim q)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (h12 : S.reg .r12 = some (.var 12))
    (hbp : S.reg .rbp = some (.var 7)) (h15 : S.reg .r15 = some (.var 15))
    (hrdi : S.reg .rdi = some (.ptr 1 0))
    (hal : B.aliases = []) {R : MachineState → Prop}
    (cont : ∀ st2, AtP k r B (QG r s0) (gC σ [] [] (A.envAt k g st.data) st2.data) st2 →
      Eventually ρ.tr R st2)
    (hstop : ∀ st2, ρ.Stp st2 → Eventually ρ.tr R st2) :
    Eventually ρ.tr R st1 := by
  obtain ⟨hk, hs, hr1, hdf1, h12', hbp', h15'⟩ :=
    call_leaf_facts P hA hAk hg M hm hrsp h12 hbp h15 (callOk2_writes hok) hl
  have hdi : reg st1.data .rdi = r.c.sa := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show (A.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [PC.base1 hAk.rs hg, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hcall := MulMid.grow Y.full Y.hin hG hroom P.op M hcap hk hs hr1 hdf1 h12' hbp' h15' hdi
  refine (At2.callSR hA (Stp := ρ.Stp) (Pc := fun m ↦ m = st1.data)
    (Qc := fun m1 m2 ↦ GrowRet r.c r.aa r.ab r.ac s0 m1 m2)
    (Rc := fun a ↦ ∀ (q : Nat) (b : BitVec 64) (n : Nat),
      (A.envAt k g st.data).regions[q]? = some (b, n) → ¬ InRange b n a) hm hpc
    (fun m hm1 ↦ hm1 ▸ hcall) rfl rfl hok fun st2 hq ↦ ?_).bindR
    fun st2 h ↦ h.elim (cont st2) (hstop st2)
  obtain ⟨M2, hsv, hsame, hroom'⟩ := hq
  have hex : (exOf [] []).contains 17 = false ∧ (exOf [] []).contains 20 = false ∧
      (exOf [] []).contains 56 = false ∧ (exOf [] []).contains 57 = false := by decide
  have hg' := gh_call (k := k) (A := A) (d := st.data) (d2 := st2.data) hg hex hσ
  have hreg := PC.regions_gh (k := k) hAk.rs hg (d := st.data)
  refine ⟨callEff (r := r) hsv fun a q b n hb hin hnl ↦ ?_, (fun _ h ↦ by cases h),
    fresh2_none (by rw [hBk.rs]; decide), (by rw [hal]; intro q hq; cases hq),
    bounds_ok hBk hg', fun _ _ ↦ .inr (.inl trivial), hg', M2, hroom'⟩
  rw [hreg] at hb
  have hq3 : q < 3 := (List.getElem?_eq_some_iff.mp hb).1
  rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl <;>
    simp only [cellR, List.map_cons, List.map_nil, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
  · exact hsame a hin
  · exact absurd (inLim_whole (q := 1) (by rw [hreg]; rfl) (by simp [climC])
      (hA.wf.noWrap 1 _ _ (by rw [hreg]; rfl)) hin) hnl
  · exact absurd (inLim_whole (q := 2) (by rw [hreg]; rfl) (by simp [climC])
      (hA.wf.noWrap 2 _ _ (by rw [hreg]; rfl)) hin) hnl

/-! ## An event's push -/

/-- **At an event's push** (`GA0`, `GB0`): `Gh`, `MulMid` at `s0`, room for one more event (the
capacity at `0(sa)`), the events' length in ghost 66. -/
@[expose] def QE [Kraken.Labels] (r : PC) (s0 : SegMem GPow) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  r.Gh g ∧ MulMid r.c r.aa r.ab r.ac s0 d ∧
    (∃ cap, WordAt d.dmem r.c.sa 8 cap ∧ s0.seg.events.size < cap) ∧
    g 66 = BitVec.ofNat 64 s0.seg.events.size

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB
