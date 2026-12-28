module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Reach
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.WalkSeed
public import ProverAsm.Runtime.HashTable

/-!
# `Segment::over` (x86-64): the seeds' probe on the machine

`seed_probe` (`sgroup_loop`, `sbit_loop`): from the seeds' probe's first group (`.LBB522_10`,
directive `81`) for the cell `c` in the seeds `t` (40-byte buckets, the control bytes at `ctrl`),
with R8 the hash and RDX zero, the machine reaches the seed found (`.LBB522_15`, `109`) at
`RawTable.find`'s bucket `I`, R10 `-5 I` (so that `RAX + 8 R10` is the bucket's end), or no seed
(`.LBB522_16`, `133`) where `find` finds nothing. As the overlay's probe (`Over.Probe`), on the
walks of `Over.WalkSeed`; the probe ends because a group of the probe sequence holds an `EMPTY`
byte.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.Over

open ProverAsm.Runtime (RunCfg)
open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentOver
open ProverAsm.Runtime (WordAt)
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Segments (RawTable foldHash h2 ctrlEmpty)
open ProverX64V3Clmul.Pool.Fixups (vbyte H2At BitInv bitInv_hit bitInv_next bitInv_none
  bitInv_start ctz_spec load0_eval wordAt_lt toNat_ofNat_toNat and_mask_mod)

@[expose] public section

/-- A seed's bucket (`(u32, Cell)`, 40 bytes). -/
abbrev seedBucket (ctrl : BitVec 64) (I : Nat) : BitVec 64 :=
  ProverAsm.Runtime.HashTable.bucketAt ctrl 40 I

/-- **The seeds probe's facts at `st`**, as `ProbeAt` with the seeds' 40-byte buckets: RSP and
RDI, RAX the control bytes, RCX the mask, ESI the cell `c`, XMM3's bytes its `h2`, XMM0's `EMPTY`;
the control bytes in memory, each group apart from the frame and the segment; a full bucket's key
in memory, apart from them; a group's full byte names a full bucket. -/
structure SeedProbeAt (E : RunCfg) (F sa ctrl : BitVec 64) (t : RawTable Cell) (c : Nat) (st : MachineData) :
    Prop where
  base : Base E F sa st.dmem
  rsp : rspOf st = F + 8#64
  rdi : reg st .rdi = sa
  rax : reg st .rax = ctrl
  rcx : reg st .rcx = BitVec.ofNat 64 t.mask
  rsi : (reg st .rsi).toNat % 2 ^ 32 = c
  h2 : H2At (st.zmms.get512 .mm3) (h2 (foldHash c)).toNat
  ones : H2At (st.zmms.get512 .mm0) 0xFF
  ctrlB : ∀ j < t.mask + 16, st.dmem.get? (ctrl + BitVec.ofNat 64 j) = some (t.ctrl j)
  grpR : ∀ pos ≤ t.mask, Off E F sa st.dmem (ctrl + BitVec.ofNat 64 pos) 16
  keyR : ∀ I ≤ t.mask, (t.ctrl I).toNat < 0x80 →
    Off E F sa st.dmem (seedBucket ctrl I) 4 ∧ WordAt st.dmem (seedBucket ctrl I) 4 (t.key I)
  fullOf : ∀ pos ≤ t.mask, ∀ j < 16, (t.ctrl (pos + j)).toNat < 0x80 →
    (t.ctrl ((pos + j) &&& t.mask)).toNat < 0x80
  maskLt : t.mask < 2 ^ 64

/-- The seed found by a probe from `st0`: at `.LBB522_15`, R10 `-5 I`. -/
def SeedHit [Host] (k : Nat) (st0 : MachineData) (I : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 109) ∧ Same st0 st.data ∧
    reg st.data .r10 = 0 - BitVec.ofNat 64 (5 * I)

/-- No seed, from `st0`: at `.LBB522_16`. -/
def SeedMiss [Host] (k : Nat) (st0 : MachineData) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 133) ∧ Same st0 st.data

end

public section

theorem SeedProbeAt.of_same {E : RunCfg} {F sa ctrl : BitVec 64} {t : RawTable Cell} {c : Nat}
    {st0 st : MachineData} (h : SeedProbeAt E F sa ctrl t c st0) (hs : Same st0 st) :
    SeedProbeAt E F sa ctrl t c st := by
  obtain ⟨hd, hr, hdi, hk, h0, h3, -⟩ := hs
  refine ⟨hd ▸ h.base, hr.trans h.rsp, hdi.trans h.rdi,
    (hk .rax (by simp [probeKept])).trans h.rax, (hk .rcx (by simp [probeKept])).trans h.rcx,
    by rw [hk .rsi (by simp [probeKept])]; exact h.rsi,
    fun q hq ↦ (vbyte_congr h3 hq).trans (h.h2 q hq), fun q hq ↦ (vbyte_congr h0 hq).trans (h.ones q hq),
    hd ▸ h.ctrlB, hd ▸ h.grpR, hd ▸ h.keyR, h.fullOf, h.maskLt⟩

/-! ## The values -/

section Values

variable [Kraken.Labels] {env : Env}

/-- **R10**: `-5` times the bucket. -/
theorem eval_seedOff {I : Nat} (h : bucketIdx.eval env = BitVec.ofNat 64 I) :
    seedOff.eval env = 0 - BitVec.ofNat 64 (5 * I) := by
  simp only [seedOff, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_mul, BitVec.toNat_sub,
    BitVec.toNat_ofNat, Width.bits]
  rw [show (0 : BitVec 64).toNat = 0 from rfl]
  omega

omit [Kraken.Labels] in
/-- The seed's key's region: `RAX + 8 R10 - 40` is the bucket. -/
theorem seed_alias (ctrl : BitVec 64) (I : Nat) :
    ctrl + (0 - BitVec.ofNat 64 (5 * I)) * BitVec.ofNat 64 8 =
      seedBucket ctrl I + BitVec.ofInt 64 40 := by
  simp only [seedBucket, ProverAsm.Runtime.HashTable.bucketAt]
  rw [show BitVec.ofInt 64 40 = BitVec.ofNat 64 40 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [show (0 : BitVec 64).toNat = 0 from rfl]
  have := ctrl.isLt
  omega

/-- The seed's key against the cell. -/
theorem eval_zKS {key kI : Nat} (hrsi : (env.regs .rsi).toNat % 2 ^ 32 = key)
    (hl : env.load 2 0 4 = BitVec.ofNat 64 kI) (hkI : kI < 2 ^ 32) :
    zKS.eval env = decide (key = kI) := by
  simp only [zKS, SBool.eval, Sym.eval, CmpOp.apply]
  rw [hl, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, toNat_low,
    toNat_low]
  simp only [BitVec.toNat_ofNat, Width.bits]
  omega

end Values

variable [Host] {k : Nat}

/-! ## The scan of a group's matching bytes -/

/-- **A group's matching bytes** (`.LBB522_11`, directive `88`): from the mask `R` of `BitInv`,
the machine reaches the seed at `find?`'s byte, or, the group holding no hit, no seed at an
`EMPTY` byte or `.LBB522_10` for the next group (R8 at `16 + RDX + pos`, RDX 16 up). -/
theorem sbit_loop {E : RunCfg} (hE : E.Ok) (hp : Placed code k) {F sa ctrl : BitVec 64} {t : RawTable Cell} {c pos : Nat}
    {st0 : MachineData} (hA : SeedProbeAt E F sa ctrl t c st0) (hF : F.toNat % 16 = 8)
    (hpos : pos ≤ t.mask) {D : BitVec 64} :
    ∀ n R j0 (st : MachineState), 16 - j0 < n → st.pc = Host.addrOf (k + 88) →
      Same st0 st.data → reg st.data .r8 = BitVec.ofNat 64 pos → reg st.data .rdx = D →
      reg st.data .r9 = BitVec.ofNat 64 R → R ≠ 0 → R < 2 ^ 16 → BitInv t c pos R j0 →
      GrpIn (st.data.zmms.get512 .mm1) t pos →
      Eventually E.tr (fun st' ↦
        (∃ j, (List.range 16).find? (t.hit c pos) = some j ∧
          SeedHit k st0 ((pos + j) &&& t.mask) st') ∨
        ((List.range 16).find? (t.hit c pos) = none ∧
          ((HasEmpty t pos ∧ SeedMiss k st0 st') ∨
           (¬ HasEmpty t pos ∧ st'.pc = Host.addrOf (k + 81) ∧ Same st0 st'.data ∧
            reg st'.data .r8 = 16#64 + (D + BitVec.ofNat 64 pos) ∧
            reg st'.data .rdx = 16#64 + D)))) st
  | 0, _, _, _, h, _, _, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, R, j0, st, hn, hpc, hs, hr8, hrdx, hr9, hR0, hR, hinv, hgrp => by
    have hA' := hA.of_same hs
    -- The lowest bit.
    obtain ⟨hbit, hlow, hb16⟩ := ctz_spec hR hR0
    set b := (BitVec.ofNat 32 R).ctz.toNat with hb
    obtain ⟨hj0b, -, hcb⟩ := hinv.lowest_ge hbit
    set I := (pos + b) &&& t.mask with hI
    have hIm : I ≤ t.mask := Nat.and_le_right
    have hfull : (t.ctrl I).toNat < 0x80 :=
      hA'.fullOf pos hpos b hb16 (by rw [hcb]; exact ProverAsm.Model.Segments.RawTable.h2_lt c)
    -- `wSBit`: R10 `-5` times the bucket.
    let env1 := oenv F sa st.data [] []
    have hwf1 : env1.WFRo := oenv_wf hA'.base (by simp) (.inl (by simp))
    have hin1 : OIn E env1 := oenv_in hA'.base (by simp) (by simp)
    have hm1 : Match env1 segS st.data :=
      match_body (rs := []) (sizes := []) (al := []) trivial hA'.rsp hA'.rdi hF trivial
    obtain ⟨hb1, hr10, hk1, hv1⟩ := wSBit_S0
    refine walk_in hE hp wSBit_eq hwf1 hin1 (by simp [AllOf, Stop.RetOk]) hpc hm1
      ⟨fun st1 ⟨hm1', _, hpc1⟩ ↦ ?_, trivial⟩
    simp only [Stop.Ok] at hpc1
    have hs1 : Same st.data st1.data := leaf_same hwf1 hm1' hA'.rsp hA'.rdi hb1
      (by simp only [keepsAll, List.all_cons] at hk1 ⊢; simp_all)
    have hk1' : ∀ r ∈ [Reg64.r8, .r9, .rdx], reg st1.data r = reg st.data r :=
      fun r hr ↦ ProverX64V3Clmul.Pool.Fixups.reg_of_keepsAll (fun r v h ↦ hm1'.regs r v h) hk1
        (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl <;> simp)
    have hoff : reg st1.data .r10 = 0 - BitVec.ofNat 64 (5 * I) :=
      (hm1'.regs .r10 _ hr10).trans (eval_seedOff (eval_bucketIdx hr8 hr9 hA'.rcx hA'.maskLt))
    have hgrp1 : GrpIn (st1.data.zmms.get512 .mm1) t pos := fun q hq ↦
      (vbyte_congr (leaf_vreg hm1' hv1) hq).trans (hgrp q hq)
    have hA1 := hA'.of_same hs1
    -- `wSCmp`: the seed's key against the cell.
    obtain ⟨hkr, hkw⟩ := hA1.keyR I hIm hfull
    let env2 := oenv F sa st1.data [(seedBucket ctrl I, 4)] [2]
    have hwf2 : env2.WFRo := oenv_wf hA1.base (by simpa using hkr) (.inl (by simp))
    have hin2 : OIn E env2 := oenv_in hA1.base (by simpa using hkr) (by simp)
    have hb2 : env2.base 2 = seedBucket ctrl I := oenv_base (r := 0) rfl
    have hm2 : Match env2 seedCmpS st1.data :=
      match_body (rs := [(seedBucket ctrl I, 4)]) (sizes := [4]) ⟨rfl, trivial⟩ hA1.rsp hA1.rdi hF
        ⟨by
          show seedEnd.eval env2 = env2.base 2 + BitVec.ofInt 64 40
          unfold seedEnd
          rw [eval_mkAdd64, eval_mkBin]
          simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
          change reg st1.data .rax + reg st1.data .r10 * BitVec.ofNat 64 8 = _
          rw [hA1.rax, hoff, hb2]
          exact seed_alias ctrl I, trivial⟩
    have hkey : env2.load 2 0 4 = BitVec.ofNat 64 (t.key I) :=
      load0_eval (env := env2) (r := 2) (by rw [hb2]; exact hkw)
    have hzK : zKS.eval env2 = decide (c = t.key I) :=
      eval_zKS hA1.rsi hkey (by have := wordAt_lt hkw; omega)
    have hr81 : reg st1.data .r8 = BitVec.ofNat 64 pos := (hk1' .r8 (by simp)).trans hr8
    have hrdx1 : reg st1.data .rdx = D := (hk1' .rdx (by simp)).trans hrdx
    have hr91 : reg st1.data .r9 = BitVec.ofNat 64 R := (hk1' .r9 (by simp)).trans hr9
    have hs01 : Same st0 st1.data := hs.trans hs1
    obtain ⟨hb2a, hk2a⟩ := wSCmp_S0
    obtain ⟨hb2b, hr9b, hk2b, hv2b⟩ := wSCmp_S1
    obtain ⟨hb2c, hk2c⟩ := wSCmp_S2
    obtain ⟨hb2d, hr8d, hrdxd, hk2d⟩ := wSCmp_S3
    refine walk_in hE hp wSCmp_eq hwf2 hin2 (by simp [AllOf, Stop.RetOk]) hpc1 hm2
      ⟨fun st2 ⟨hm2', hc, hpc2⟩ ↦ ?_, fun st2 ⟨hm2', hc, hpc2⟩ ↦ ?_,
        fun st2 ⟨hm2', hc, hpc2⟩ ↦ ?_, fun st2 ⟨hm2', hc, hpc2⟩ ↦ ?_, trivial⟩
    · -- The seed found.
      simp only [CondsOk, AllOf, hzK, decide_eq_true_eq, and_true] at hc
      have hs2 : SameOn (.r10 :: probeKept) st1.data st2.data :=
        leaf_same hwf2 hm2' hA1.rsp hA1.rdi hb2a hk2a
      have hs2' : Same st1.data st2.data :=
        ⟨hs2.1, hs2.2.1, hs2.2.2.1, fun r hr ↦ hs2.2.2.2.1 r (by simp [hr]), hs2.2.2.2.2⟩
      exact .done _ (.inl ⟨b, bitInv_hit hinv hbit hlow hc.symm, hpc2, hs01.trans hs2',
        (hs2.2.2.2.1 .r10 (by simp)).trans hoff⟩)
    · -- The next matching byte.
      simp only [CondsOk, AllOf, hzK, eval_zB (env := env2) hr91 (by omega) hR,
        Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, and_true] at hc
      obtain ⟨hR', hk⟩ := hc
      have hs2 : SameOn (.r8 :: .rdx :: probeKept) st1.data st2.data :=
        leaf_same hwf2 hm2' hA1.rsp hA1.rdi hb2b hk2b
      have hs2' : Same st1.data st2.data :=
        ⟨hs2.1, hs2.2.1, hs2.2.2.1, fun r hr ↦ hs2.2.2.2.1 r (by simp [hr]), hs2.2.2.2.2⟩
      have hlt : R &&& (R - 1) < 2 ^ 16 := Nat.lt_of_le_of_lt Nat.and_le_left hR
      have hgrp2 : GrpIn (st2.data.zmms.get512 .mm1) t pos := fun q hq ↦
        (vbyte_congr (leaf_vreg hm2' hv2b) hq).trans (hgrp1 q hq)
      exact sbit_loop hE hp hA hF hpos n (R &&& (R - 1)) (b + 1) st2 (by omega) hpc2 (hs01.trans hs2')
        ((hs2.2.2.2.1 .r8 (by simp)).trans hr81) ((hs2.2.2.2.1 .rdx (by simp)).trans hrdx1)
        ((hm2'.regs .r9 _ hr9b).trans (eval_clrLow hr91 (by omega) hR)) hR' hlt
        (bitInv_next hinv hbit hlow (Ne.symm hk)) hgrp2
    · -- No hit in the group, an `EMPTY` byte: no seed.
      obtain ⟨hE, hB, hK, -⟩ := hc
      simp only [hzK, decide_eq_false_iff_not] at hK
      simp only [eval_zB (env := env2) hr91 (by omega) hR, Bool.not_eq_false',
        decide_eq_true_eq] at hB
      rw [eval_not_zE1, Bool.not_eq_true', decide_eq_false_iff_not] at hE
      have hs2 : Same st1.data st2.data := leaf_same hwf2 hm2' hA1.rsp hA1.rdi hb2c hk2c
      have hinv' := bitInv_next hinv hbit hlow (Ne.symm hK)
      rw [hB] at hinv'
      have hemp : HasEmpty t pos := by
        by_contra hne
        exact hE ((emptyMask1_zero (env := env2) hgrp1 hA1.ones).mpr hne)
      exact .done _ (.inr ⟨bitInv_none hinv', .inl ⟨hemp, hpc2, hs01.trans hs2⟩⟩)
    · -- No hit in the group, no `EMPTY` byte: the next group.
      obtain ⟨hE, hB, hK, -⟩ := hc
      simp only [hzK, decide_eq_false_iff_not] at hK
      simp only [eval_zB (env := env2) hr91 (by omega) hR, Bool.not_eq_false',
        decide_eq_true_eq] at hB
      rw [eval_not_zE1, Bool.not_eq_false', decide_eq_true_eq] at hE
      have hs2 : Same st1.data st2.data := leaf_same hwf2 hm2' hA1.rsp hA1.rdi hb2d hk2d
      have hinv' := bitInv_next hinv hbit hlow (Ne.symm hK)
      rw [hB] at hinv'
      have hnemp : ¬ HasEmpty t pos := (emptyMask1_zero (env := env2) hgrp1 hA1.ones).mp hE
      refine .done _ (.inr ⟨bitInv_none hinv', .inr ⟨hnemp, hpc2, hs01.trans hs2, ?_, ?_⟩⟩)
      · refine (hm2'.regs .r8 _ hr8d).trans ?_
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        change BitVec.ofNat 64 16 + (reg st1.data .rdx + reg st1.data .r8) = _
        rw [hrdx1, hr81]
      · refine (hm2'.regs .rdx _ hrdxd).trans ?_
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        change BitVec.ofNat 64 16 + reg st1.data .rdx = _
        rw [hrdx1]

/-! ## The groups -/

/-- **The groups** (`.LBB522_10`, directive `81`): from a group whose position and stride are those
of a call of `RawTable.probe`, a group of whose sequence within the fuel holds an `EMPTY` byte, the
machine reaches the seed at the bucket `probe` finds, or no seed where it finds none. -/
theorem sgroup_loop {E : RunCfg} (hE : E.Ok) (hp : Placed code k) {F sa ctrl : BitVec 64} {t : RawTable Cell} {c : Nat}
    {st0 : MachineData} (hA : SeedProbeAt E F sa ctrl t c st0) (hF : F.toNat % 16 = 8) :
    ∀ fuel pos stride (st : MachineState), st.pc = Host.addrOf (k + 81) →
      Same st0 st.data → (reg st.data .r8).toNat &&& t.mask = pos →
      (reg st.data .rdx).toNat = stride % 2 ^ 64 →
      (∃ n < fuel, HasEmpty t (stepPos t.mask n pos stride)) →
      Eventually E.tr (fun st' ↦
        (∃ i, t.probe c fuel pos stride = some i ∧ SeedHit k st0 i st') ∨
        (t.probe c fuel pos stride = none ∧ SeedMiss k st0 st')) st
  | 0, _, _, _, _, _, _, _, ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)
  | fuel + 1, pos, stride, st, hpc, hs, hpos, hstr, hEr => by
    have hA' := hA.of_same hs
    have hposm : pos ≤ t.mask := hpos ▸ Nat.and_le_right
    have hgr := hA'.grpR pos hposm
    let env := oenv F sa st.data [(ctrl + BitVec.ofNat 64 pos, 16)] [2]
    have hwf : env.WFRo := oenv_wf hA'.base (by simpa using hgr) (.inl (by simp))
    have hin : OIn E env := oenv_in hA'.base (by simpa using hgr) (by simp)
    have hb2 : env.base 2 = ctrl + BitVec.ofNat 64 pos := oenv_base (r := 0) rfl
    have hand : reg st.data .r8 &&& reg st.data .rcx = BitVec.ofNat 64 pos := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, hA'.rcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA'.maskLt, hpos,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hposm hA'.maskLt)]
    have hm : Match env grpS st.data :=
      match_body (rs := [(ctrl + BitVec.ofNat 64 pos, 16)]) (sizes := [16]) ⟨rfl, trivial⟩ hA'.rsp
        hA'.rdi hF ⟨by
          show (mkAdd64 (.reg .rax) (mkBin .and .W64 (.reg .r8) (.reg .rcx))).eval env =
            env.base 2 + BitVec.ofInt 64 0
          rw [eval_mkAdd64, eval_mkBin]
          simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
          change reg st.data .rax + (reg st.data .r8 &&& reg st.data .rcx) = _
          rw [hA'.rax, hand, hb2]
          exact (BitVec.add_zero _).symm, trivial⟩
    -- The group's bytes.
    have hbyte : ∀ j < 16, ProverX64V3Clmul.Pool.Fixups.byteV env grpL j =
        (t.ctrl (pos + j)).toNat := fun j hj ↦ by
      rw [byteV_grpL hj, hb2, ProverAsm.Runtime.add_ofNat_ofNat _ rfl]
      simp only [show env.mem0 = st.data.dmem from rfl]
      rw [hA'.ctrlB (pos + j) (by omega), Option.getD_some]
    -- The group's `h2` mask.
    have hbits : ∀ j, ((grpMask.eval env).toNat).testBit j =
        (decide (j < 16) && t.ctrl (pos + j) == h2 (foldHash c)) := fun j ↦ by
      rw [grpMask_testBit]
      by_cases hj : j < 16
      · rw [hbyte j hj, byteV_xL _ hj]
        simp only [show env.zmms .mm3 = st.data.zmms.get512 .mm3 from rfl]
        rw [hA'.h2 j hj, ProverX64V3Clmul.Pool.Fixups.uint8_beq_toNat]
      · simp [hj]
    set R := (grpMask.eval env).toNat with hRdef
    have hinv : BitInv t c pos R 0 := bitInv_start hbits
    have hRlt : R < 2 ^ 16 := grpMask_lt
    have hones : H2At (env.zmms .mm0) 0xFF := hA'.ones
    obtain ⟨hb0, hk0⟩ := wSGrp_S0
    obtain ⟨hb1, hr81, hrdx1, hk1⟩ := wSGrp_S1
    obtain ⟨hb2', hr82, hr92, hk2, hv2⟩ := wSGrp_S2
    -- The next group, from either walk.
    have hnext : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 81) → Same st0 st'.data →
        (List.range 16).find? (t.hit c pos) = none → ¬ HasEmpty t pos →
        reg st'.data .r8 = 16#64 + (reg st.data .rdx + BitVec.ofNat 64 pos) →
        reg st'.data .rdx = 16#64 + reg st.data .rdx →
        Eventually E.tr (fun st' ↦
          (∃ i, t.probe c (fuel + 1) pos stride = some i ∧ SeedHit k st0 i st') ∨
          (t.probe c (fuel + 1) pos stride = none ∧ SeedMiss k st0 st')) st' := by
      intro st' hpc' hs' hf hne hr8' hrdx'
      rw [probe_step hf hne]
      refine sgroup_loop hE hp hA hF fuel ((pos + stride + 16) &&& t.mask) (stride + 16) st' hpc' hs'
        ?_ ?_ ?_
      · rw [hr8']; exact next_pos hA'.maskLt hstr
      · rw [hrdx', BitVec.toNat_add, hstr, BitVec.toNat_ofNat]
        omega
      · obtain ⟨n, hn, hne'⟩ := hEr
        rcases n with _ | n
        · exact absurd hne' hne
        · exact ⟨n, by omega, hne'⟩
    refine walk_in hE hp wSGrp_eq hwf hin (by simp [AllOf, Stop.RetOk]) hpc hm
      ⟨fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_,
        fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
    · -- No `h2` byte, an `EMPTY` byte: no seed.
      obtain ⟨hEm, hX, -⟩ := hc
      rw [eval_not_zE, Bool.not_eq_true', decide_eq_false_iff_not] at hEm
      rw [eval_zX, decide_eq_true_eq] at hX
      have hs1 : Same st.data st1.data := leaf_same hwf hm1 hA'.rsp hA'.rdi hb0 hk0
      have hinv0 : BitInv t c pos 0 0 := hX ▸ hinv
      have hf := bitInv_none hinv0
      have hemp : HasEmpty t pos := by
        by_contra hne
        exact hEm ((emptyMask_zero hbyte hones).mpr hne)
      exact .done _ (.inr ⟨probe_miss hf hemp, hpc1, hs.trans hs1⟩)
    · -- No `h2` byte, no `EMPTY` byte: the next group.
      obtain ⟨hEm, hX, -⟩ := hc
      rw [eval_not_zE, Bool.not_eq_false', decide_eq_true_eq] at hEm
      rw [eval_zX, decide_eq_true_eq] at hX
      have hs1 : Same st.data st1.data := leaf_same hwf hm1 hA'.rsp hA'.rdi hb1 hk1
      have hinv0 : BitInv t c pos 0 0 := hX ▸ hinv
      refine hnext st1 hpc1 (hs.trans hs1) (bitInv_none hinv0)
        ((emptyMask_zero hbyte hones).mp hEm) ?_ ?_
      · refine (hm1.regs .r8 _ hr81).trans ?_
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        change BitVec.ofNat 64 16 + (reg st.data .rdx + (reg st.data .r8 &&& reg st.data .rcx)) = _
        rw [hand]
      · refine (hm1.regs .rdx _ hrdx1).trans ?_
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rfl
    · -- A matching byte: the scan.
      obtain ⟨hX, -⟩ := hc
      rw [eval_zX, decide_eq_false_iff_not] at hX
      have hs1 : SameOn (.rdx :: probeKept) st.data st1.data :=
        leaf_same hwf hm1 hA'.rsp hA'.rdi hb2' hk2
      have hs1' : Same st.data st1.data :=
        ⟨hs1.1, hs1.2.1, hs1.2.2.1, fun r hr ↦ hs1.2.2.2.1 r (by simp [hr]), hs1.2.2.2.2⟩
      have hrdx : reg st1.data .rdx = reg st.data .rdx := hs1.2.2.2.1 .rdx (by simp)
      have hr8 : reg st1.data .r8 = BitVec.ofNat 64 pos := by
        refine (hm1.regs .r8 _ hr82).trans ?_
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        exact hand
      have hr9 : reg st1.data .r9 = BitVec.ofNat 64 R :=
        (hm1.regs .r9 _ hr92).trans (toNat_ofNat_toNat _).symm
      have hgrp : GrpIn (st1.data.zmms.get512 .mm1) t pos := fun q hq ↦ by
        have hl := hm1.vregs .mm1 _ hv2 (q / 8) (by
          rw [show AvxWidth.W512.bits = 512 from rfl]; omega)
        rw [vbyte, hl, ← hbyte q hq]
        rfl
      have hscan := sbit_loop hE hp (hA.of_same hs) hF hposm 17 R 0 st1 (by omega) hpc1 hs1'
        hr8 hrdx hr9 hX hRlt hinv hgrp
      refine hscan.bindR fun st2 h ↦ ?_
      rcases h with ⟨j, hf, hpc2, hs2, hr10⟩ |
        ⟨hf, ⟨hemp, hpc2, hs2⟩ | ⟨hne, hpc2, hs2, hr8', hrdx'⟩⟩
      · exact .done _ (.inl ⟨(pos + j) &&& t.mask, by simp only [RawTable.probe, hf], hpc2,
          hs.trans hs2, hr10⟩)
      · exact .done _ (.inr ⟨probe_miss hf hemp, hpc2, hs.trans hs2⟩)
      · exact hnext st2 hpc2 (hs.trans hs2) hf hne hr8' hrdx'


/-- **The seeds' lookup**: from `.LBB522_10` with R8 `c`'s hash and RDX zero, the seeds' control
bytes and mask those of a generic table holding a map (`seg_empty_reach`), the machine reaches the
seed at `RawTable.find`'s bucket or no seed where `find` finds none. -/
theorem seed_find {E : RunCfg} (hE : E.Ok) (hp : Placed code k) {F sa ctrl : BitVec 64} {t : RawTable Cell} {c : Nat}
    {st0 : MachineData} (hA : SeedProbeAt E F sa ctrl t c st0) (hF : F.toNat % 16 = 8)
    {K V : Type} {hash : K → Nat} {g : ProverAsm.Runtime.HashTable.RawTable K V}
    {mp : K → Option V} (hr : g.Rep hash mp) (hm : t.mask = g.mask) (hc : ∀ j, t.ctrl j = g.ctrl j)
    (st : MachineState) (hpc : st.pc = Host.addrOf (k + 81)) (hs : Same st0 st.data)
    (hr8 : (reg st.data .r8).toNat &&& t.mask = foldHash c &&& t.mask)
    (hrdx : reg st.data .rdx = 0) :
    Eventually E.tr (fun st' ↦
      (∃ i, t.find c = some i ∧ SeedHit k st0 i st') ∨ (t.find c = none ∧ SeedMiss k st0 st')) st :=
  sgroup_loop hE hp hA hF (t.mask + 1) _ 0 st hpc hs hr8 (by rw [hrdx]; rfl)
    (seg_empty_reach hr hm hc (foldHash c))

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.Over
