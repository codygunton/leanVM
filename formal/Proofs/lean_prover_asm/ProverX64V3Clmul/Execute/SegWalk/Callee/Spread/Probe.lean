module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Spread.Env
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Spread.Walks
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.PopEmpty
public import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.Env

/-!
# `Segment::spread` (x86-64): the links' probe on the machine

`group_loop`: from a group of the probe (`49`) for the cell `c` in the links' table `t`, its control
bytes at RAX, the mask in RSI, the machine reaches the hit (`83`) at the bucket `RawTable.probe` finds,
or the miss (`114`) where it finds none. Memory, RSP, R14, RAX, RDX, RSI and XMM0 are kept (`Same`).
As `Mem::spread`'s (`WalkMem.Callee.Spread.Probe`), whose terms and values it uses.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Spread

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentSpread (code)
open ProverAsm.Runtime (WordAt RunCfg)
open ProverAsm.Model.Segments (RawTable foldHash h2 ctrlEmpty)
open ProverX64V3Clmul.Execute.Links (OkAt)
open ProverX64V3Clmul.Execute.SegWalk.Callee (OIn)
open ProverX64V3Clmul.Execute.SegWalk.ReadK (walk_exp)
open ProverX64V3Clmul.Execute.WalkMem.Spread (xL grpL grpMask emptyMask emptyMask1 zeroOf zX zK zB
  clrLow bucketIdx GrpIn HasEmpty bucketA stepPos bucket_alias probe_miss probe_step next_pos
  vbyte_congr uint8_beq_toNat eval_zeroOf eval_zX eval_zK eval_zB eval_clrLow eval_bucketIdx
  emptyMask_lt emptyMask1_lt emptyMask_zero emptyMask1_zero grpMask_lt grpMask_testBit byteV_grpL
  byteV_xL toNat_ofNat_toNat)
open ProverX64V3Clmul.Pool.Fixups (vbyte H2At BitInv bitInv_hit bitInv_next bitInv_none
  bitInv_start ctz_spec load0_eval wordAt_lt)

@[expose] public section

/-- What a run of the probe keeps from `st0` in `st`. -/
structure Same (st0 st : MachineData) : Prop where
  mem : st.dmem = st0.dmem
  rsp : rspOf st = rspOf st0
  r14 : reg st .r14 = reg st0 .r14
  ks : ∀ r ∈ probeKept, reg st r = reg st0 r
  x0 : ∀ j < 8, lane64 (st.zmms.get512 .mm0) j = lane64 (st0.zmms.get512 .mm0) j
  df : st.df = st0.df

/-- **The probe's facts at `st`**: RSP, R14; RAX the control bytes, RSI the mask, EDX the cell `c`,
XMM0's bytes its `h2`; the control bytes in memory, each group a further region; a full bucket's key
in memory, a further region; a group's full byte names a full bucket; what is read is the run's. -/
structure ProbeAt (E : RunCfg) (F sa vp ctrl : BitVec 64) (t : RawTable (List Nat)) (c : Nat) (st : MachineData) :
    Prop where
  base : Base F sa vp st.dmem
  rsp : rspOf st = F + 8#64
  r14 : reg st .r14 = sa
  rax : reg st .rax = ctrl
  rsi : reg st .rsi = BitVec.ofNat 64 t.mask
  rdx : (reg st .rdx).toNat % 2 ^ 32 = c
  h2 : H2At (st.zmms.get512 .mm0) (h2 (foldHash c)).toNat
  ctrlB : ∀ j < t.mask + 16, st.dmem.get? (ctrl + BitVec.ofNat 64 j) = some (t.ctrl j)
  grpR : ∀ pos ≤ t.mask, Off F sa st.dmem (ctrl + BitVec.ofNat 64 pos) 16
  keyR : ∀ I ≤ t.mask, (t.ctrl I).toNat < 0x80 →
    Off F sa st.dmem (bucketA ctrl I) 32 ∧ WordAt st.dmem (bucketA ctrl I) 4 (t.key I)
  fullOf : ∀ pos ≤ t.mask, ∀ j < 16, (t.ctrl (pos + j)).toNat < 0x80 →
    (t.ctrl ((pos + j) &&& t.mask)).toNat < 0x80
  maskLt : t.mask < 2 ^ 64
  envE : EnvE E F sa vp
  grpE : ∀ pos ≤ t.mask, ∀ i < 16, E.Rd st.dmem (ctrl + BitVec.ofNat 64 pos + BitVec.ofNat 64 i)
  keyE : ∀ I ≤ t.mask, (t.ctrl I).toNat < 0x80 → ∀ i < 32, E.Rd st.dmem (bucketA ctrl I + BitVec.ofNat 64 i)

/-- The hit of a probe from `st0`: R8 the bucket `I`, R9 its end. -/
def Hit [Host] (k : Nat) (ctrl : BitVec 64) (st0 : MachineData) (I : Nat) (st : MachineState) :
    Prop :=
  st.pc = Host.addrOf (k + 83) ∧ Same st0 st.data ∧ reg st.data .r8 = BitVec.ofNat 64 I ∧
    reg st.data .r9 = ctrl - BitVec.ofNat 64 (32 * I)

/-- The probe's miss from `st0`: R10 `-1` (`None`). -/
def Miss [Host] (k : Nat) (st0 : MachineData) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 114) ∧ Same st0 st.data ∧ reg st.data .r10 = BitVec.ofNat 64 (2 ^ 64 - 1)

end

public section

theorem Same.refl (st : MachineData) : Same st st :=
  ⟨rfl, rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩

theorem Same.trans {a b c : MachineData} (h1 : Same a b) (h2 : Same b c) : Same a c :=
  ⟨h2.mem.trans h1.mem, h2.rsp.trans h1.rsp, h2.r14.trans h1.r14,
    fun r hr ↦ (h2.ks r hr).trans (h1.ks r hr), fun j hj ↦ (h2.x0 j hj).trans (h1.x0 j hj),
    h2.df.trans h1.df⟩

variable {E : RunCfg} {F sa vp ctrl : BitVec 64} {t : RawTable (List Nat)} {c : Nat} {st0 st : MachineData}

theorem ProbeAt.of_same (h : ProbeAt E F sa vp ctrl t c st0) (hs : Same st0 st) :
    ProbeAt E F sa vp ctrl t c st := by
  obtain ⟨hd, hr, h14, hk, h0, -⟩ := hs
  exact ⟨hd ▸ h.base, hr.trans h.rsp, h14.trans h.r14, (hk .rax (by simp [probeKept])).trans h.rax,
    (hk .rsi (by simp [probeKept])).trans h.rsi, by rw [hk .rdx (by simp [probeKept])]; exact h.rdx,
    fun q hq ↦ (vbyte_congr h0 hq).trans (h.h2 q hq), hd ▸ h.ctrlB, hd ▸ h.grpR, hd ▸ h.keyR,
    h.fullOf, h.maskLt, h.envE, hd ▸ h.grpE, hd ▸ h.keyE⟩

/-! ## Leaves -/

/-- A leaf without writes that keeps the probe's registers and XMM0. -/
theorem leaf_sameP [Kraken.Labels] {rs : List (BitVec 64 × Nat)} {ro : List Nat} {S : SState}
    {ks : List Reg64} {vr : List (RegMm × List Sym)} {rv : List (Reg64 × Sym)} {st' : MachineData}
    (hwf : (senv F sa vp st rs ro).WFRo)
    (O : OkAt (senv F sa vp st rs ro) true 8 ks vr rv [] S st') (hrsp : rspOf st = F + 8#64)
    (h14 : reg st .r14 = sa) (hks : ∀ r ∈ probeKept, r ∈ ks) (h0 : (RegMm.mm0, xL .mm0) ∈ vr) :
    Same st st' :=
  ⟨leaf_same hwf O, by rw [O.rsp, senv_base0, hrsp]; rfl, by rw [O.r14 rfl, senv_base1, h14],
    fun r hr ↦ O.ks r (hks r hr), Links.lanes_of_xL (O.vr _ h0), O.hm.df⟩

/-- The bucket's end, `ctrl - 32 I`. -/
theorem eval_bucketEnd [Kraken.Labels] {env : Env} {I : Nat} (hrax : env.regs .rax = ctrl)
    (h : bucketIdx.eval env = BitVec.ofNat 64 I) :
    bucketEnd.eval env = ctrl - BitVec.ofNat 64 (32 * I) := by
  simp only [bucketEnd, Sym.eval, BinOp.apply, low_W64, ext_W64, h, hrax]
  rw [show shiftCount .W64 (BitVec.ofNat 64 5) = 5 from rfl]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Width.bits, Nat.shiftLeft_eq,
    Nat.mod_mul_mod]
  rw [Nat.mul_comm]

/-- An `EMPTY` mask's test. -/
theorem mask_test [Kraken.Labels] {env : Env} {M : Sym} {b : Bool} (hM : (M.eval env).toNat < 2 ^ 16)
    (h : (zeroOf M).not.eval env = b) : (M.eval env).toNat = 0 ↔ b = false := by
  simp only [SBool.eval] at h
  rw [eval_zeroOf hM] at h
  rw [← h]
  simp

variable [Host] {k : Nat}

/-! ## The scan of a group's matching bytes -/

/-- **A group's matching bytes** (`56`): from the mask `R` of `BitInv`, the machine reaches the hit
at `find?`'s byte, or, the group holding no hit, the miss at an `EMPTY` byte or the next group (RCX at
`16 + RDI + pos`, RDI 16 up). -/
theorem bit_loop (hok : E.Ok) (hp : Placed code k) (hA : ProbeAt E F sa vp ctrl t c st0) {pos : Nat}
    (hpos : pos ≤ t.mask) {D : BitVec 64} :
    ∀ n R j0 (st : MachineState), 16 - j0 < n → st.pc = Host.addrOf (k + 56) →
      Same st0 st.data → reg st.data .rcx = BitVec.ofNat 64 pos → reg st.data .rdi = D →
      reg st.data .r10 = BitVec.ofNat 64 R → R ≠ 0 → R < 2 ^ 16 → BitInv t c pos R j0 →
      GrpIn (st.data.zmms.get512 .mm1) t pos →
      Eventually E.tr (fun st' ↦
        (∃ j, (List.range 16).find? (t.hit c pos) = some j ∧
          Hit k ctrl st0 ((pos + j) &&& t.mask) st') ∨
        ((List.range 16).find? (t.hit c pos) = none ∧
          ((HasEmpty t pos ∧ Miss k st0 st') ∨
           (¬ HasEmpty t pos ∧ st'.pc = Host.addrOf (k + 49) ∧ Same st0 st'.data ∧
            reg st'.data .rcx = 16#64 + (D + BitVec.ofNat 64 pos) ∧
            reg st'.data .rdi = 16#64 + D)))) st
  | 0, _, _, _, h, _, _, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, R, j0, st, hn, hpc, hs, hrcx, hrdi, hr10, hR0, hR, hinv, hgrp => by
    have hA' := hA.of_same hs
    -- The lowest bit.
    obtain ⟨hbit, hlow, hb16⟩ := ctz_spec hR hR0
    set b := (BitVec.ofNat 32 R).ctz.toNat with hb
    obtain ⟨hj0b, -, hcb⟩ := hinv.lowest_ge hbit
    set I := (pos + b) &&& t.mask with hI
    have hIm : I ≤ t.mask := Nat.and_le_right
    have hfull : (t.ctrl I).toNat < 0x80 :=
      hA'.fullOf pos hpos b hb16 (by rw [hcb]; exact ProverAsm.Model.Segments.RawTable.h2_lt c)
    -- R8 the bucket, R9 its end.
    let env1 := senv F sa vp st.data [] []
    have hwf1 : env1.WFRo := senv_wf hA'.base (by simp) (fun i hi ↦ absurd hi (by simp))
    have hin1 : OIn E env1 := senv_in hA'.envE .nil
    have hm1 : Match env1 plainS st.data := match_body trivial hA'.rsp hA'.r14 trivial trivial trivial
    refine walk_exp hok hp bit_walk hwf1 hin1 ⟨trivial, trivial⟩ hpc hm1
      ⟨fun S1 hS1 st1 hm1' _ hpc1 ↦ ?_, trivial⟩
    have O1 := OkAt.of hm1' hS1
    have hs1 : Same st.data st1.data := leaf_sameP hwf1 O1 hA'.rsp hA'.r14
      (fun r hr ↦ by simp [hr]) (by simp [x0])
    have hidx : bucketIdx.eval env1 = BitVec.ofNat 64 I :=
      eval_bucketIdx hrcx hr10 hA'.rsi hA'.maskLt
    have hr8 : reg st1.data .r8 = BitVec.ofNat 64 I := (O1.rv (.r8, bucketIdx) (by simp)).trans hidx
    have hr9 : reg st1.data .r9 = ctrl - BitVec.ofNat 64 (32 * I) :=
      (O1.rv (.r9, bucketEnd) (by simp)).trans (eval_bucketEnd hA'.rax hidx)
    have hgrp1 : GrpIn (st1.data.zmms.get512 .mm1) t pos := fun q hq ↦
      (vbyte_congr (Links.lanes_of_xL (O1.vr (.mm1, xL .mm1) (by simp))) hq).trans (hgrp q hq)
    have hA1 := hA'.of_same hs1
    have hs01 : Same st0 st1.data := hs.trans hs1
    -- The bucket's key against the cell.
    obtain ⟨hkr, hkw⟩ := hA1.keyR I hIm hfull
    let env2 := senv F sa vp st1.data [(bucketA ctrl I, 32)] [3]
    have hwf2 : env2.WFRo := senv_wf hA1.base (by simpa using hkr)
      (fun i hi hro ↦ by simp at hi; subst hi; exact absurd (List.mem_singleton_self 3) hro)
    have hin2 : OIn E env2 := senv_in hA1.envE (.read (List.mem_singleton_self 3) (hA1.keyE I hIm hfull))
    have hb2 : env2.base 3 = bucketA ctrl I := senv_base (r := 0) rfl
    have hm2 : Match env2 cmpS st1.data :=
      match_body (rs := [(bucketA ctrl I, 32)]) ⟨rfl, trivial⟩ hA1.rsp hA1.r14
        ⟨by
          show reg st1.data .r9 = env2.base 3 + BitVec.ofInt 64 32
          rw [hr9, hb2]
          exact bucket_alias ctrl I, trivial⟩ trivial trivial
    have hkey : env2.load 3 0 4 = BitVec.ofNat 64 (t.key I) :=
      load0_eval (env := env2) (r := 3) (by rw [hb2]; exact hkw)
    have hzK : zK.eval env2 = decide (c = t.key I) :=
      eval_zK hA1.rdx hkey (by have := wordAt_lt hkw; omega)
    have hrcx1 : reg st1.data .rcx = BitVec.ofNat 64 pos := (O1.ks .rcx (by simp)).trans hrcx
    have hrdi1 : reg st1.data .rdi = D := (O1.ks .rdi (by simp)).trans hrdi
    have hr101 : reg st1.data .r10 = BitVec.ofNat 64 R := (O1.ks .r10 (by simp)).trans hr10
    have hzB : zB.eval env2 = !decide (R &&& (R - 1) = 0) :=
      eval_zB (env := env2) hr101 (by omega) hR
    refine walk_exp hok hp cmp_walk hwf2 hin2 (by simp [cmpE, AllOf, Stop.RetOk]) hpc1 hm2
      ⟨fun S hS st2 hm2' hc hpc2 ↦ ?_, fun S hS st2 hm2' hc hpc2 ↦ ?_,
        fun S hS st2 hm2' hc hpc2 ↦ ?_, fun S hS st2 hm2' hc hpc2 ↦ ?_, trivial⟩
    · -- The hit.
      have O := OkAt.of hm2' hS
      simp only [CondsOk, AllOf, hzK, decide_eq_true_eq, and_true] at hc
      have hs2 : Same st1.data st2.data := leaf_sameP hwf2 O hA1.rsp hA1.r14
        (fun r hr ↦ by simp [hr]) (by simp [x0])
      have hr9' : reg st2.data .r9 = ctrl - BitVec.ofNat 64 (32 * I) := by
        rw [O.rv (.r9, .ptr 3 32) (by simp)]
        show env2.base 3 + BitVec.ofInt 64 32 = _
        rw [hb2]
        exact (bucket_alias ctrl I).symm
      exact .done _ (.inl ⟨b, bitInv_hit hinv hbit hlow hc.symm, hpc2, hs01.trans hs2,
        (O.ks .r8 (by simp)).trans hr8, hr9'⟩)
    · -- The next matching byte.
      have O := OkAt.of hm2' hS
      simp only [CondsOk, AllOf, hzK, hzB, Bool.not_eq_eq_eq_not, Bool.not_true,
        decide_eq_false_iff_not, and_true] at hc
      obtain ⟨hR', hk⟩ := hc
      have hs2 : Same st1.data st2.data := leaf_sameP hwf2 O hA1.rsp hA1.r14
        (fun r hr ↦ by simp [hr]) (by simp [x0])
      have hlt : R &&& (R - 1) < 2 ^ 16 := Nat.lt_of_le_of_lt Nat.and_le_left hR
      have hgrp2 : GrpIn (st2.data.zmms.get512 .mm1) t pos := fun q hq ↦
        (vbyte_congr (Links.lanes_of_xL (O.vr (.mm1, xL .mm1) (by simp))) hq).trans (hgrp1 q hq)
      exact bit_loop hok hp hA hpos n (R &&& (R - 1)) (b + 1) st2 (by omega) hpc2 (hs01.trans hs2)
        ((O.ks .rcx (by simp)).trans hrcx1) ((O.ks .rdi (by simp)).trans hrdi1)
        ((O.rv (.r10, clrLow) (by simp)).trans (eval_clrLow (env := env2) hr101 (by omega) hR)) hR'
        hlt (bitInv_next hinv hbit hlow (Ne.symm hk)) hgrp2
    · -- No hit in the group, an `EMPTY` byte: the miss.
      have O := OkAt.of hm2' hS
      obtain ⟨hE, hB, hK, -⟩ := hc
      simp only [hzK, decide_eq_false_iff_not] at hK
      simp only [hzB, Bool.not_eq_false', decide_eq_true_eq] at hB
      have hE' := mask_test (env := env2) emptyMask1_lt hE
      have hinv' := bitInv_next hinv hbit hlow (Ne.symm hK)
      rw [hB] at hinv'
      have hemp : HasEmpty t pos := by
        by_contra hne
        exact absurd (hE'.1 ((emptyMask1_zero (env := env2) hgrp1).mpr hne)) (by decide)
      exact .done _ (.inr ⟨bitInv_none hinv', .inl ⟨hemp, hpc2, hs01.trans
        (leaf_sameP hwf2 O hA1.rsp hA1.r14 (fun _ h ↦ h) (by simp [x0])),
        O.rv (.r10, .lit 18446744073709551615) (by simp)⟩⟩)
    · -- No hit in the group, no `EMPTY` byte: the next group.
      have O := OkAt.of hm2' hS
      obtain ⟨hE, hB, hK, -⟩ := hc
      simp only [hzK, decide_eq_false_iff_not] at hK
      simp only [hzB, Bool.not_eq_false', decide_eq_true_eq] at hB
      have hE' := (mask_test (env := env2) emptyMask1_lt hE).2 rfl
      have hinv' := bitInv_next hinv hbit hlow (Ne.symm hK)
      rw [hB] at hinv'
      have hnemp : ¬ HasEmpty t pos := (emptyMask1_zero (env := env2) hgrp1).mp hE'
      refine .done _ (.inr ⟨bitInv_none hinv', .inr ⟨hnemp, hpc2, hs01.trans
        (leaf_sameP hwf2 O hA1.rsp hA1.r14 (fun _ h ↦ h) (by simp [x0])), ?_, ?_⟩⟩)
      · refine (O.rv (.rcx, _) List.mem_cons_self).trans ?_
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        change BitVec.ofNat 64 16 + (reg st1.data .rdi + reg st1.data .rcx) = _
        rw [hrdi1, hrcx1]
      · refine (O.rv (.rdi, _) (List.mem_cons_of_mem _ List.mem_cons_self)).trans ?_
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        change BitVec.ofNat 64 16 + reg st1.data .rdi = _
        rw [hrdi1]

/-! ## The groups -/

/-- **The groups** (`49`): from a group whose position and stride are those of a call of
`RawTable.probe`, a group of whose sequence within the fuel holds an `EMPTY` byte, the machine
reaches the hit at the bucket `probe` finds, or the miss where it finds none. -/
theorem group_loop (hok : E.Ok) (hp : Placed code k) (hA : ProbeAt E F sa vp ctrl t c st0) :
    ∀ fuel pos stride (st : MachineState), st.pc = Host.addrOf (k + 49) →
      Same st0 st.data → (reg st.data .rcx).toNat &&& t.mask = pos →
      (reg st.data .rdi).toNat = stride % 2 ^ 64 →
      (∃ n < fuel, HasEmpty t (stepPos t.mask n pos stride)) →
      Eventually E.tr (fun st' ↦
        (∃ i, t.probe c fuel pos stride = some i ∧ Hit k ctrl st0 i st') ∨
        (t.probe c fuel pos stride = none ∧ Miss k st0 st')) st
  | 0, _, _, _, _, _, _, _, ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)
  | fuel + 1, pos, stride, st, hpc, hs, hpos, hstr, hE => by
    have hA' := hA.of_same hs
    have hposm : pos ≤ t.mask := hpos ▸ Nat.and_le_right
    have hgr := hA'.grpR pos hposm
    let env := senv F sa vp st.data [(ctrl + BitVec.ofNat 64 pos, 16)] [3]
    have hwf : env.WFRo := senv_wf hA'.base (by simpa using hgr)
      (fun i hi hro ↦ by simp at hi; subst hi; exact absurd (List.mem_singleton_self 3) hro)
    have hin : OIn E env := senv_in hA'.envE (.read (List.mem_singleton_self 3) (hA'.grpE pos hposm))
    have hb3 : env.base 3 = ctrl + BitVec.ofNat 64 pos := senv_base (r := 0) rfl
    have hand : reg st.data .rcx &&& reg st.data .rsi = BitVec.ofNat 64 pos := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, hA'.rsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA'.maskLt, hpos,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hposm hA'.maskLt)]
    have hposE : posS.eval env = BitVec.ofNat 64 pos := by
      simp only [posS, Sym.eval, BinOp.apply, low_W64, ext_W64]
      exact hand
    have hm : Match env grpS st.data :=
      match_body (rs := [(ctrl + BitVec.ofNat 64 pos, 16)]) ⟨rfl, trivial⟩ hA'.rsp hA'.r14 trivial
        ⟨by
          show grpA.eval env = env.base 3 + BitVec.ofInt 64 0
          rw [grpA, eval_mkAdd64, eval_mkBin, ofInt0, hb3]
          show reg st.data .rax + posS.eval env = _
          rw [hA'.rax, hposE], trivial⟩ trivial
    -- The group's bytes.
    have hbyte : ∀ j < 16, ProverX64V3Clmul.Pool.Fixups.byteV env (grpL 3) j =
        (t.ctrl (pos + j)).toNat := fun j hj ↦ by
      rw [byteV_grpL 3 hj, hb3, ProverAsm.Runtime.add_ofNat_ofNat _ rfl]
      simp only [show env.mem0 = st.data.dmem from rfl]
      rw [hA'.ctrlB (pos + j) (by omega), Option.getD_some]
    -- The group's `h2` mask.
    have hbits : ∀ j, ((grpMask.eval env).toNat).testBit j =
        (decide (j < 16) && t.ctrl (pos + j) == h2 (foldHash c)) := fun j ↦ by
      rw [grpMask_testBit]
      by_cases hj : j < 16
      · rw [hbyte j hj, byteV_xL _ hj]
        simp only [show env.zmms .mm0 = st.data.zmms.get512 .mm0 from rfl]
        rw [hA'.h2 j hj, uint8_beq_toNat]
      · simp [hj]
    set R := (grpMask.eval env).toNat with hRdef
    have hinv : BitInv t c pos R 0 := bitInv_start hbits
    have hRlt : R < 2 ^ 16 := grpMask_lt
    -- The next group, from either walk.
    have hnext : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 49) → Same st0 st'.data →
        (List.range 16).find? (t.hit c pos) = none → ¬ HasEmpty t pos →
        reg st'.data .rcx = 16#64 + (reg st.data .rdi + BitVec.ofNat 64 pos) →
        reg st'.data .rdi = 16#64 + reg st.data .rdi →
        Eventually E.tr (fun st' ↦
          (∃ i, t.probe c (fuel + 1) pos stride = some i ∧ Hit k ctrl st0 i st') ∨
          (t.probe c (fuel + 1) pos stride = none ∧ Miss k st0 st')) st' := by
      intro st' hpc' hs' hf hne hrcx' hrdi'
      rw [probe_step hf hne]
      refine group_loop hok hp hA fuel ((pos + stride + 16) &&& t.mask) (stride + 16) st' hpc' hs'
        ?_ ?_ ?_
      · rw [hrcx']; exact next_pos hA'.maskLt hstr
      · rw [hrdi', BitVec.toNat_add, hstr, BitVec.toNat_ofNat]
        omega
      · obtain ⟨n, hn, hne'⟩ := hE
        rcases n with _ | n
        · exact absurd hne' hne
        · exact ⟨n, by omega, hne'⟩
    refine walk_exp hok hp grp_walk hwf hin (by simp [grpE, AllOf, Stop.RetOk]) hpc hm
      ⟨fun S hS st1 hm1 hc hpc1 ↦ ?_, fun S hS st1 hm1 hc hpc1 ↦ ?_,
        fun S hS st1 hm1 hc hpc1 ↦ ?_, trivial⟩
    · -- No `h2` byte, an `EMPTY` byte: the miss.
      have O := OkAt.of hm1 hS
      obtain ⟨hEm, hX, -⟩ := hc
      have hEm' := mask_test (env := env) emptyMask_lt hEm
      simp only [eval_zX, decide_eq_true_eq] at hX
      have hinv0 : BitInv t c pos 0 0 := hX ▸ hinv
      have hemp : HasEmpty t pos := by
        by_contra hne
        exact absurd (hEm'.1 ((emptyMask_zero hbyte).mpr hne)) (by decide)
      exact .done _ (.inr ⟨probe_miss (bitInv_none hinv0) hemp, hpc1, hs.trans
        (leaf_sameP hwf O hA'.rsp hA'.r14 (fun _ h ↦ h) (by simp [x0])), O.rv (.r10, .lit 18446744073709551615) (by simp)⟩)
    · -- No `h2` byte, no `EMPTY` byte: the next group.
      have O := OkAt.of hm1 hS
      obtain ⟨hEm, hX, -⟩ := hc
      have hEm' := (mask_test (env := env) emptyMask_lt hEm).2 rfl
      simp only [eval_zX, decide_eq_true_eq] at hX
      have hinv0 : BitInv t c pos 0 0 := hX ▸ hinv
      refine hnext st1 hpc1 (hs.trans (leaf_sameP hwf O hA'.rsp hA'.r14 (fun _ h ↦ h)
        (by simp [x0]))) (bitInv_none hinv0) ((emptyMask_zero hbyte).mp hEm') ?_ ?_
      · refine (O.rv (.rcx, _) List.mem_cons_self).trans ?_
        show BinOp.apply .add .W64 (BitVec.ofNat 64 16)
          (BinOp.apply .add .W64 (reg st.data .rdi) (posS.eval env)) = _
        rw [hposE]
        simp only [BinOp.apply, low_W64, ext_W64]
      · refine (O.rv (.rdi, _) (List.mem_cons_of_mem _ List.mem_cons_self)).trans ?_
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rfl
    · -- A matching byte: the scan.
      have O := OkAt.of hm1 hS
      obtain ⟨hX, -⟩ := hc
      simp only [eval_zX, decide_eq_false_iff_not] at hX
      have hs1 : Same st.data st1.data := leaf_sameP hwf O hA'.rsp hA'.r14
        (fun r hr ↦ by simp [hr]) (by simp [x0])
      have hgrp : GrpIn (st1.data.zmms.get512 .mm1) t pos := fun q hq ↦ by
        have hl := O.vr (.mm1, grpL 3) (by simp) (q / 8) (by
          rw [show AvxWidth.W512.bits = 512 from rfl]; omega)
        rw [vbyte, hl, ← hbyte q hq]
        rfl
      have hscan := bit_loop hok hp (hA.of_same hs) hposm 17 R 0 st1 (by omega) hpc1 hs1
        ((O.rv (.rcx, posS) (by simp)).trans hposE) (O.ks .rdi (by simp))
        ((O.rv (.r10, grpMask) (by simp)).trans (toNat_ofNat_toNat _).symm) hX hRlt hinv hgrp
      refine hscan.bindR fun st2 h ↦ ?_
      rcases h with ⟨j, hf, hpc2, hs2, hr8', hr9'⟩ |
        ⟨hf, ⟨hemp, hpc2, hs2, hr10'⟩ | ⟨hne, hpc2, hs2, hrcx', hrdi'⟩⟩
      · exact .done _ (.inl ⟨(pos + j) &&& t.mask, by simp only [RawTable.probe, hf], hpc2,
          hs.trans hs2, hr8', hr9'⟩)
      · exact .done _ (.inr ⟨probe_miss hf hemp, hpc2, hs.trans hs2, hr10'⟩)
      · exact hnext st2 hpc2 (hs.trans hs2) hf hne hrcx' hrdi'

end

end ProverX64V3Clmul.Execute.SegWalk.Spread
