module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.ProbeValues
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Env
public import ProverX64V3Clmul.Pool.Fixups.ProbeModel
public import ProverX64V3Clmul.Pool.Fixups.Probe

/-!
# `Segment::over` (x86-64): the overlay's probe on the machine

`probe_spec`: from the probe's first group (`.LBB522_1`, directive `37`) for the cell `c` in the
overlay `t` (its control bytes at `ctrl`), with R8 the hash and RDX zero, the machine reaches the
hit (`.LBB522_29`, `201`) at `RawTable.find`'s bucket `I`, RAX `ctrl - 48 I`, or `c` absent at
`.LBB522_6` (`70`) where `find` finds nothing. Memory, RSP, RDI, the registers of `probeKept`,
XMM0 and XMM3 are kept (`Same`). The probe ends because a group of the probe sequence holds an
`EMPTY` byte (`HasEmpty`, from the table's generic model).

The proof runs the walks of `Over.WalkProbe`, as `Pool.Fixups.Probe` runs `finish`'s copy:
`group_loop` over the groups (on `probe`'s fuel), and `bit_loop` over a group's matching bytes (on
the bytes left), whose mask meets `BitInv`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.Over

open ProverAsm.Runtime (RunCfg)
open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentOver
open ProverAsm.Runtime (WordAt bucketAt)
open ProverAsm.Model.Segments (RawTable Over foldHash h2 ctrlEmpty)
open ProverX64V3Clmul.Pool.Fixups (vbyte H2At BitInv bitInv_hit bitInv_next bitInv_none
  bitInv_start probe_hit probe_next ctz_spec load0_eval wordAt_lt bucket_alias toNat_ofNat_toNat and_mask_mod)

@[expose] public section

/-- XMM's 16 bytes are the group's at `pos`. -/
def GrpIn {V : Type} (z : BitVec 512) (t : RawTable V) (pos : Nat) : Prop :=
  ∀ q < 16, vbyte z q = (t.ctrl (pos + q)).toNat

/-- The group at `pos` holds an `EMPTY` byte. -/
def HasEmpty {V : Type} (t : RawTable V) (pos : Nat) : Prop := ∃ j < 16, t.ctrl (pos + j) = ctrlEmpty

/-- The group `n` steps on from position `pos` and stride `s`, as `probe` goes. -/
def stepPos (mask : Nat) : Nat → Nat → Nat → Nat
  | 0, pos, _ => pos
  | n + 1, pos, s => stepPos mask n ((pos + s + 16) &&& mask) (s + 16)

/-- **The overlay probe's facts at `st`**, the frame at `F`, the segment at `sa`: RSP and RDI, RAX
the control bytes, RCX the mask, ESI the cell `c`, XMM3's bytes its `h2`, XMM0's `EMPTY`; the
control bytes in memory, each group apart from the frame and the segment; a full bucket's key in
memory, apart from them; a group's full byte names a full bucket. -/
structure ProbeAt (E : RunCfg) (F sa ctrl : BitVec 64) (t : RawTable Over) (c : Nat) (st : MachineData) :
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
    Off E F sa st.dmem (bucketAt ctrl I) 4 ∧ WordAt st.dmem (bucketAt ctrl I) 4 (t.key I)
  fullOf : ∀ pos ≤ t.mask, ∀ j < 16, (t.ctrl (pos + j)).toNat < 0x80 →
    (t.ctrl ((pos + j) &&& t.mask)).toNat < 0x80
  maskLt : t.mask < 2 ^ 64

/-- What a run without writes keeps from `st0` in `st`, the registers `ks` among them. -/
def SameOn (ks : List Reg64) (st0 st : MachineData) : Prop :=
  st.dmem = st0.dmem ∧ rspOf st = rspOf st0 ∧ reg st .rdi = reg st0 .rdi ∧
    (∀ r ∈ ks, reg st r = reg st0 r) ∧
    (∀ j < 8, lane64 (st.zmms.get512 .mm0) j = lane64 (st0.zmms.get512 .mm0) j) ∧
    (∀ j < 8, lane64 (st.zmms.get512 .mm3) j = lane64 (st0.zmms.get512 .mm3) j) ∧ st.df = st0.df

/-- What the probe keeps from `st0` in `st`. -/
abbrev Same : MachineData → MachineData → Prop := SameOn probeKept

/-- The hit of a probe from `st0`: at `.LBB522_29`, RAX `ctrl - 48 I`. -/
def Hit [Host] (k : Nat) (st0 : MachineData) (I : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 201) ∧ SameOn (probeKept.erase .rax) st0 st.data ∧
    reg st.data .rax = (0 - BitVec.ofNat 64 (48 * I)) + reg st0 .rax

/-- The probe's miss from `st0`: at `.LBB522_6`. -/
def Miss [Host] (k : Nat) (st0 : MachineData) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 70) ∧ Same st0 st.data

end

public section

theorem SameOn.refl {ks : List Reg64} (st : MachineData) : SameOn ks st st :=
  ⟨rfl, rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩

theorem SameOn.trans {ks : List Reg64} {a b c : MachineData} (h1 : SameOn ks a b)
    (h2 : SameOn ks b c) : SameOn ks a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
    fun r hr ↦ (h2.2.2.2.1 r hr).trans (h1.2.2.2.1 r hr),
    fun j hj ↦ (h2.2.2.2.2.1 j hj).trans (h1.2.2.2.2.1 j hj),
    fun j hj ↦ (h2.2.2.2.2.2.1 j hj).trans (h1.2.2.2.2.2.1 j hj),
    h2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2⟩

theorem vbyte_congr {z z' : BitVec 512} (h : ∀ j < 8, lane64 z' j = lane64 z j) {q : Nat}
    (hq : q < 16) : vbyte z' q = vbyte z q := by
  rw [vbyte, vbyte, h _ (by omega)]

theorem ProbeAt.of_same {E : RunCfg} {F sa ctrl : BitVec 64} {t : RawTable Over} {c : Nat}
    {st0 st : MachineData} (h : ProbeAt E F sa ctrl t c st0) (hs : Same st0 st) :
    ProbeAt E F sa ctrl t c st := by
  obtain ⟨hd, hr, hdi, hk, h0, h3, -⟩ := hs
  refine ⟨hd ▸ h.base, hr.trans h.rsp, hdi.trans h.rdi,
    (hk .rax (by simp [probeKept])).trans h.rax, (hk .rcx (by simp [probeKept])).trans h.rcx,
    by rw [hk .rsi (by simp [probeKept])]; exact h.rsi,
    fun q hq ↦ (vbyte_congr h3 hq).trans (h.h2 q hq), fun q hq ↦ (vbyte_congr h0 hq).trans (h.ones q hq),
    hd ▸ h.ctrlB, hd ▸ h.grpR, hd ▸ h.keyR, h.fullOf, h.maskLt⟩

variable [Host] {k : Nat}

/-! ## Leaves -/

/-- A probe walk's leaf keeps memory, RSP, RDI, the registers `ks`, XMM0 and XMM3. -/
theorem leaf_same {F sa : BitVec 64} {st st' : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {S : SState} {ks : List Reg64} (hwf : (oenv F sa st rs ro).WFRo)
    (hm : Match (oenv F sa st rs ro) S st') (hst : rspOf st = F + 8#64) (hdi : reg st .rdi = sa)
    (hb : base S = true) (hk : keepsAll S ks = true) : SameOn ks st st' := by
  simp only [base, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨⟨⟨hrsp, hrdi⟩, hmem⟩, h0⟩, h3⟩ := hb
  refine ⟨hm.dmem_eq_ro hwf hmem, (oleaf_rsp hm hrsp).trans hst.symm,
    (oleaf_rdi hm hrdi).trans hdi.symm,
    fun r hr ↦ ProverX64V3Clmul.Pool.Fixups.reg_of_keepsAll (fun r v h ↦ hm.regs r v h) hk hr,
    fun j hj ↦ ?_, fun j hj ↦ ?_, hm.df⟩
  · rw [hm.vregs .mm0 _ h0 j (by rw [show AvxWidth.W512.bits = 512 from rfl]; omega)]
    simp [vlaneAt, xL, mkLanes, hj, Sym.eval]
    rfl
  · rw [hm.vregs .mm3 _ h3 j (by rw [show AvxWidth.W512.bits = 512 from rfl]; omega)]
    simp [vlaneAt, xL, mkLanes, hj, Sym.eval]
    rfl

/-- A leaf's vector register as its atom keeps its lanes. -/
theorem leaf_vreg {env : Env} {S : SState} {st' : MachineData} (hm : Match env S st') {r : RegMm}
    (h : S.vreg r = some (xL r)) : ∀ j < 8, lane64 (st'.zmms.get512 r) j = lane64 (env.zmms r) j := by
  intro j hj
  rw [hm.vregs r _ h j (by rw [show AvxWidth.W512.bits = 512 from rfl]; omega)]
  simp [vlaneAt, xL, mkLanes, hj, Sym.eval]

/-! ## The environment of a state -/

/-- `F + 24` and `F + 104` are 16-aligned when `F` is `8` modulo `16`. -/
theorem frameAl_ok {env : Env} (hF : (env.base 0).toNat % 16 = 8) :
    AllOf (fun p => (p.1.eval env).toNat < p.2) frameAl := by
  have h : ∀ o : Nat, (o + 8) % 16 = 0 → o < 2 ^ 63 →
      ((Sym.bin .and .W64 (.ptr 0 o) (.lit 15)).eval env).toNat < 1 := fun o ho ho' ↦ by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [BitVec.toNat_and, show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add, BitVec.toNat_ofInt]
    have : ((o : Int) % ((2 ^ 64 : Nat) : Int)).toNat = o := by omega
    rw [this]
    omega
  exact ⟨h 24 (by decide) (by decide), h 104 (by decide) (by decide), trivial⟩

/-- The state of a body cut: frame, segment, `rs`, read-only `ro`, the aliases `al`, XMM0 to XMM3
their atoms. -/
theorem match_body {F sa : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro sizes : List Nat} {al : List (Sym × Nat × Int)} (hreg : RegionsOk sizes rs)
    (hst : rspOf st = F + 8#64) (hdi : reg st .rdi = sa) (hF : F.toNat % 16 = 8)
    (hal : AllOf (fun p => p.1.eval (oenv F sa st rs ro) =
      (oenv F sa st rs ro).base p.2.1 + BitVec.ofInt 64 p.2.2) al) :
    Match (oenv F sa st rs ro) (withX (initRo ro (frameBytes :: 272 :: sizes) body [] frameAl al))
      st :=
  (((match_ofMachine_ro (m := st) (regions := (F, 184) :: (sa, 272) :: rs) (vars := fun _ ↦ 0)
    (ret := 0) (ro := ro) (sregions := frameBytes :: 272 :: sizes) (known := body) (labels := [])
    (bounds := frameAl) (aliases := al) (by simp only [RegionsOk, true_and]; exact hreg)
    (by unfold body; exact ⟨oenv_rsp hst, oenv_rdi hdi, trivial⟩) trivial (frameAl_ok (env := oenv F sa st rs ro) hF) hal).withVReg .mm0
      (vecOk_vreg .mm0)).withVReg .mm1 (vecOk_vreg .mm1) |>.withVReg .mm2 (vecOk_vreg .mm2)).withVReg
      .mm3 (vecOk_vreg .mm3)

/-! ## The `EMPTY` tests -/

omit [Host] in
theorem uint8_toNat_ff {b : UInt8} : b.toNat = 0xFF ↔ b = ctrlEmpty := by
  constructor
  · intro h; exact UInt8.toNat_inj.mp (by rw [h]; rfl)
  · rintro rfl; rfl

/-- XMM1's `EMPTY` mask is zero exactly when the group in it holds no `EMPTY` byte. -/
theorem emptyMask1_zero {V : Type} {env : Env} {t : RawTable V} {pos : Nat}
    (hg : GrpIn (env.zmms .mm1) t pos) (ho : H2At (env.zmms .mm0) 0xFF) :
    (emptyMask1.eval env).toNat = 0 ↔ ¬ HasEmpty t pos := by
  rw [mask_zero_iff (P := fun j ↦ decide (ProverX64V3Clmul.Pool.Fixups.byteV env (xL .mm1) j =
    ProverX64V3Clmul.Pool.Fixups.byteV env (xL .mm0) j)) emptyMask1_testBit]
  unfold HasEmpty
  constructor
  · rintro h ⟨j, hj, he⟩
    have := h j hj
    rw [byteV_xL _ hj, byteV_xL _ hj, hg j hj, ho j hj, he] at this
    simp only [decide_eq_false_iff_not] at this
    exact this rfl
  · intro h j hj
    rw [byteV_xL _ hj, byteV_xL _ hj, hg j hj, ho j hj, decide_eq_false_iff_not, uint8_toNat_ff]
    exact fun he ↦ h ⟨j, hj, he⟩

/-- The group's `EMPTY` mask is zero exactly when the group holds no `EMPTY` byte. -/
theorem emptyMask_zero {V : Type} {env : Env} {t : RawTable V} {pos : Nat}
    (hg : ∀ j < 16, ProverX64V3Clmul.Pool.Fixups.byteV env grpL j = (t.ctrl (pos + j)).toNat)
    (ho : H2At (env.zmms .mm0) 0xFF) :
    (emptyMask.eval env).toNat = 0 ↔ ¬ HasEmpty t pos := by
  rw [mask_zero_iff (P := fun j ↦ decide (ProverX64V3Clmul.Pool.Fixups.byteV env grpL j =
    ProverX64V3Clmul.Pool.Fixups.byteV env (xL .mm0) j)) emptyMask_testBit]
  unfold HasEmpty
  constructor
  · rintro h ⟨j, hj, he⟩
    have := h j hj
    rw [byteV_xL _ hj, hg j hj, ho j hj, he] at this
    simp only [decide_eq_false_iff_not] at this
    exact this rfl
  · intro h j hj
    rw [byteV_xL _ hj, hg j hj, ho j hj, decide_eq_false_iff_not, uint8_toNat_ff]
    exact fun he ↦ h ⟨j, hj, he⟩

theorem eval_not_zE {env : Env} :
    zE.not.eval env = !decide ((emptyMask.eval env).toNat = 0) := by
  show (!zE.eval env) = _
  rw [eval_zE]

theorem eval_not_zE1 {env : Env} :
    zE1.not.eval env = !decide ((emptyMask1.eval env).toNat = 0) := by
  show (!zE1.eval env) = _
  rw [eval_zE1]

/-- `match_body` with the further bounds `bd` before the frame's. -/
theorem match_bodyB {F sa : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro sizes : List Nat} {al : List (Sym × Nat × Int)} {bd : List (Sym × Nat)}
    (hreg : RegionsOk sizes rs)
    (hst : rspOf st = F + 8#64) (hdi : reg st .rdi = sa) (hF : F.toNat % 16 = 8)
    (hbd : AllOf (fun p => (p.1.eval (oenv F sa st rs ro)).toNat < p.2) bd)
    (hal : AllOf (fun p => p.1.eval (oenv F sa st rs ro) =
      (oenv F sa st rs ro).base p.2.1 + BitVec.ofInt 64 p.2.2) al) :
    Match (oenv F sa st rs ro)
      (withX (initRo ro (frameBytes :: 272 :: sizes) body [] (bd ++ frameAl) al)) st := by
  have hb : AllOf (fun p => (p.1.eval (oenv F sa st rs ro)).toNat < p.2) (bd ++ frameAl) := by
    have h2 := frameAl_ok (env := oenv F sa st rs ro) hF
    clear hal
    induction bd with
    | nil => exact h2
    | cons a l ih => exact ⟨hbd.1, ih hbd.2⟩
  exact (((match_ofMachine_ro (m := st) (regions := (F, 184) :: (sa, 272) :: rs) (vars := fun _ ↦ 0)
    (ret := 0) (ro := ro) (sregions := frameBytes :: 272 :: sizes) (known := body) (labels := [])
    (bounds := bd ++ frameAl) (aliases := al) (by simp only [RegionsOk, true_and]; exact hreg)
    (by unfold body; exact ⟨oenv_rsp hst, oenv_rdi hdi, trivial⟩) trivial hb hal).withVReg .mm0
      (vecOk_vreg .mm0)).withVReg .mm1 (vecOk_vreg .mm1) |>.withVReg .mm2 (vecOk_vreg .mm2)).withVReg
      .mm3 (vecOk_vreg .mm3)

/-- A leaf of a walk without writes keeps memory, RSP, RDI and the registers `ks`. -/
theorem leaf_sameK {F sa : BitVec 64} {st st' : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {S : SState} {ks : List Reg64} (hwf : (oenv F sa st rs ro).WFRo)
    (hm : Match (oenv F sa st rs ro) S st') (hst : rspOf st = F + 8#64) (hdi : reg st .rdi = sa)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) (hrdi : S.reg .rdi = some (.ptr 1 0))
    (hmem : S.mem = []) (h0 : S.vreg .mm0 = some (xL .mm0)) (h3 : S.vreg .mm3 = some (xL .mm3))
    (hk : keepsAll S ks = true) : SameOn ks st st' :=
  leaf_same hwf hm hst hdi (by simp [base, hrsp, hrdi, hmem, h0, h3]) hk

/-! ## The scan of a group's matching bytes -/

omit [Host] in
theorem byte_lt_ff (b : UInt8) : (b.toNat < 0x80) → b ≠ ctrlEmpty := fun h he ↦ by
  rw [he] at h; exact absurd h (by decide)

/-- **A group's matching bytes** (`.LBB522_2`, directive `44`): from the mask `R` of `BitInv`,
the machine reaches the hit at `find?`'s byte, or, the group holding no hit, the miss at an
`EMPTY` byte or `.LBB522_1` for the next group (R8 at `16 + RDX + pos`, RDX 16 up). -/
theorem bit_loop {E : RunCfg} (hE : E.Ok) (hp : Placed code k) {F sa ctrl : BitVec 64} {t : RawTable Over} {c pos : Nat}
    {st0 : MachineData} (hA : ProbeAt E F sa ctrl t c st0) (hF : F.toNat % 16 = 8)
    (hpos : pos ≤ t.mask) {D : BitVec 64} :
    ∀ n R j0 (st : MachineState), 16 - j0 < n → st.pc = Host.addrOf (k + 44) →
      Same st0 st.data → reg st.data .r8 = BitVec.ofNat 64 pos → reg st.data .rdx = D →
      reg st.data .r9 = BitVec.ofNat 64 R → R ≠ 0 → R < 2 ^ 16 → BitInv t c pos R j0 →
      GrpIn (st.data.zmms.get512 .mm1) t pos →
      Eventually E.tr (fun st' ↦
        (∃ j, (List.range 16).find? (t.hit c pos) = some j ∧ Hit k st0 ((pos + j) &&& t.mask) st') ∨
        ((List.range 16).find? (t.hit c pos) = none ∧
          ((HasEmpty t pos ∧ Miss k st0 st') ∨
           (¬ HasEmpty t pos ∧ st'.pc = Host.addrOf (k + 37) ∧ Same st0 st'.data ∧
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
    -- `wBit`: R10 the bucket's offset.
    let env1 := oenv F sa st.data [] []
    have hwf1 : env1.WFRo := oenv_wf hA'.base (by simp) (.inl (by simp))
    have hin1 : OIn E env1 := oenv_in hA'.base (by simp) (by simp)
    have hm1 : Match env1 segS st.data :=
      match_body (rs := []) (sizes := []) (al := []) trivial hA'.rsp hA'.rdi hF trivial
    obtain ⟨hb1, hr10, hk1, hv1⟩ := wBit_S0
    refine walk_in hE hp wBit_eq hwf1 hin1 (by simp [AllOf, Stop.RetOk]) hpc hm1
      ⟨fun st1 ⟨hm1', _, hpc1⟩ ↦ ?_, trivial⟩
    simp only [Stop.Ok] at hpc1
    have hs1 : Same st.data st1.data := leaf_same hwf1 hm1' hA'.rsp hA'.rdi hb1
      (by simp only [keepsAll, List.all_cons] at hk1 ⊢; simp_all)
    have hk1' : ∀ r ∈ [Reg64.r8, .r9, .rdx], reg st1.data r = reg st.data r :=
      fun r hr ↦ ProverX64V3Clmul.Pool.Fixups.reg_of_keepsAll (fun r v h ↦ hm1'.regs r v h) hk1
        (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl <;> simp)
    have hoff : reg st1.data .r10 = 0 - BitVec.ofNat 64 (48 * I) :=
      (hm1'.regs .r10 _ hr10).trans (eval_bucketOff (eval_bucketIdx hr8 hr9 hA'.rcx hA'.maskLt))
    have hgrp1 : GrpIn (st1.data.zmms.get512 .mm1) t pos := fun q hq ↦
      (vbyte_congr (leaf_vreg hm1' hv1) hq).trans (hgrp q hq)
    have hA1 := hA'.of_same hs1
    -- `wCmp`: the bucket's key against the cell.
    obtain ⟨hkr, hkw⟩ := hA1.keyR I hIm hfull
    let env2 := oenv F sa st1.data [(bucketAt ctrl I, 4)] [2]
    have hwf2 : env2.WFRo := oenv_wf hA1.base (by simpa using hkr) (.inl (by simp))
    have hin2 : OIn E env2 := oenv_in hA1.base (by simpa using hkr) (by simp)
    have hb2 : env2.base 2 = bucketAt ctrl I := oenv_base (r := 0) rfl
    have hm2 : Match env2 cmpS st1.data :=
      match_body (rs := [(bucketAt ctrl I, 4)]) (sizes := [4]) ⟨rfl, trivial⟩ hA1.rsp hA1.rdi hF
        ⟨by
          show (mkAdd64 (.reg .rax) (.reg .r10)).eval env2 = env2.base 2 + BitVec.ofInt 64 48
          rw [eval_mkAdd64]
          change reg st1.data .rax + reg st1.data .r10 = _
          rw [hA1.rax, hoff, hb2]
          exact bucket_alias ctrl I, trivial⟩
    have hkey : env2.load 2 0 4 = BitVec.ofNat 64 (t.key I) :=
      load0_eval (env := env2) (r := 2) (by rw [hb2]; exact hkw)
    have hzK : zK.eval env2 = decide (c = t.key I) :=
      eval_zK hA1.rsi hkey (by have := wordAt_lt hkw; omega)
    have hr81 : reg st1.data .r8 = BitVec.ofNat 64 pos := (hk1' .r8 (by simp)).trans hr8
    have hrdx1 : reg st1.data .rdx = D := (hk1' .rdx (by simp)).trans hrdx
    have hr91 : reg st1.data .r9 = BitVec.ofNat 64 R := (hk1' .r9 (by simp)).trans hr9
    have hs01 : Same st0 st1.data := hs.trans hs1
    obtain ⟨hb2a, hrax2, hk2a⟩ := wCmp_S0
    obtain ⟨hb2b, hr9b, hk2b, hv2b⟩ := wCmp_S1
    obtain ⟨hb2c, hk2c⟩ := wCmp_S2
    obtain ⟨hb2d, hr8d, hrdxd, hk2d⟩ := wCmp_S3
    refine walk_in hE hp wCmp_eq hwf2 hin2 (by simp [AllOf, Stop.RetOk]) hpc1 hm2
      ⟨fun st2 ⟨hm2', hc, hpc2⟩ ↦ ?_, fun st2 ⟨hm2', hc, hpc2⟩ ↦ ?_,
        fun st2 ⟨hm2', hc, hpc2⟩ ↦ ?_, fun st2 ⟨hm2', hc, hpc2⟩ ↦ ?_, trivial⟩
    · -- The hit.
      simp only [CondsOk, AllOf, hzK, decide_eq_true_eq, and_true] at hc
      have hs2 : SameOn (probeKept.erase .rax) st1.data st2.data :=
        leaf_same hwf2 hm2' hA1.rsp hA1.rdi hb2a hk2a
      have hrax : reg st2.data .rax = (0 - BitVec.ofNat 64 (48 * I)) + reg st0 .rax := by
        refine (hm2'.regs .rax _ hrax2).trans ?_
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        change reg st1.data .r10 + reg st1.data .rax = _
        rw [hoff, hs01.2.2.2.1 .rax (by simp [probeKept])]
      have hsub : ∀ r ∈ probeKept.erase .rax, r ∈ probeKept := fun r hr ↦ List.mem_of_mem_erase hr
      have hs01' : SameOn (probeKept.erase .rax) st0 st1.data :=
        ⟨hs01.1, hs01.2.1, hs01.2.2.1, fun r hr ↦ hs01.2.2.2.1 r (hsub r hr), hs01.2.2.2.2⟩
      exact .done _ (.inl ⟨b, bitInv_hit hinv hbit hlow hc.symm, hpc2, hs01'.trans hs2, hrax⟩)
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
      exact bit_loop hE hp hA hF hpos n (R &&& (R - 1)) (b + 1) st2 (by omega) hpc2 (hs01.trans hs2')
        ((hs2.2.2.2.1 .r8 (by simp)).trans hr81) ((hs2.2.2.2.1 .rdx (by simp)).trans hrdx1)
        ((hm2'.regs .r9 _ hr9b).trans (eval_clrLow hr91 (by omega) hR)) hR' hlt
        (bitInv_next hinv hbit hlow (Ne.symm hk)) hgrp2
    · -- No hit in the group, an `EMPTY` byte: the miss.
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

omit [Host] in
/-- A group without a hit, holding an `EMPTY` byte: the probe finds nothing. -/
theorem probe_miss {V : Type} {t : RawTable V} {c pos stride fuel : Nat}
    (hf : (List.range 16).find? (t.hit c pos) = none) (he : HasEmpty t pos) :
    t.probe c (fuel + 1) pos stride = none := by
  obtain ⟨j, hj, hje⟩ := he
  have hany : ((List.range 16).any fun j ↦ t.ctrl (pos + j) == ctrlEmpty) = true :=
    List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, by simp [hje]⟩
  simp only [RawTable.probe, hf, hany, ↓reduceIte]

omit [Host] in
/-- A group without a hit or an `EMPTY` byte: the probe goes on to the next group. -/
theorem probe_step {V : Type} {t : RawTable V} {c pos stride fuel : Nat}
    (hf : (List.range 16).find? (t.hit c pos) = none) (he : ¬ HasEmpty t pos) :
    t.probe c (fuel + 1) pos stride = t.probe c fuel ((pos + stride + 16) &&& t.mask) (stride + 16) := by
  have hany : ((List.range 16).any fun j ↦ t.ctrl (pos + j) == ctrlEmpty) = false := by
    rw [List.any_eq_false]
    intro j hj
    simp only [beq_iff_eq]
    exact fun hje ↦ he ⟨j, List.mem_range.mp hj, hje⟩
  simp only [RawTable.probe, hf, hany, Bool.false_eq_true, ↓reduceIte]

omit [Host] in
/-- The next group's position from R8 at `16 + (RDX + pos)`. -/
theorem next_pos {V : Type} {t : RawTable V} {pos stride : Nat} {D : BitVec 64} (hm : t.mask < 2 ^ 64)
    (hD : D.toNat = stride % 2 ^ 64) :
    (16#64 + (D + BitVec.ofNat 64 pos)).toNat &&& t.mask = (pos + stride + 16) &&& t.mask := by
  rw [BitVec.toNat_add, BitVec.toNat_add, hD, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    ← and_mask_mod (x := pos + stride + 16) hm]
  congr 1
  omega

/-- **The groups** (`.LBB522_1`, directive `37`): from a group whose position and stride are those
of a call of `RawTable.probe`, a group of whose sequence within the fuel holds an `EMPTY` byte, the
machine reaches the hit at the bucket `probe` finds, or the miss where it finds none. -/
theorem group_loop {E : RunCfg} (hE : E.Ok) (hp : Placed code k) {F sa ctrl : BitVec 64} {t : RawTable Over} {c : Nat}
    {st0 : MachineData} (hA : ProbeAt E F sa ctrl t c st0) (hF : F.toNat % 16 = 8) :
    ∀ fuel pos stride (st : MachineState), st.pc = Host.addrOf (k + 37) →
      Same st0 st.data → (reg st.data .r8).toNat &&& t.mask = pos →
      (reg st.data .rdx).toNat = stride % 2 ^ 64 →
      (∃ n < fuel, HasEmpty t (stepPos t.mask n pos stride)) →
      Eventually E.tr (fun st' ↦
        (∃ i, t.probe c fuel pos stride = some i ∧ Hit k st0 i st') ∨
        (t.probe c fuel pos stride = none ∧ Miss k st0 st')) st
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
    obtain ⟨hb0, hk0⟩ := wGrp_S0
    obtain ⟨hb1, hr81, hrdx1, hk1⟩ := wGrp_S1
    obtain ⟨hb2', hr82, hr92, hk2, hv2⟩ := wGrp_S2
    -- The next group, from either walk.
    have hnext : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 37) → Same st0 st'.data →
        (List.range 16).find? (t.hit c pos) = none → ¬ HasEmpty t pos →
        reg st'.data .r8 = 16#64 + (reg st.data .rdx + BitVec.ofNat 64 pos) →
        reg st'.data .rdx = 16#64 + reg st.data .rdx →
        Eventually E.tr (fun st' ↦
          (∃ i, t.probe c (fuel + 1) pos stride = some i ∧ Hit k st0 i st') ∨
          (t.probe c (fuel + 1) pos stride = none ∧ Miss k st0 st')) st' := by
      intro st' hpc' hs' hf hne hr8' hrdx'
      rw [probe_step hf hne]
      refine group_loop hE hp hA hF fuel ((pos + stride + 16) &&& t.mask) (stride + 16) st' hpc' hs'
        ?_ ?_ ?_
      · rw [hr8']; exact next_pos hA'.maskLt hstr
      · rw [hrdx', BitVec.toNat_add, hstr, BitVec.toNat_ofNat]
        omega
      · obtain ⟨n, hn, hne'⟩ := hEr
        rcases n with _ | n
        · exact absurd hne' hne
        · exact ⟨n, by omega, hne'⟩
    refine walk_in hE hp wGrp_eq hwf hin (by simp [AllOf, Stop.RetOk]) hpc hm
      ⟨fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_,
        fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
    · -- No `h2` byte, an `EMPTY` byte: the miss.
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
      have hscan := bit_loop hE hp (hA.of_same hs) hF hposm 17 R 0 st1 (by omega) hpc1 hs1'
        hr8 hrdx hr9 hX hRlt hinv hgrp
      refine hscan.bindR fun st2 h ↦ ?_
      rcases h with ⟨j, hf, hpc2, hs2, hrax⟩ | ⟨hf, ⟨hemp, hpc2, hs2⟩ | ⟨hne, hpc2, hs2, hr8', hrdx'⟩⟩
      · have hsub : ∀ r ∈ probeKept.erase .rax, r ∈ probeKept := fun r hr ↦ List.mem_of_mem_erase hr
        have hs' : SameOn (probeKept.erase .rax) st0 st.data :=
          ⟨hs.1, hs.2.1, hs.2.2.1, fun r hr ↦ hs.2.2.2.1 r (hsub r hr), hs.2.2.2.2⟩
        refine .done _ (.inl ⟨(pos + j) &&& t.mask, by simp only [RawTable.probe, hf], hpc2,
          hs'.trans hs2, ?_⟩)
        rw [hrax, hs.2.2.2.1 .rax (by simp [probeKept])]
      · exact .done _ (.inr ⟨probe_miss hf hemp, hpc2, hs.trans hs2⟩)
      · exact hnext st2 hpc2 (hs.trans hs2) hf hne hr8' hrdx'

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.Over
