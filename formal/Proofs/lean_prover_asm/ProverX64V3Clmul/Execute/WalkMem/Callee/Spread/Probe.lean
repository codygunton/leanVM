module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.ProbeLeaves
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Values
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Env
public import ProverX64V3Clmul.Pool.Fixups.ProbeModel

/-!
# `Mem::spread` (x86-64): the links' probe on the machine

`probe_spec`: from the probe's first group (`.LMemSpread_4`, directive `49`) for the cell `c` in
the links' table `t` (its control bytes at `ctrl`, RBX), RCX the hash and RDI zero, the machine
reaches the hit (`.LMemSpread_9`, `83`) at `RawTable.find`'s bucket `I`, R8 `I` and R9 the bucket's
end `ctrl - 32 I`, or `c` absent at `.LMemSpread_15` (`113`), R10 `-1`, where `find` finds nothing.
Memory, RSP, R12, R15, the registers of `probeKept` and XMM0 are kept (`Same`). The probe ends
because a group of the probe sequence holds an `EMPTY` byte (`HasEmpty`).

As `Segment::over`'s (`SegWalk.Callee.Over.Probe`): `group_loop` over the groups (on `probe`'s
fuel), and `bit_loop` over a group's matching bytes (on the bytes left), whose mask meets `BitInv`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Execute.MemSpread
open ProverAsm.Runtime (WordAt)
open ProverAsm.Model.Segments (RawTable foldHash h2 ctrlEmpty)
open ProverX64V3Clmul.Pool.Fixups (vbyte H2At BitInv bitInv_hit bitInv_next bitInv_none
  bitInv_start probe_hit probe_next ctz_spec load0_eval wordAt_lt and_mask_mod)

@[expose] public section

/-- Bucket `I`'s 32 bytes, `32 (I + 1)` below the control bytes. -/
def bucketA (ctrl : BitVec 64) (I : Nat) : BitVec 64 := ctrl - BitVec.ofNat 64 (32 * (I + 1))

/-- The group `n` steps on from position `pos` and stride `s`, as `probe` goes. -/
def stepPos (mask : Nat) : Nat → Nat → Nat → Nat
  | 0, pos, _ => pos
  | n + 1, pos, s => stepPos mask n ((pos + s + 16) &&& mask) (s + 16)

/-- **The links' probe's facts at `st`**, the frame at `F`, the `Mem` at `ma`, `v` at `vp`: RSP,
R12, R15; RBX the control bytes, RSI the mask, EDX the cell `c`, XMM0's bytes its `h2`; the control
bytes in memory, each group off the frame and the `Mem`; a full bucket's key in memory, off them;
a group's full byte names a full bucket. -/
structure ProbeAt (F ma vp ctrl : BitVec 64) (t : RawTable (List Nat)) (c : Nat) (st : MachineData) :
    Prop where
  base : Base F ma vp st.dmem
  rsp : rspOf st = F + 8#64
  r12 : reg st .r12 = ma
  r15 : reg st .r15 = vp
  rbx : reg st .rbx = ctrl
  rsi : reg st .rsi = BitVec.ofNat 64 t.mask
  rdx : (reg st .rdx).toNat % 2 ^ 32 = c
  h2 : H2At (st.zmms.get512 .mm0) (h2 (foldHash c)).toNat
  ctrlB : ∀ j < t.mask + 16, st.dmem.get? (ctrl + BitVec.ofNat 64 j) = some (t.ctrl j)
  grpR : ∀ pos ≤ t.mask, Off F ma st.dmem (ctrl + BitVec.ofNat 64 pos) 16
  keyR : ∀ I ≤ t.mask, (t.ctrl I).toNat < 0x80 →
    Off F ma st.dmem (bucketA ctrl I) 32 ∧ WordAt st.dmem (bucketA ctrl I) 4 (t.key I)
  fullOf : ∀ pos ≤ t.mask, ∀ j < 16, (t.ctrl (pos + j)).toNat < 0x80 →
    (t.ctrl ((pos + j) &&& t.mask)).toNat < 0x80
  maskLt : t.mask < 2 ^ 64

/-- What a run without writes keeps from `st0` in `st`, the registers `ks` among them. -/
def SameOn (ks : List Reg64) (st0 st : MachineData) : Prop :=
  st.dmem = st0.dmem ∧ rspOf st = rspOf st0 ∧ reg st .r12 = reg st0 .r12 ∧
    reg st .r15 = reg st0 .r15 ∧ (∀ r ∈ ks, reg st r = reg st0 r) ∧
    (∀ j < 8, lane64 (st.zmms.get512 .mm0) j = lane64 (st0.zmms.get512 .mm0) j) ∧ st.df = st0.df

/-- What the probe keeps from `st0` in `st`. -/
abbrev Same : MachineData → MachineData → Prop := SameOn probeKept

/-- The hit of a probe from `st0`: at `.LMemSpread_9`, R8 the bucket `I`, R9 its end. -/
def Hit [Host] (k : Nat) (ctrl : BitVec 64) (st0 : MachineData) (I : Nat) (st : MachineState) :
    Prop :=
  st.pc = Host.addrOf (k + 83) ∧ Same st0 st.data ∧ reg st.data .r8 = BitVec.ofNat 64 I ∧
    reg st.data .r9 = ctrl - BitVec.ofNat 64 (32 * I)

/-- The probe's miss from `st0`: at `.LMemSpread_15`, R10 `-1` (`None`). -/
def Miss [Host] (k : Nat) (st0 : MachineData) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 113) ∧ Same st0 st.data ∧ reg st.data .r10 = 18446744073709551615#64

end

public section

theorem SameOn.refl {ks : List Reg64} (st : MachineData) : SameOn ks st st :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩

theorem SameOn.trans {ks : List Reg64} {a b c : MachineData} (h1 : SameOn ks a b)
    (h2 : SameOn ks b c) : SameOn ks a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    fun r hr ↦ (h2.2.2.2.2.1 r hr).trans (h1.2.2.2.2.1 r hr),
    fun j hj ↦ (h2.2.2.2.2.2.1 j hj).trans (h1.2.2.2.2.2.1 j hj),
    h2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2⟩

theorem SameOn.mono {ks ks' : List Reg64} {a b : MachineData} (h : SameOn ks a b)
    (hs : ∀ r ∈ ks', r ∈ ks) : SameOn ks' a b :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun r hr ↦ h.2.2.2.2.1 r (hs r hr), h.2.2.2.2.2⟩

theorem vbyte_congr {z z' : BitVec 512} (h : ∀ j < 8, lane64 z' j = lane64 z j) {q : Nat}
    (hq : q < 16) : vbyte z' q = vbyte z q := by
  rw [vbyte, vbyte, h _ (by omega)]

theorem ProbeAt.of_same {F ma vp ctrl : BitVec 64} {t : RawTable (List Nat)} {c : Nat}
    {st0 st : MachineData} (h : ProbeAt F ma vp ctrl t c st0) (hs : Same st0 st) :
    ProbeAt F ma vp ctrl t c st := by
  obtain ⟨hd, hr, h12, h15, hk, h0, -⟩ := hs
  refine ⟨hd ▸ h.base, hr.trans h.rsp, h12.trans h.r12, h15.trans h.r15,
    (hk .rbx (by simp [probeKept])).trans h.rbx, (hk .rsi (by simp [probeKept])).trans h.rsi,
    by rw [hk .rdx (by simp [probeKept])]; exact h.rdx,
    fun q hq ↦ (vbyte_congr h0 hq).trans (h.h2 q hq),
    hd ▸ h.ctrlB, hd ▸ h.grpR, hd ▸ h.keyR, h.fullOf, h.maskLt⟩

variable [Host] {k : Nat}

/-! ## Leaves -/

/-- A probe walk's leaf keeps memory, RSP, R12, R15, the registers `ks` and XMM0. -/
theorem leaf_same {F ma vp : BitVec 64} {st st' : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {S : SState} {ks : List Reg64} (hwf : (senv F ma vp st rs ro).WFRo)
    (hm : Match (senv F ma vp st rs ro) S st') (hst : rspOf st = F + 8#64) (h12 : reg st .r12 = ma)
    (h15 : reg st .r15 = vp) (hb : baseOk S = true) (hmem : S.mem = [])
    (hk : keepsAll S ks = true) : SameOn ks st st' := by
  simp only [baseOk, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨⟨hrsp, hr12⟩, hr15⟩, h0⟩ := hb
  refine ⟨hm.dmem_eq_ro hwf hmem, ?_, ?_, ?_,
    fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm.regs r v h) hk hr, ?_, hm.df⟩
  · show st'.regs.get64 .rsp = _
    rw [leaf_ptr hm hrsp, senv_base0, hst]; rfl
  · show st'.regs.get64 .r12 = _
    rw [leaf_ptr hm hr12, senv_base1, h12, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · show st'.regs.get64 .r15 = _
    rw [leaf_ptr hm hr15, senv_base2, h15, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · exact leaf_vreg hm h0

/-- The state of a probe cut: `bodyS` with no register known. -/
theorem match_probe {F ma vp ctrl : BitVec 64} {t : RawTable (List Nat)} {c : Nat}
    {st : MachineData} (hA : ProbeAt F ma vp ctrl t c st) {rs : List (BitVec 64 × Nat)}
    {ro sizes : List Nat} {kn : List (Reg64 × Sym)} {al : List (Sym × Nat × Int)}
    (hreg : RegionsOk sizes rs)
    (hk : AllOf (fun p => st.regs.get64 p.1 = p.2.eval (senv F ma vp st rs ro)) kn)
    (hal : AllOf (fun p => p.1.eval (senv F ma vp st rs ro) =
      (senv F ma vp st rs ro).base p.2.1 + BitVec.ofInt 64 p.2.2) al) :
    Match (senv F ma vp st rs ro) (bodyS ro sizes kn [] al) st :=
  match_body hreg hk hA.rsp hA.r12 hA.r15 trivial hal

/-! ## The scan of a group's matching bytes -/

omit [Host] in
theorem byte_lt_ff (b : UInt8) : (b.toNat < 0x80) → b ≠ ctrlEmpty := fun h he ↦ by
  rw [he] at h; exact absurd h (by decide)

omit [Host] in
theorem uint8_beq_toNat (a b : UInt8) : decide (a.toNat = b.toNat) = (a == b) := by
  by_cases h : a = b
  · simp [h]
  · have : a.toNat ≠ b.toNat := fun he ↦ h (UInt8.toNat_inj.mp he)
    simp [h, this]

omit [Host] in
/-- `ctrl - 32 I` as the bucket's region base plus `32`. -/
theorem bucket_alias (ctrl : BitVec 64) (I : Nat) :
    ctrl - BitVec.ofNat 64 (32 * I) = bucketA ctrl I + BitVec.ofInt 64 32 := by
  unfold bucketA
  rw [show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 from rfl, show 32 * (I + 1) = 32 * I + 32 by omega,
    BitVec.ofNat_add]
  bv_omega

/-- **A group's matching bytes** (`.LMemSpread_5`, directive `56`): from the mask `R` of `BitInv`,
the machine reaches the hit at `find?`'s byte, or, the group holding no hit, the miss at an
`EMPTY` byte or `.LMemSpread_4` for the next group (RCX at `16 + RDI + pos`, RDI 16 up). -/
theorem bit_loop (hp : Placed code k) {F ma vp ctrl : BitVec 64} {t : RawTable (List Nat)}
    {c pos : Nat} {st0 : MachineData} (hA : ProbeAt F ma vp ctrl t c st0) (hpos : pos ≤ t.mask)
    {D : BitVec 64} :
    ∀ n R j0 (st : MachineState), 16 - j0 < n → st.pc = Host.addrOf (k + 56) →
      Same st0 st.data → reg st.data .rcx = BitVec.ofNat 64 pos → reg st.data .rdi = D →
      reg st.data .r10 = BitVec.ofNat 64 R → R ≠ 0 → R < 2 ^ 16 → BitInv t c pos R j0 →
      GrpIn (st.data.zmms.get512 .mm1) t pos →
      Eventually (step1 Host.exe) (fun st' ↦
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
    -- `wBit`: R8 the bucket, R9 its end.
    let env1 := senv F ma vp st.data [] []
    have hwf1 : env1.WFRo := senv_wf hA'.base (by simp) (fun i hi ↦ absurd hi (by simp))
    have hm1 : Match env1 bitS st.data :=
      match_probe hA' (rs := []) (sizes := []) (kn := []) (al := []) trivial trivial trivial
    obtain ⟨hb1, hmem1, hk1, hr8b, hr9b, hv1⟩ := wBit_S0
    refine walk_then hp wBit_eq hwf1 (by simp [AllOf, Stop.RetOk]) hpc hm1
      ⟨fun st1 ⟨hm1', _, hpc1⟩ ↦ ?_, trivial⟩
    simp only [Stop.Ok] at hpc1
    have hs1' : SameOn (.rcx :: .rdi :: .r10 :: probeKept) st.data st1.data :=
      leaf_same hwf1 hm1' hA'.rsp hA'.r12 hA'.r15 hb1 hmem1 hk1
    have hs1 : Same st.data st1.data := hs1'.mono fun r hr ↦ by simp [hr]
    have hidx : bucketIdx.eval env1 = BitVec.ofNat 64 I :=
      eval_bucketIdx hrcx hr10 hA'.rsi hA'.maskLt
    have hr8 : reg st1.data .r8 = BitVec.ofNat 64 I := (hm1'.regs .r8 _ hr8b).trans hidx
    have hr9 : reg st1.data .r9 = ctrl - BitVec.ofNat 64 (32 * I) :=
      (hm1'.regs .r9 _ hr9b).trans (eval_bucketEnd hA'.rbx hidx)
    have hgrp1 : GrpIn (st1.data.zmms.get512 .mm1) t pos := fun q hq ↦
      (vbyte_congr (leaf_vreg hm1' hv1) hq).trans (hgrp q hq)
    have hA1 := hA'.of_same hs1
    -- `wCmp`: the bucket's key against the cell.
    obtain ⟨hkr, hkw⟩ := hA1.keyR I hIm hfull
    let env2 := senv F ma vp st1.data [(bucketA ctrl I, 32)] [3]
    have hwf2 : env2.WFRo := senv_wf hA1.base (by simpa using hkr)
      (fun i hi hro ↦ by simp at hi; subst hi; exact absurd (List.mem_singleton_self 3) hro)
    have hb2 : env2.base 3 = bucketA ctrl I := senv_base (r := 0) rfl
    have hm2 : Match env2 cmpS st1.data :=
      match_probe hA1 (rs := [(bucketA ctrl I, 32)]) (sizes := [32]) ⟨rfl, trivial⟩
        ⟨by
          show reg st1.data .r9 = env2.base 3 + BitVec.ofInt 64 32
          rw [hr9, hb2]
          exact bucket_alias ctrl I, trivial⟩ trivial
    have hkey : env2.load 3 0 4 = BitVec.ofNat 64 (t.key I) :=
      load0_eval (env := env2) (r := 3) (by rw [hb2]; exact hkw)
    have hzK : zK.eval env2 = decide (c = t.key I) :=
      eval_zK hA1.rdx hkey (by have := wordAt_lt hkw; omega)
    have hrcx1 : reg st1.data .rcx = BitVec.ofNat 64 pos := (hs1'.2.2.2.2.1 .rcx (by simp)).trans hrcx
    have hrdi1 : reg st1.data .rdi = D := (hs1'.2.2.2.2.1 .rdi (by simp)).trans hrdi
    have hr101 : reg st1.data .r10 = BitVec.ofNat 64 R := (hs1'.2.2.2.2.1 .r10 (by simp)).trans hr10
    have hs01 : Same st0 st1.data := hs.trans hs1
    obtain ⟨hb2a, hmem2a, hk2a, hr92a⟩ := wCmp_S0
    obtain ⟨hb2b, hmem2b, hk2b, hr10b, hv2b⟩ := wCmp_S1
    obtain ⟨hb2c, hmem2c, hk2c, hr10c⟩ := wCmp_S2
    obtain ⟨hb2d, hmem2d, hk2d, hrcxd, hrdid⟩ := wCmp_S3
    refine walk_then hp wCmp_eq hwf2 (by simp [AllOf, Stop.RetOk]) hpc1 hm2
      ⟨fun st2 ⟨hm2', hc, hpc2⟩ ↦ ?_, fun st2 ⟨hm2', hc, hpc2⟩ ↦ ?_,
        fun st2 ⟨hm2', hc, hpc2⟩ ↦ ?_, fun st2 ⟨hm2', hc, hpc2⟩ ↦ ?_, trivial⟩
    · -- The hit.
      simp only [CondsOk, AllOf, hzK, decide_eq_true_eq, and_true] at hc
      have hs2 : SameOn (.rcx :: .rdi :: .r8 :: .r10 :: probeKept) st1.data st2.data :=
        leaf_same hwf2 hm2' hA1.rsp hA1.r12 hA1.r15 hb2a hmem2a hk2a
      have hr8' : reg st2.data .r8 = BitVec.ofNat 64 I := (hs2.2.2.2.2.1 .r8 (by simp)).trans hr8
      have hr9' : reg st2.data .r9 = ctrl - BitVec.ofNat 64 (32 * I) := by
        show st2.data.regs.get64 .r9 = _
        rw [leaf_ptr hm2' hr92a, hb2]
        exact (bucket_alias ctrl I).symm
      exact .done _ (.inl ⟨b, bitInv_hit hinv hbit hlow hc.symm, hpc2,
        hs01.trans (hs2.mono fun r hr ↦ by simp [hr]), hr8', hr9'⟩)
    · -- The next matching byte.
      simp only [CondsOk, AllOf, hzK, eval_zB (env := env2) hr101 (by omega) hR,
        Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, and_true] at hc
      obtain ⟨hR', hk⟩ := hc
      have hs2 : SameOn (.rcx :: .rdi :: probeKept) st1.data st2.data :=
        leaf_same hwf2 hm2' hA1.rsp hA1.r12 hA1.r15 hb2b hmem2b hk2b
      have hlt : R &&& (R - 1) < 2 ^ 16 := Nat.lt_of_le_of_lt Nat.and_le_left hR
      have hgrp2 : GrpIn (st2.data.zmms.get512 .mm1) t pos := fun q hq ↦
        (vbyte_congr (leaf_vreg hm2' hv2b) hq).trans (hgrp1 q hq)
      exact bit_loop hp hA hpos n (R &&& (R - 1)) (b + 1) st2 (by omega) hpc2
        (hs01.trans (hs2.mono fun r hr ↦ by simp [hr]))
        ((hs2.2.2.2.2.1 .rcx (by simp)).trans hrcx1) ((hs2.2.2.2.2.1 .rdi (by simp)).trans hrdi1)
        ((hm2'.regs .r10 _ hr10b).trans (eval_clrLow hr101 (by omega) hR)) hR' hlt
        (bitInv_next hinv hbit hlow (Ne.symm hk)) hgrp2
    · -- No hit in the group, an `EMPTY` byte: the miss.
      obtain ⟨hE, hB, hK, -⟩ := hc
      simp only [hzK, decide_eq_false_iff_not] at hK
      simp only [eval_zB (env := env2) hr101 (by omega) hR, Bool.not_eq_false',
        decide_eq_true_eq] at hB
      have hE' : (emptyMask1.eval env2).toNat ≠ 0 := by
        have := hE
        simp only [SBool.eval] at this
        rw [eval_zeroOf emptyMask1_lt] at this
        simpa using this
      have hs2 : Same st1.data st2.data := leaf_same hwf2 hm2' hA1.rsp hA1.r12 hA1.r15 hb2c hmem2c hk2c
      have hinv' := bitInv_next hinv hbit hlow (Ne.symm hK)
      rw [hB] at hinv'
      have hemp : HasEmpty t pos := by
        by_contra hne
        exact hE' ((emptyMask1_zero (env := env2) hgrp1).mpr hne)
      exact .done _ (.inr ⟨bitInv_none hinv', .inl ⟨hemp, hpc2, hs01.trans hs2,
        (hm2'.regs .r10 _ hr10c).trans rfl⟩⟩)
    · -- No hit in the group, no `EMPTY` byte: the next group.
      obtain ⟨hE, hB, hK, -⟩ := hc
      simp only [hzK, decide_eq_false_iff_not] at hK
      simp only [eval_zB (env := env2) hr101 (by omega) hR, Bool.not_eq_false',
        decide_eq_true_eq] at hB
      have hE' : (emptyMask1.eval env2).toNat = 0 := by
        have := hE
        simp only [SBool.eval] at this
        rw [eval_zeroOf emptyMask1_lt] at this
        simpa using this
      have hs2 : Same st1.data st2.data := leaf_same hwf2 hm2' hA1.rsp hA1.r12 hA1.r15 hb2d hmem2d hk2d
      have hinv' := bitInv_next hinv hbit hlow (Ne.symm hK)
      rw [hB] at hinv'
      have hnemp : ¬ HasEmpty t pos := (emptyMask1_zero (env := env2) hgrp1).mp hE'
      refine .done _ (.inr ⟨bitInv_none hinv', .inr ⟨hnemp, hpc2, hs01.trans hs2, ?_, ?_⟩⟩)
      · refine (hm2'.regs .rcx _ hrcxd).trans ?_
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        change BitVec.ofNat 64 16 + (reg st1.data .rdi + reg st1.data .rcx) = _
        rw [hrdi1, hrcx1]
      · refine (hm2'.regs .rdi _ hrdid).trans ?_
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        change BitVec.ofNat 64 16 + reg st1.data .rdi = _
        rw [hrdi1]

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
/-- The next group's position from RCX at `16 + (RDI + pos)`. -/
theorem next_pos {V : Type} {t : RawTable V} {pos stride : Nat} {D : BitVec 64} (hm : t.mask < 2 ^ 64)
    (hD : D.toNat = stride % 2 ^ 64) :
    (16#64 + (D + BitVec.ofNat 64 pos)).toNat &&& t.mask = (pos + stride + 16) &&& t.mask := by
  rw [BitVec.toNat_add, BitVec.toNat_add, hD, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    ← and_mask_mod (x := pos + stride + 16) hm]
  congr 1
  omega

/-- **The groups** (`.LMemSpread_4`, directive `49`): from a group whose position and stride are
those of a call of `RawTable.probe`, a group of whose sequence within the fuel holds an `EMPTY`
byte, the machine reaches the hit at the bucket `probe` finds, or the miss where it finds none. -/
theorem group_loop (hp : Placed code k) {F ma vp ctrl : BitVec 64} {t : RawTable (List Nat)}
    {c : Nat} {st0 : MachineData} (hA : ProbeAt F ma vp ctrl t c st0) :
    ∀ fuel pos stride (st : MachineState), st.pc = Host.addrOf (k + 49) →
      Same st0 st.data → (reg st.data .rcx).toNat &&& t.mask = pos →
      (reg st.data .rdi).toNat = stride % 2 ^ 64 →
      (∃ n < fuel, HasEmpty t (stepPos t.mask n pos stride)) →
      Eventually (step1 Host.exe) (fun st' ↦
        (∃ i, t.probe c fuel pos stride = some i ∧ Hit k ctrl st0 i st') ∨
        (t.probe c fuel pos stride = none ∧ Miss k st0 st')) st
  | 0, _, _, _, _, _, _, _, ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)
  | fuel + 1, pos, stride, st, hpc, hs, hpos, hstr, hE => by
    have hA' := hA.of_same hs
    have hposm : pos ≤ t.mask := hpos ▸ Nat.and_le_right
    have hgr := hA'.grpR pos hposm
    let env := senv F ma vp st.data [(ctrl + BitVec.ofNat 64 pos, 16)] [3]
    have hwf : env.WFRo := senv_wf hA'.base (by simpa using hgr)
      (fun i hi hro ↦ by simp at hi; subst hi; exact absurd (List.mem_singleton_self 3) hro)
    have hb3 : env.base 3 = ctrl + BitVec.ofNat 64 pos := senv_base (r := 0) rfl
    have hand : reg st.data .rcx &&& reg st.data .rsi = BitVec.ofNat 64 pos := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, hA'.rsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA'.maskLt, hpos,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hposm hA'.maskLt)]
    have hm : Match env grpS st.data :=
      match_probe hA' (rs := [(ctrl + BitVec.ofNat 64 pos, 16)]) (sizes := [16]) (kn := [])
        ⟨rfl, trivial⟩ trivial ⟨by
          show (mkAdd64 (.reg .rbx) (mkBin .and .W64 (.reg .rcx) (.reg .rsi))).eval env =
            env.base 3 + BitVec.ofInt 64 0
          rw [eval_mkAdd64, eval_mkBin]
          simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
          change reg st.data .rbx + (reg st.data .rcx &&& reg st.data .rsi) = _
          rw [hA'.rbx, hand, hb3]
          exact (BitVec.add_zero _).symm, trivial⟩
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
    obtain ⟨hb0, hmem0, hk0, hr100⟩ := wGrp_S0
    obtain ⟨hb1, hmem1, hk1, hrcx1, hrdi1⟩ := wGrp_S1
    obtain ⟨hb2', hmem2, hk2, hrcx2, hr102, hv2⟩ := wGrp_S2
    -- The next group, from either walk.
    have hnext : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 49) → Same st0 st'.data →
        (List.range 16).find? (t.hit c pos) = none → ¬ HasEmpty t pos →
        reg st'.data .rcx = 16#64 + (reg st.data .rdi + BitVec.ofNat 64 pos) →
        reg st'.data .rdi = 16#64 + reg st.data .rdi →
        Eventually (step1 Host.exe) (fun st' ↦
          (∃ i, t.probe c (fuel + 1) pos stride = some i ∧ Hit k ctrl st0 i st') ∨
          (t.probe c (fuel + 1) pos stride = none ∧ Miss k st0 st')) st' := by
      intro st' hpc' hs' hf hne hrcx' hrdi'
      rw [probe_step hf hne]
      refine group_loop hp hA fuel ((pos + stride + 16) &&& t.mask) (stride + 16) st' hpc' hs'
        ?_ ?_ ?_
      · rw [hrcx']; exact next_pos hA'.maskLt hstr
      · rw [hrdi', BitVec.toNat_add, hstr, BitVec.toNat_ofNat]
        omega
      · obtain ⟨n, hn, hne'⟩ := hE
        rcases n with _ | n
        · exact absurd hne' hne
        · exact ⟨n, by omega, hne'⟩
    refine walk_then hp wGrp_eq hwf (by simp [AllOf, Stop.RetOk]) hpc hm
      ⟨fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_,
        fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
    · -- No `h2` byte, an `EMPTY` byte: the miss.
      obtain ⟨hEm, hX, -⟩ := hc
      have hEm' : (emptyMask.eval env).toNat ≠ 0 := by
        have := hEm
        simp only [SBool.eval] at this
        rw [eval_zeroOf emptyMask_lt] at this
        simpa using this
      rw [eval_zX, decide_eq_true_eq] at hX
      have hs1 : Same st.data st1.data := leaf_same hwf hm1 hA'.rsp hA'.r12 hA'.r15 hb0 hmem0 hk0
      have hinv0 : BitInv t c pos 0 0 := hX ▸ hinv
      have hf := bitInv_none hinv0
      have hemp : HasEmpty t pos := by
        by_contra hne
        exact hEm' ((emptyMask_zero hbyte).mpr hne)
      exact .done _ (.inr ⟨probe_miss hf hemp, hpc1, hs.trans hs1,
        (hm1.regs .r10 _ hr100).trans rfl⟩)
    · -- No `h2` byte, no `EMPTY` byte: the next group.
      obtain ⟨hEm, hX, -⟩ := hc
      have hEm' : (emptyMask.eval env).toNat = 0 := by
        have := hEm
        simp only [SBool.eval] at this
        rw [eval_zeroOf emptyMask_lt] at this
        simpa using this
      rw [eval_zX, decide_eq_true_eq] at hX
      have hs1 : Same st.data st1.data := leaf_same hwf hm1 hA'.rsp hA'.r12 hA'.r15 hb1 hmem1 hk1
      have hinv0 : BitInv t c pos 0 0 := hX ▸ hinv
      refine hnext st1 hpc1 (hs.trans hs1) (bitInv_none hinv0)
        ((emptyMask_zero hbyte).mp hEm') ?_ ?_
      · refine (hm1.regs .rcx _ hrcx1).trans ?_
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        change BitVec.ofNat 64 16 + (reg st.data .rdi + (reg st.data .rcx &&& reg st.data .rsi)) = _
        rw [hand]
      · refine (hm1.regs .rdi _ hrdi1).trans ?_
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rfl
    · -- A matching byte: the scan.
      obtain ⟨hX, -⟩ := hc
      rw [eval_zX, decide_eq_false_iff_not] at hX
      have hs1 : SameOn (.rdi :: probeKept) st.data st1.data :=
        leaf_same hwf hm1 hA'.rsp hA'.r12 hA'.r15 hb2' hmem2 hk2
      have hs1' : Same st.data st1.data := hs1.mono fun r hr ↦ by simp [hr]
      have hrdi : reg st1.data .rdi = reg st.data .rdi := hs1.2.2.2.2.1 .rdi (by simp)
      have hrcx : reg st1.data .rcx = BitVec.ofNat 64 pos := by
        refine (hm1.regs .rcx _ hrcx2).trans ?_
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        exact hand
      have hr10 : reg st1.data .r10 = BitVec.ofNat 64 R :=
        (hm1.regs .r10 _ hr102).trans (toNat_ofNat_toNat _).symm
      have hgrp : GrpIn (st1.data.zmms.get512 .mm1) t pos := fun q hq ↦ by
        have hl := hm1.vregs .mm1 _ hv2 (q / 8) (by
          rw [show AvxWidth.W512.bits = 512 from rfl]; omega)
        rw [vbyte, hl, ← hbyte q hq]
        rfl
      have hscan := bit_loop hp (hA.of_same hs) hposm 17 R 0 st1 (by omega) hpc1 hs1'
        hrcx hrdi hr10 hX hRlt hinv hgrp
      refine hscan.bind fun st2 h ↦ ?_
      rcases h with ⟨j, hf, hpc2, hs2, hr8', hr9'⟩ |
        ⟨hf, ⟨hemp, hpc2, hs2, hr10'⟩ | ⟨hne, hpc2, hs2, hrcx', hrdi'⟩⟩
      · refine .done _ (.inl ⟨(pos + j) &&& t.mask, by simp only [RawTable.probe, hf], hpc2,
          hs.trans hs2, hr8', hr9'⟩)
      · exact .done _ (.inr ⟨probe_miss hf hemp, hpc2, hs.trans hs2, hr10'⟩)
      · exact hnext st2 hpc2 (hs.trans hs2) hf hne hrcx' hrdi'

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
