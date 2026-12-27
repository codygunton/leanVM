module

public import ProverX64V3Clmul.Ntt.Transform.GaStep
public import ProverX64V3Clmul.Ntt.Transform.ShiftNat
import all ProverX64V3Clmul.Ntt.Transform.GaWalks
import ProverAsm.Heavy

/-!
# `transform`'s first gathered pass: 64-bit values, the bytes that stay the entry's, the pass's layers and step

- `Call.passG`, `Call.passStep`: the pass's layers and its step; `Call.DAt.vals`: the setup's symbols have these values.
- `Call.DAt.same2`: from 461 on the window's 33 bytes and `TOPOLOGY`'s 20 are the entry's, so the loads from them are
  (`Call.DAt.win_load`, `Call.DAt.topo_load`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Keep (sub_nat add_nat ult_nat planFit_lt)

set_option Elab.async false

@[expose] public section

/-! ## 64-bit values -/

theorem apart_symm {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := by
  unfold Apart at h ⊢
  omega

/-- `σ602` names ghosts from `83` on. -/
theorem σ602_ge (S : SState) : (σ602 S).all (fun q => decide (83 ≤ q.1)) = true := rfl

theorem in_off {a : BitVec 64} {n i : Nat} (hi : i < n) (hn : n ≤ 2 ^ 32) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  bv_omega

theorem toNat_lit {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- `1 << m`. -/
theorem shl_one {m : Nat} (hm : m < 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 m) = BitVec.ofNat 64 (2 ^ m) := by
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount_table m hm]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show 1 < 2 ^ 64 by decide), Nat.one_mul]

theorem replaceLow8 (x : BitVec 64) (v : BitVec 8) : (x.replaceLow v).toNat % 256 = v.toNat := by
  have h : (x.replaceLow v).setWidth 8 = v := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [BitVec.replaceLow, BitVec.drop, hi, show i < 64 by omega]
    rw [BitVec.getElem_append]
    simp [hi]
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_setWidth] at this

section
variable [Kraken.Labels]

/-- **The pass's batch** at a leaf with `tagOk`: RBX's low byte `1` and R15 `8`, or `0` and `1`. -/
theorem tag_of_ok {S : SState} (h : tagOk S = true) (env : Env) :
    (((regV S .rbx).eval env).toNat % 256 = 1 ∧ (regV S .r15).eval env = 8#64) ∨
      (((regV S .rbx).eval env).toNat % 256 = 0 ∧ (regV S .r15).eval env = 1#64) := by
  unfold tagOk at h
  split at h
  next c x c' h15 hbx =>
    rw [h15, hbx]
    simp only [decide_eq_true_eq] at h
    subst h
    show ((x.eval env).replaceLow (low .W8 (if c'.eval env then BitVec.ofNat 64 1 else
          BitVec.ofNat 64 0))).toNat % 256 = 1 ∧
        (if c'.eval env then BitVec.ofNat 64 8 else BitVec.ofNat 64 1) = 8#64 ∨
      ((x.eval env).replaceLow (low .W8 (if c'.eval env then BitVec.ofNat 64 1 else
          BitVec.ofNat 64 0))).toNat % 256 = 0 ∧
        (if c'.eval env then BitVec.ofNat 64 8 else BitVec.ofNat 64 1) = 1#64
    rw [replaceLow8]
    cases c'.eval env
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
  next => exact absurd h Bool.false_ne_true

/-- The tag `3`: the first test of the source's kind holds. -/
theorem gaT3_eval {E : Env} (h : E.vars 82 = 3#64) : gaT3.eval E = true := by
  show CmpOp.apply .eq .W64 (E.vars 82) (BitVec.ofNat 64 3) = true
  rw [h]
  decide +kernel

/-- The tag `3`: the second test holds too. -/
theorem tagLowB_eval {E : Env} (h : E.vars 82 = 3#64) : tagLowB.eval E = true := by
  show (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (E.vars 82) (BitVec.ofNat 64 18446744073709551615))
    (BitVec.ofNat 64 2)) = true
  rw [h]
  decide +kernel

/-- **The task count** of a pass that reads the lanes: the step by `8`. -/
theorem gaN_eval {E : Env} (h85 : (E.vars 85).toNat % 256 = 1) : (gaN.eval E).toNat = (E.vars 84).toNat / 8 := by
  have hlo : low .W8 (UnOp.apply .trunc .W8 (E.vars 85)) = 1#8 := by
    apply BitVec.eq_of_toNat_eq
    rw [show (1#8).toNat = 1 from rfl]
    simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, Nat.reducePow]
    omega
  have hB : gaB.eval E = BitVec.ofNat 64 1 := by
    show (BitVec.ofNat 64 0).replaceLow (low .W8 (UnOp.apply .trunc .W8 (E.vars 85))) = _
    rw [hlo]
    decide +kernel
  show (BinOp.apply .shr .W64 (E.vars 84) (UnOp.apply .trunc .W32
    (BinOp.apply .add .W64 (gaB.eval E) (BinOp.apply .mul .W64 (gaB.eval E) (BitVec.ofNat 64 2))))).toNat = _
  rw [hB, show UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (BitVec.ofNat 64 1)
    (BinOp.apply .mul .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 2))) = BitVec.ofNat 64 3 by decide +kernel]
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount_table 3 (by decide)]
  show (E.vars 84 >>> 3).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-! ## The facts of the pass -/

/-- The first gathered pass's layers: `min(deep_start - start, max_g)`. -/
def Call.passG (c : Call) : Nat :=
  min (planDeepStart c.T c.a.N c.a.numNtts c.a.start - c.a.start) (planFit (2 ^ 17) c.a.numNtts)

/-- The first gathered pass's step: its groups' distance in rows, `2^(log_d - start - g)`. -/
def Call.passStep (c : Call) : Nat := 2 ^ (c.a.N - c.a.start - c.passG)

omit [Kraken.Labels] in
/-- The step is at least `8`: the plan reads the lanes. -/
theorem Call.eight_le_step {c : Call} (h : ReadsLanes c.T c.a.N c.a.numNtts c.a.start) : 8 ≤ c.passStep := by
  have h3 : 3 ≤ c.a.N - c.a.start - c.passG := h.2.2
  have : 2 ^ 3 ≤ 2 ^ (c.a.N - c.a.start - c.passG) := Nat.pow_le_pow_right (by decide) h3
  exact this

end

section
variable [Host] {k : Nat} {c : Call} {Sc : Nat} {it : BitVec 64}

/-! ## The bytes that stay the entry's -/

/-- **A region's bytes are the entry's**, for a region of the cuts, mapped at the entry, apart from the frame and from
the source. -/
theorem Call.MemAt.same {g : Nat → BitVec 64} {d : MachineData} (h : c.MemAt Sc it g d) (hp : Pre c) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hSc : Sc + 624 ≤ c.S)
    {b : BitVec 64} {n : Nat} (hnw : NoWrap b n) (hm : Mapped c.m0.dmem b n)
    (haF : Apart (rspOf c.m0 - BitVec.ofNat 64 fsz) (fsz + 8) b n) (haS : Apart (reg c.m0 .r8) 32 b n)
    (hr : ∀ q, InRange b n q → InRegions c.regs q) {q : BitVec 64} (hq : InRange b n q) :
    d.dmem.get? q = c.m0.dmem.get? q := by
  obtain ⟨hall, -⟩ := hp.entry_facts
  have hnF : NoWrap (rspOf c.m0 - BitVec.ofNat 64 fsz) (fsz + 8) :=
    (hall (rspOf c.m0 - BitVec.ofNat 64 fsz, fsz + 8) (by simp)).1
  have hnS : NoWrap (reg c.m0 .r8) 32 := (hall (reg c.m0 .r8, 32) (by simp)).1
  refine h.mem q fun hw => ?_
  rcases hw with hw | hw | hw | hw
  · rcases hw with hw | hw | hw
    · exact Fragment.not_apart hnF hnw (Nat.lt_of_lt_of_le hw (Nat.le_add_right _ _)) hq haF
    · exact Fragment.not_apart hnS hnw (Nat.lt_of_lt_of_le hw (by decide)) hq haS
    · have e : q = it := eq_one hw
      rw [e] at hq
      exact hit.1 (hr it hq)
  · exact (hp.regs_off harg hSc (hr q hq)).1 hw
  · exact (hp.regs_off harg hSc (hr q hq)).2 hw
  · obtain ⟨i, hi, e⟩ := Fragment.off_of_inRange hnw hq
    have hs := hm i hi
    rw [← e] at hs
    unfold Unm at hw
    rw [Option.isNone_iff_eq_none.mp hw] at hs
    cases hs

/-- **The window's bytes and `TOPOLOGY`'s are the entry's.** -/
theorem Call.MemAt.same2 {g : Nat → BitVec 64} {d : MachineData} (h : c.MemAt Sc it g d) (hp : Pre c) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hSc : Sc + 624 ≤ c.S) :
    (∀ q, InRange (reg c.m0 .rdx) 33 q → d.dmem.get? q = c.m0.dmem.get? q) ∧
      ∀ q, InRange (addrOf topologyLabel) 20 q → d.dmem.get? q = c.m0.dmem.get? q := by
  obtain ⟨hall, hpw⟩ := hp.entry_facts
  have key := List.pairwise_iff_getElem.mp hpw
  have aFW : Apart (rspOf c.m0 - BitVec.ofNat 64 fsz) (fsz + 8) (reg c.m0 .rdx) 33 :=
    key 0 1 (by simp) (by simp) (by decide)
  have aFT : Apart (rspOf c.m0 - BitVec.ofNat 64 fsz) (fsz + 8) (addrOf topologyLabel) 20 :=
    key 0 5 (by simp) (by simp) (by decide)
  have aWS : Apart (reg c.m0 .rdx) 33 (reg c.m0 .r8) 32 := key 1 3 (by simp) (by simp) (by decide)
  have aST : Apart (reg c.m0 .r8) 32 (addrOf topologyLabel) 20 := key 3 5 (by simp) (by simp) (by decide)
  obtain ⟨nW, mW⟩ := hall (reg c.m0 .rdx, 33) (by simp)
  obtain ⟨nT, mT⟩ := hall (addrOf topologyLabel, 20) (by simp)
  exact ⟨fun _ hq => h.same hp hit harg hSc nW mW aFW (apart_symm aWS)
      (fun _ hq => ⟨(reg c.m0 .rdx, 33), by simp [Call.regs], hq⟩) hq,
    fun _ hq => h.same hp hit harg hSc nT mT aFT aST
      (fun _ hq => ⟨(addrOf topologyLabel, 20), by simp [Call.regs], hq⟩) hq⟩

/-- `Call.MemAt.same` for the passes' facts. -/
theorem Call.DAt.same {g : Nat → BitVec 64} {d : MachineData} (h : c.DAt Sc it g d) (hp : Pre c) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hSc : Sc + 624 ≤ c.S)
    {b : BitVec 64} {n : Nat} (hnw : NoWrap b n) (hm : Mapped c.m0.dmem b n)
    (haF : Apart (rspOf c.m0 - BitVec.ofNat 64 fsz) (fsz + 8) b n) (haS : Apart (reg c.m0 .r8) 32 b n)
    (hr : ∀ q, InRange b n q → InRegions c.regs q) {q : BitVec 64} (hq : InRange b n q) :
    d.dmem.get? q = c.m0.dmem.get? q :=
  h.memAt.same hp hit harg hSc hnw hm haF haS hr hq

/-- `Call.MemAt.same2` for the passes' facts. -/
theorem Call.DAt.same2 {g : Nat → BitVec 64} {d : MachineData} (h : c.DAt Sc it g d) (hp : Pre c) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hSc : Sc + 624 ≤ c.S) :
    (∀ q, InRange (reg c.m0 .rdx) 33 q → d.dmem.get? q = c.m0.dmem.get? q) ∧
      ∀ q, InRange (addrOf topologyLabel) 20 q → d.dmem.get? q = c.m0.dmem.get? q :=
  h.memAt.same2 hp hit harg hSc

/-- **A window word** at a cut from 461 on: the entry's. -/
theorem Call.DAt.win_load (hp : Pre c) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hSc : Sc + 624 ≤ c.S)
    {A : Cut2} (hAr : A.rs = gaRs) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) A P g st (rtRel c.σ.own))
    (hD : c.DAt Sc it g st.data) {o v : Nat} (ho : o + 8 ≤ 32) (hw : UsizeAt c.m0.dmem (off c.a.win o) v) :
    (A.envAt k g st.data).load 1 o 8 = BitVec.ofNat 64 v := by
  have hb1 : (A.envAt k g st.data).regions[1]? = some (reg c.m0 .rdx, 33) :=
    (regions_at (A := A) (r := 1) (j := Reg64.rdx.idx) (n := 33) (by rw [hAr]; rfl)).trans
      (congrArg (fun x => some (x, 33)) (hA.fixed.regs .rdx))
  obtain ⟨_, _, -, hrdx, -⟩ := hp.args
  have hw' : UsizeAt c.m0.dmem (reg c.m0 .rdx + BitVec.ofNat 64 o) v := by
    rw [hrdx]
    exact hw
  refine ProverAsm.Bus.X64.Coarsen.load_usize hb1 (ProverAsm.Bus.X64.UsizeAt.of_eq hw' fun j hj => ?_)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (hD.same2 hp hit harg hSc).1 _ (in_off (by omega) (by decide))

/-- **A `TOPOLOGY` word** at a cut after a call of `__tls_get_addr`: the entry's. -/
theorem Call.MemAt.topo_load (hp : Pre c) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hSc : Sc + 624 ≤ c.S)
    {A : Cut2} (hl : A.labels.lookup topologyLabel = some 5) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) A P g st (rtRel c.σ.own)) (hD : c.MemAt Sc it g st.data)
    {o v : Nat} (ho : o + 8 ≤ 20) (hw : WordAt c.m0.dmem (addrOf topologyLabel + BitVec.ofNat 64 o) 8 v) :
    (A.envAt k g st.data).load 5 o 8 = BitVec.ofNat 64 v := by
  have hb5 : (A.envAt k g st.data).base 5 = addrOf topologyLabel := hA.m.labels topologyLabel 5 hl
  refine ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) ?_
  rw [hb5]
  refine ProverAsm.Runtime.WordAt.of_agree hw fun j hj => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (hD.same2 hp hit harg hSc).2 _ (in_off (by omega) (by decide))

/-- `Call.MemAt.topo_load` for the passes' facts. -/
theorem Call.DAt.topo_load (hp : Pre c) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hSc : Sc + 624 ≤ c.S)
    {A : Cut2} (hl : A.labels.lookup topologyLabel = some 5) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) A P g st (rtRel c.σ.own)) (hD : c.DAt Sc it g st.data)
    {o v : Nat} (ho : o + 8 ≤ 20) (hw : WordAt c.m0.dmem (addrOf topologyLabel + BitVec.ofNat 64 o) 8 v) :
    (A.envAt k g st.data).load 5 o 8 = BitVec.ofNat 64 v :=
  Call.MemAt.topo_load hp hit harg hSc hl hA hD.memAt ho hw

/-! ## The pass's layers and step -/

/-- The pass's layers and step fit their words. -/
theorem Call.pass_lt (hp : Pre c) (hrl : ReadsLanes c.T c.a.N c.a.numNtts c.a.start) :
    c.passG ≤ c.a.N - c.a.start ∧ c.a.N - c.a.start - c.passG < 64 ∧ c.passG < 2 ^ 64 ∧ c.passStep < 2 ^ 64 := by
  obtain ⟨_, _, -, -, -, -, hsN, hN63, -⟩ := hp.args
  have hds : planDeepStart c.T c.a.N c.a.numNtts c.a.start ≤ c.a.N := planDeepStart_le hsN
  have hGdef : c.passG =
      min (planDeepStart c.T c.a.N c.a.numNtts c.a.start - c.a.start) (planFit (2 ^ 17) c.a.numNtts) := rfl
  have h3 : 3 ≤ c.a.N - c.a.start - c.passG := hrl.2.2
  have hLs : c.a.N - c.a.start - c.passG < 64 := by omega
  exact ⟨by omega, hLs, by omega, Nat.pow_lt_pow_right (by decide) hLs⟩

/-- **The setup's values** over an environment with the ghosts of `Call.DAt`: the pass's layers, its step, and the
source's tag, `3`. -/
theorem Call.DAt.vals (hp : Pre c) {g : Nat → BitVec 64} {d : MachineData} (hD : c.DAt Sc it g d)
    (h2 : (g 2).toNat = c.a.start) {E : Env} (hE : E.vars = g) :
    gaG.eval E = BitVec.ofNat 64 c.passG ∧
      (Sym.bin .shl .W64 (.lit 1) gaLs).eval E = BitVec.ofNat 64 c.passStep := by
  obtain ⟨-, h21, -, -, -, -, h26, h27, -, hrl⟩ := hD.plan
  obtain ⟨hGN, hLs, -, -⟩ := Call.pass_lt hp hrl
  obtain ⟨_, _, -, -, -, -, hsN, hN63, -⟩ := hp.args
  have hlt : c.a.start < planDeepStart c.T c.a.N c.a.numNtts c.a.start := hrl.1
  have hds : planDeepStart c.T c.a.N c.a.numNtts c.a.start ≤ c.a.N := planDeepStart_le hsN
  have hmg : planFit (2 ^ 17) c.a.numNtts < 19 := planFit_lt (by decide)
  have hGdef : c.passG =
      min (planDeepStart c.T c.a.N c.a.numNtts c.a.start - c.a.start) (planFit (2 ^ 17) c.a.numNtts) := rfl
  have v21 : E.vars 21 = BitVec.ofNat 64 c.a.N := by
    rw [hE]
    exact ofNat_of_toNat h21
  have v26 : E.vars 26 = BitVec.ofNat 64 (planDeepStart c.T c.a.N c.a.numNtts c.a.start) := by
    rw [hE]
    exact ofNat_of_toNat h26
  have v27 : E.vars 27 = BitVec.ofNat 64 (planFit (2 ^ 17) c.a.numNtts) := by
    rw [hE]
    exact ofNat_of_toNat h27
  have v80 : E.vars 80 = BitVec.ofNat 64 c.a.start := by
    rw [hE, hD.layer]
    exact ofNat_of_toNat h2
  have hN64 : c.a.N < 2 ^ 64 := by omega
  have hd64 : planDeepStart c.T c.a.N c.a.numNtts c.a.start < 2 ^ 64 := by omega
  have hds64 : planDeepStart c.T c.a.N c.a.numNtts c.a.start - c.a.start < 2 ^ 64 := by omega
  have hmg64 : planFit (2 ^ 17) c.a.numNtts < 2 ^ 64 := by omega
  have hNs64 : c.a.N - c.a.start < 2 ^ 64 := by omega
  have eG : gaG.eval E = BitVec.ofNat 64 c.passG := by
    show (if CmpOp.apply .ult .W64 (E.vars 27) (BinOp.apply .sub .W64 (E.vars 26) (E.vars 80)) = true then
      E.vars 27 else BinOp.apply .sub .W64 (E.vars 26) (E.vars 80)) = _
    rw [v27, v26, v80, sub_nat (Nat.le_of_lt hlt) hd64, ult_nat hmg64 hds64]
    split
    · next h =>
      simp only [decide_eq_true_eq] at h
      rw [hGdef, Nat.min_eq_right (Nat.le_of_lt h)]
    · next h =>
      simp only [decide_eq_true_eq, Nat.not_lt] at h
      rw [hGdef, Nat.min_eq_left h]
  refine ⟨eG, ?_⟩
  have eLs : gaLs.eval E = BitVec.ofNat 64 (c.a.N - c.a.start - c.passG) := by
    show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (E.vars 21) (E.vars 80)) (gaG.eval E) = _
    rw [v21, v80, sub_nat hsN hN64, eG, sub_nat hGN hNs64]
  show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (gaLs.eval E) = _
  rw [eLs, shl_one hLs]
  rfl

end

end

#guard_axioms Call.MemAt.same2
#guard_axioms Call.MemAt.topo_load
#guard_axioms Call.DAt.same2
#guard_axioms Call.DAt.vals

end ProverX64V3Clmul.Ntt.Transform
