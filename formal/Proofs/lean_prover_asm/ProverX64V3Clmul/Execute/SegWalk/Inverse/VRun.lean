module

public import ProverX64V3Clmul.Execute.SegWalk.Inverse.VSetup
public import ProverX64V3Clmul.Execute.SegWalk.Inverse.Model
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.Arith

/-!
# `walk::<Segment>`'s `Inverse` handler (x86-64): the inverse's run

From `V0` (2019) under `VC.Pre`, the cuts in order (`Inverse.Cuts`), each edge's ghosts the
model's values (`Arith.Back.Inv.Value`): a zero word straight to `VP` (`σV0`); else
`m = φ(k) · φ²(k)` (`A1`, `B1`, `VN`), the norm's `c0` (`A2`), `F64::inv` of it (`VF`), `t = m · n⁻¹`
(`A3`, `B3`, `VP`). At `VP` (2147): `invOr0 w` in ghosts 51 to 53 (`outF`, `tF_toE`), the
machine's writes the frame's and `F64::inv`'s stack (`MemO`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Inverse.VPiece

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (NoH)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv (σ1 σB σR σ2 σ3 nRed invLabel f3 kG phi2
  UnredAt RedAt unred_m red_of limbs_of norm_of unred_t eval_nRed reduce_halves phi2_eq rbxS)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv.IC (gOf_keep)
open ProverX64V3Clmul.Field.Powers (lo64 hi64 eval_cT)
open LeanVM.Parameters (E)

@[expose] public section

namespace VC

/-- `m`'s unreduced product, `φ(k) · φ²(k)`. -/
def Um (v : VC) : F192Unreduced := mulUnreduced v.kF.frobenius v.kF.frobenius.frobenius
/-- The norm's unreduced product, `k · m`. -/
def Un (v : VC) : F192Unreduced := mulUnreduced v.kF v.mF
/-- `t`'s unreduced product, `m · n⁻¹`. -/
def Ut (v : VC) : F192Unreduced := mulBaseUnreduced v.mF v.iF

/-- **The inverse the hint writes**, by its lanes: `invOr0 w`. -/
def outF (v : VC) : F192 :=
  ⟨(invOr0 v.w).c0.lane.toBitVec, (invOr0 v.w).c1.lane.toBitVec, (invOr0 v.w).c2.lane.toBitVec⟩

/-! The ghosts' values at the cuts. -/

def VA1 (v : VC) (g : Nat → BitVec 64) : Prop := UnredAt g v.Um
def VB1 (v : VC) (g : Nat → BitVec 64) : Prop := RedAt g v.Um
def VM (v : VC) (g : Nat → BitVec 64) : Prop := f3 g 44 45 46 = v.mF
def VA2 (v : VC) (g : Nat → BitVec 64) : Prop :=
  (g 31 = lo64 v.Un.d0 ∧ g 33 = hi64 v.Un.d0) ∧ f3 g 44 45 46 = v.mF
def VI (v : VC) (g : Nat → BitVec 64) : Prop := g 47 = v.iF ∧ f3 g 44 45 46 = v.mF
/-- `t`'s unreduced `y^0`, `y^1` coefficients; `m` and the norm's inverse kept. -/
def VA3 (v : VC) (g : Nat → BitVec 64) : Prop :=
  (g 31 = lo64 v.Ut.d0 ∧ g 32 = lo64 v.Ut.d1 ∧ g 33 = hi64 v.Ut.d0 ∧ g 34 = hi64 v.Ut.d1) ∧
    g 47 = v.iF ∧ f3 g 44 45 46 = v.mF
def VB3 (v : VC) (g : Nat → BitVec 64) : Prop := RedAt g v.Ut
def VT (v : VC) (g : Nat → BitVec 64) : Prop := f3 g 51 52 53 = v.tF
/-- At `VP`: the inverse the hint writes. -/
def VO (v : VC) (g : Nat → BitVec 64) : Prop := f3 g 51 52 53 = v.outF

end VC

end

public section

namespace VC

variable [Host] {k : Nat} {v : VC} {g : Nat → BitVec 64} {st : MachineState}

/-! ## The values -/

omit [Host] in
theorem kG_eq [Kraken.Labels] (hg : v.Gh g) : kG g = v.kF := by
  show (⟨g 13, g 23, g 14⟩ : F192) = _
  rw [hg.k0, hg.k1, hg.k2]

omit [Host] in
/-- `k`'s lanes are the word. -/
theorem kF_toE : v.kF.toE = v.w := rfl

omit [Host] in
/-- **`t` is `k⁻¹`.** -/
theorem tF_toE : v.tF.toE = v.w⁻¹ := by
  have ht : v.tF = ProverAsm.FieldE.inv inv64 v.kF := rfl
  rw [ht, toE_inv inv64 kOf_inv64, kF_toE]

omit [Host] in
/-- **The inverse the hint writes**: `t` for a word not zero. -/
theorem outF_ne (h : v.w ≠ 0) : v.outF = v.tF := by
  have e : invOr0 v.w = v.tF.toE := by rw [tF_toE]; simp only [invOr0, h, ↓reduceIte]
  simp only [outF, e]
  rfl

omit [Host] in
/-- **The inverse the hint writes**: zero for a zero word. -/
theorem outF_zero (h : v.w = 0) : v.outF = ⟨0#64, 0#64, 0#64⟩ := by
  have e : invOr0 v.w = 0 := by simp only [invOr0, h, ↓reduceIte]
  simp only [outF, e]
  obtain ⟨h0, h1, h2⟩ := (Arith.Back.Get.E_zero_iff (0 : E)).1 rfl
  rw [h0, h1, h2]

omit [Host] in
/-- `σ1` without its cell is `Inverse.σM`. -/
theorem σM_sv {j : Nat} (hj : j ≠ 39) : sv σM j = sv σ1 j := by
  show ((σ1.tail).lookup j).getD _ = (((39, rbxS) :: σ1.tail).lookup j).getD _
  simp only [List.lookup, beq_false_of_ne hj]

/-! ## The edges -/

/-- `Reach` then a cut's continuation. -/
theorem Reach.then {B : Cut2} {Qb : (Nat → BitVec 64) → MachineData → Prop}
    {R : MachineState → Prop} (h : v.Reach k B Qb st)
    (next : ∀ g st', v.At k B Qb g st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  Eventually.bind h fun _ ⟨g, hA⟩ ↦ next g _ hA

theorem Pre.e2 (P : v.Pre) (hp : Placed code k) (hA : v.At k A1 (Q v.MemF v.VA1) g st) :
    v.Reach k B1 (Q v.MemF v.VB1) st :=
  P.edge (B := B1) hp hA wA1 ok_A1.1 ok_A1.2 rfl rfl rfl rfl (by decide) (by decide)
    (fun _ _ h h' ↦ memF_step h h') fun d _ hv ↦ red_of (A1.envAt k g d) hv fun _ ↦ rfl

theorem Pre.e3 (P : v.Pre) (hp : Placed code k) (hA : v.At k B1 (Q v.MemF v.VB1) g st) :
    v.Reach k VN (Q v.MemF v.VM) st :=
  P.edge (B := VN) hp hA wB1 ok_B1.1 ok_B1.2 rfl rfl rfl rfl (by decide) (by decide)
    (fun _ _ h h' ↦ memF_step h h') fun d _ hv ↦
      limbs_of (B1.envAt k g d) hv (j := 44) fun _ ↦ rfl

theorem Pre.e4 (P : v.Pre) (hp : Placed code k) (hA : v.At k VN (Q v.MemF v.VM) g st) :
    v.Reach k A2 (Q v.MemF v.VA2) st :=
  P.edge (B := A2) hp hA wVN ok_VN.1 ok_VN.2 rfl rfl rfl rfl (by decide) (by decide)
    (fun _ _ h h' ↦ memF_step h h') fun d hg hv ↦ by
      have h := norm_of (VN.envAt k g d) (g' := gOf σ2 (VN.envAt k g d)) fun _ ↦ rfl
      rw [show (VN.envAt k g d).vars = g from rfl, kG_eq hg, hv] at h
      exact ⟨h, (Arith.Back.Inv.IC.f3_keep rfl rfl rfl).trans hv⟩

theorem Pre.e5 (P : v.Pre) (hp : Placed code k)
    (hInv : NativeRustcX64.Spec (Kraken.Labels.label! invLabel) Field.Inv.InvPre
      Field.Inv.InvPost)
    (hA : v.At k A2 (Q v.MemF v.VA2) g st) : v.Reach k VF (Q v.MemO v.VI) st :=
  P.call hp hInv hA fun d g' _ hv hk h47 ↦ by
    refine ⟨?_, ?_⟩
    · rw [h47, eval_nRed, show (A2.envAt k g d).vars = g from rfl, hv.1.1, hv.1.2,
        ← reduce_halves]
      show _ = inv64 ((mulUnreduced v.kF v.mF).reduce).c0
      rw [F192Unreduced.reduce_eq]
      rfl
    · rw [← hv.2]
      simp only [f3, hk 44 (by decide), hk 45 (by decide), hk 46 (by decide)]

theorem Pre.e6 (P : v.Pre) (hp : Placed code k) (hA : v.At k VF (Q v.MemO v.VI) g st) :
    v.Reach k A3 (Q v.MemO v.VA3) st :=
  P.edge (B := A3) hp hA wVF ok_VF.1 ok_VF.2 rfl rfl rfl rfl (by decide) (by decide)
    (fun _ _ h h' ↦ memO_step h h') fun d _ hv ↦ by
      have h := unred_t (VF.envAt k g d) (g' := gOf σ3 (VF.envAt k g d)) fun _ ↦ rfl
      rw [show (VF.envAt k g d).vars = g from rfl, hv.2, hv.1] at h
      exact ⟨⟨h.l0, h.l1, h.h0, h.h1⟩, (gOf_keep rfl).trans hv.1,
        (Arith.Back.Inv.IC.f3_keep rfl rfl rfl).trans hv.2⟩

theorem Pre.e7 (P : v.Pre) (hp : Placed code k) (hA : v.At k A3 (Q v.MemO v.VA3) g st) :
    v.Reach k B3 (Q v.MemO v.VB3) st :=
  P.edge (B := B3) hp hA wA3 ok_A3.1 ok_A3.2 rfl rfl rfl rfl (by decide) (by decide)
    (fun _ _ h h' ↦ memO_step h h') fun d _ hv ↦ by
      have U := unred_t (A3.envAt k g d) (g' := gOf σ3 (A3.envAt k g d)) fun _ ↦ rfl
      rw [show (A3.envAt k g d).vars = g from rfl, hv.2.2, hv.2.1] at U
      refine ⟨?_, ?_, U.l2, U.h2⟩
      · show (ProverX64V3Clmul.Field.Powers.cT 0 (.var 31) (.var 33)).eval (A3.envAt k g d) = _
        rw [reduce_halves, ← hv.1.1, ← hv.1.2.2.1]
        exact eval_cT (A3.envAt k g d) (j := 0) (by decide)
      · show (ProverX64V3Clmul.Field.Powers.cT 1 (.var 32) (.var 34)).eval (A3.envAt k g d) = _
        rw [reduce_halves, ← hv.1.2.1, ← hv.1.2.2.2]
        exact eval_cT (A3.envAt k g d) (j := 1) (by decide)

theorem Pre.e8 (P : v.Pre) (hp : Placed code k) (hA : v.At k B3 (Q v.MemO v.VB3) g st) :
    v.Reach k VP (Q v.MemO v.VT) st :=
  P.edge (B := VP) hp hA wB3 ok_B3.1 ok_B3.2 rfl rfl rfl rfl (by decide) (by decide)
    (fun _ _ h h' ↦ memO_step h h') fun d _ hv ↦
      limbs_of (B3.envAt k g d) hv (j := 51) fun _ ↦ rfl

/-- **The inverse's run**: from the entry, `invOr0 w` at `VP`. -/
theorem Pre.run (P : v.Pre) (hp : Placed code k)
    (hInv : NativeRustcX64.Spec (Kraken.Labels.label! invLabel) Field.Inv.InvPre
      Field.Inv.InvPost) :
    v.Reach k VP (Q v.MemO v.VO) ⟨v.d.m0, Host.addrOf (k + 2019)⟩ := by
  have hA := P.entry_at (k := k)
  obtain ⟨hg, -, hM, -⟩ := hA.p
  have hz := Arith.Back.Get.zero_eval (env := V0.envAt k v.gE v.d.m0) (v := v.w) (y := .var 23)
    (x := .var 13) (e := .var 14) hg.k1 hg.k0 hg.k2
  refine hA.walk hp ok_V0 ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩ <;> obtain ⟨hm, hcd, hpc⟩ := hl <;>
    simp only [CondsOk, AllOf, zeroC, hz, decide_eq_true_eq, decide_eq_false_iff_not,
      and_true] at hcd
  · -- A zero word: zero.
    have hW := mem_edge hg rfl hm hA.wf (Arith.Back.Inv.IC.writes_of ok_V0P.1) (by decide)
    refine .done _ ⟨_, P.next hA hm hpc ok_V0P.1 ok_V0P.2 rfl rfl rfl (by decide)
      ⟨fun p hp ↦ (hW p fun h ↦ hp (.inl h)).trans (hM p fun h ↦ hp (.inl h)), ?_⟩⟩
    rw [VO, outF_zero hcd]
    rfl
  · -- Else `t = m · n⁻¹`.
    have hW := mem_edge hg rfl hm hA.wf (Arith.Back.Inv.IC.writes_of ok_V0A.1) (by decide)
    have h := unred_m (V0.envAt k v.gE v.d.m0) (g' := gOf σ1 (V0.envAt k v.gE v.d.m0))
      fun _ ↦ rfl
    rw [show (V0.envAt k v.gE v.d.m0).vars = v.gE from rfl, phi2_eq, kG_eq hg] at h
    have e : ∀ j, j ≠ 39 → gOf σM (V0.envAt k v.gE v.d.m0) j =
        gOf σ1 (V0.envAt k v.gE v.d.m0) j := fun j hj ↦ by
      show (sv σM j).eval _ = (sv σ1 j).eval _
      rw [σM_sv hj]
    have hA1 := P.next hA hm hpc ok_V0A.1 ok_V0A.2 rfl rfl rfl (by decide)
      (Q' := Q v.MemF v.VA1) ⟨memF_step hM hW,
        ⟨(e 31 (by decide)).trans h.l0, (e 32 (by decide)).trans h.l1,
          (e 33 (by decide)).trans h.h0, (e 34 (by decide)).trans h.h1,
          (e 35 (by decide)).trans h.l2, (e 36 (by decide)).trans h.h2⟩⟩
    refine ((P.e2 hp hA1).then fun _ _ h ↦ (P.e3 hp h).then fun _ _ h ↦
      (P.e4 hp h).then fun _ _ h ↦ (P.e5 hp hInv h).then fun _ _ h ↦
      (P.e6 hp h).then fun _ _ h ↦ (P.e7 hp h).then fun _ _ h ↦ P.e8 hp h).mono
      fun _ ⟨g', hB⟩ ↦ ⟨g', { hB with p := ⟨hB.p.1, hB.p.2.1, hB.p.2.2.1, ?_⟩ }⟩
    exact hB.p.2.2.2.trans (outF_ne hcd).symm

/-! ## At `VP` -/

/-- **At `VP`**: RSP `R`, RBX the cell `p`, `invOr0 w` in R13, R8, R14, at `48(%rsp)` and
`192(%rsp)`; R15 the entry's; the segment at `0(%rsp)`; memory changed only in the frame's
writes and `F64::inv`'s stack. -/
theorem out (hA : v.At k VP (Q v.MemO v.VO) g st) :
    st.pc = Host.addrOf (k + 2147) ∧ rspOf st.data = v.d.R ∧ st.data.df = false ∧
      reg st.data .rbx = BitVec.ofNat 64 v.p ∧ reg st.data .r13 = v.outF.c0 ∧
      reg st.data .r8 = v.outF.c1 ∧ reg st.data .r14 = v.outF.c2 ∧
      reg st.data .r15 = reg v.d.m0 .r15 ∧
      WordAt st.data.dmem v.d.R 8 v.d.sa.toNat ∧
      WordAt st.data.dmem (v.d.R + BitVec.ofNat 64 48) 8 v.outF.c0.toNat ∧
      WordAt st.data.dmem (v.d.R + BitVec.ofNat 64 56) 8 v.outF.c1.toNat ∧
      WordAt st.data.dmem (v.d.R + BitVec.ofNat 64 192) 8 v.outF.c0.toNat ∧
      WordAt st.data.dmem (v.d.R + BitVec.ofNat 64 200) 8 v.outF.c1.toNat ∧
      WordAt st.data.dmem (v.d.R + BitVec.ofNat 64 208) 8 v.outF.c2.toNat ∧
      Kept v.d.m0.dmem st.data.dmem ∧ v.MemO st.data := by
  obtain ⟨hg, hdf, hM, hq⟩ := hA.p
  have hm := hA.m
  obtain ⟨b0, -⟩ := Arith.Back.Inv.IC.base_f (k := k) (B := VP) rfl (g := g) (d := st.data)
  rw [hg.base] at b0
  have reg_of : ∀ (rr : Reg64) (j : Nat), VP.S.reg rr = some (.var j) → reg st.data rr = g j :=
    fun rr j h ↦ hm.regs rr _ h
  have known : ∀ (o : Nat) (j : Nat), (⟨0, o + 8, 8, .var j⟩ : Write) ∈ VP.S.known →
      WordAt st.data.dmem (v.d.R + BitVec.ofNat 64 o) 8 (g j).toNat := fun o j hw ↦
    Arith.Back.Inv.IC.wordAt_of_known fun i hi ↦ by
      have := hm.known _ hw i hi
      rwa [show (VP.envAt k g st.data).base 0 = v.d.R - 8#64 from b0] at this
  have q0 : g 51 = v.outF.c0 := congrArg F192.c0 hq
  have q1 : g 52 = v.outF.c1 := congrArg F192.c1 hq
  have q2 : g 53 = v.outF.c2 := congrArg F192.c2 hq
  have hsa := known 0 20 (by decide)
  rw [hg.sa, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hsa
  refine ⟨hA.pc, ?_, hdf, (reg_of .rbx 39 rfl).trans hg.p, (reg_of .r13 51 rfl).trans q0,
    (reg_of .r8 52 rfl).trans q1, (reg_of .r14 53 rfl).trans q2,
    (reg_of .r15 15 rfl).trans (hA.fixed.regs .r15), hsa, q0 ▸ known 48 51 (by decide),
    q1 ▸ known 56 52 (by decide), q0 ▸ known 192 51 (by decide), q1 ▸ known 200 52 (by decide),
    q2 ▸ known 208 53 (by decide), hA.kept, hM⟩
  show st.data.regs.get64 .rsp = _
  rw [hm.regs .rsp (.ptr 0 8) rfl]
  show (VP.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
  rw [b0]
  exact BitVec.sub_add_cancel _ _

end VC

end

end ProverX64V3Clmul.Execute.SegWalk.Inverse.VPiece
