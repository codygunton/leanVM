module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv.Edges
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: the quotient's contract

`inv_spec`: from 8641 under `InvPre`, the cuts in order (`Inv.Cuts`), each edge's ghosts the
model's values (`Inv.Value`): `m = φ(k) · φ²(k)` (`A1`, `B1`, `N`), the norm's `c0` (`A2`),
`F64::inv` of it (`F`, `Pre.call`), `t = m · n⁻¹` (`A3`, `B3`, `T`), `c · t` (`A4`, `B4`, `X`). At
`X` (8805), `BPutPre` with the quotient `c · k⁻¹` (`quot_toE`): the machine stepped by the frame's
writes and `F64::inv`'s stack (`Pre.step_X`, `Mid.of_step`).

The callee's contract is a hypothesis (`F64::inv`'s, `Field.Inv.inv_spec`), with the stack it
needs below the handler's callees' (`Field.Inv.invStack ≤ c.S`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (NoH)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverAsm.Model.Execute (maxCells)
open ProverX64V3Clmul.Field.Powers (lo64 hi64)

@[expose] public section

namespace IC

/-- `m`'s unreduced product, `φ(k) · φ²(k)`. -/
def Um (r : IC) : F192Unreduced := mulUnreduced r.kF.frobenius r.kF.frobenius.frobenius
/-- The norm's unreduced product, `k · m`. -/
def Un (r : IC) : F192Unreduced := mulUnreduced r.kF r.mF
/-- `t`'s unreduced product, `m · n⁻¹`. -/
def Ut (r : IC) : F192Unreduced := mulBaseUnreduced r.mF r.iF
/-- The quotient's unreduced product, `c · t`. -/
def Uq (r : IC) : F192Unreduced := mulUnreduced r.cF r.tF

/-! The ghosts' values at the cuts. -/

def VA1 (r : IC) (g : Nat → BitVec 64) : Prop := r.T39 g ∧ UnredAt g r.Um
def VB1 (r : IC) (g : Nat → BitVec 64) : Prop := r.T39 g ∧ RedAt g r.Um
def VN (r : IC) (g : Nat → BitVec 64) : Prop := r.T39 g ∧ f3 g 44 45 46 = r.mF
def VA2 (r : IC) (g : Nat → BitVec 64) : Prop :=
  r.T39 g ∧ (g 31 = lo64 r.Un.d0 ∧ g 33 = hi64 r.Un.d0) ∧ f3 g 44 45 46 = r.mF
def VF (r : IC) (g : Nat → BitVec 64) : Prop := r.T39 g ∧ g 47 = r.iF ∧ f3 g 44 45 46 = r.mF
def VA3 (r : IC) (g : Nat → BitVec 64) : Prop := r.T39 g ∧ UnredAt g r.Ut
def VB3 (r : IC) (g : Nat → BitVec 64) : Prop := r.T39 g ∧ RedAt g r.Ut
def VT (r : IC) (g : Nat → BitVec 64) : Prop := r.T39 g ∧ f3 g 48 49 50 = r.tF
def VA4 (r : IC) (g : Nat → BitVec 64) : Prop := r.T39 g ∧ UnredAt g r.Uq
def VB4 (r : IC) (g : Nat → BitVec 64) : Prop := r.T39 g ∧ RedAt g r.Uq
def VX (r : IC) (g : Nat → BitVec 64) : Prop := r.T39 g ∧ f3 g 51 52 53 = r.qF

/-- **The piece's own writes**, as `Mid.of_step` takes them: the callees' stack and frame bytes
off the rows' area. -/
def Wm (r : IC) (p : BitVec 64) : Prop :=
  scratchRet r.c.m0 (r.c.S + 8) p ∨
    (InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p ∧ ¬ rowsArea r.c.R p)

end IC

end

public section

namespace IC

variable [Host] {ρ : RunCfg} {r : IC}

/-! ## The values -/

theorem kG_eq {g : Nat → BitVec 64} (hg : r.Gh g) : kG g = r.kF := by
  show (⟨g 13, g 23, g 14⟩ : F192) = _
  rw [hg.k0, hg.k1, hg.k2]

theorem t39_keep {σ : List (Nat × Sym)} (h : σ.lookup 39 = none) {env : Env}
    (ht : r.T39 env.vars) : r.T39 (gOf σ env) := by
  unfold T39 at *
  rw [gOf_keep h]
  exact ht

theorem f3_keep {σ : List (Nat × Sym)} {a b c : Nat} (ha : σ.lookup a = none)
    (hb : σ.lookup b = none) (hc : σ.lookup c = none) {env : Env} :
    f3 (gOf σ env) a b c = f3 env.vars a b c := by
  simp only [f3, gOf_keep ha, gOf_keep hb, gOf_keep hc]

omit [Host] in
/-- `a`'s state code's low byte: `2` or not. -/
theorem code_cmp {b : Nat} (hb : b < 256) :
    (low .W8 ((UnOp.bytes 0 1).apply .W64 (BitVec.ofNat 64 b)) == low .W8 2#64) = decide (b = 2) := by
  have h64 : b % 2 ^ 64 = b := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hb (by decide))
  have h8 : b % 2 ^ 8 = b := Nat.mod_eq_of_lt hb
  have e : low .W8 ((UnOp.bytes 0 1).apply .W64 (BitVec.ofNat 64 b)) = BitVec.ofNat 8 b := by
    show low .W8 (Sym.bytesOf (BitVec.ofNat 64 b) 0 1) = _
    apply BitVec.eq_of_toNat_eq
    simp only [low, Width.bits, Sym.bytesOf, BitVec.toNat_setWidth, BitVec.toNat_ofNat, h64,
      Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mul_one, h8]
  rw [e]
  by_cases h : b = 2
  · subst h; rfl
  · rw [decide_eq_false h]
    apply beq_false_of_ne
    intro he
    have := congrArg BitVec.toNat he
    simp only [low, Width.bits, BitVec.toNat_ofNat, BitVec.toNat_setWidth, h8] at this
    exact h this

/-- **EBX, the cell `t`**: `cmovel` on `a`'s state code. -/
theorem rbx_val (P : r.Pre) {env : Env} (h43 : env.vars 43 = BitVec.ofNat 64 r.b)
    (h7 : env.vars 7 = reg r.m .rbp) (h12 : env.vars 12 = reg r.m .r12) :
    (rbxS.eval env).toNat = cellT r.ha r.aa r.ab := by
  have hb : r.b < 256 := by simpa using FrameAddress.wordAt_lt P.codeW
  have hw : ∀ x : BitVec 64, (UnOp.apply .trunc .W32 x).toNat = (x.setWidth 32).toNat := fun x ↦ by
    show ((x.setWidth 32).setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (x.setWidth 32).isLt (by decide))
  simp only [rbxS, Sym.eval, SBool.eval, CmpOp.apply, h43, code_cmp hb]
  by_cases hh : r.ha = true
  · rw [show decide (r.b = 2) = true from decide_eq_true (P.state.2 hh)]
    simp only [↓reduceIte]
    rw [hw, h7, P.pre.rbp]
    simp [cellT, hh]
  · rw [show decide (r.b = 2) = false from decide_eq_false fun h ↦ hh (P.state.1 h)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hw, h12, P.pre.r12]
    simp [cellT, hh]

/-! ## The edges -/

variable {k : Nat} {g : Nat → BitVec 64} {st : MachineState}

open ProverX64V3Clmul.Execute.SegmentsSegment (code)

theorem Pre.e1 (hR : ρ.Ok) (hI : HIn ρ r.c.toHCtx) (P : r.Pre) (hp : Placed SegmentsSegment.code k)
    (hA : r.At k E (Q r.MemF fun _ ↦ True) g st) : r.Reach ρ k A1 (Q r.MemF r.VA1) st :=
  P.edge hR hI (B := A1) hp hA wE ok_E.1 ok_E.2 rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil)
    rfl (fun _ _ h h' ↦ memF_step h h') fun d hg hfx _ ↦ by
      refine ⟨?_, ?_⟩
      · show (rbxS.eval (E.envAt k g d)).toNat = _
        exact rbx_val P hg.code (hfx.regs .rbp) (hfx.regs .r12)
      · have h := unred_m (E.envAt k g d) (g' := gOf σ1 (E.envAt k g d)) fun _ ↦ rfl
        rwa [show (E.envAt k g d).vars = g from rfl, phi2_eq, kG_eq hg] at h

theorem Pre.e2 (hR : ρ.Ok) (hI : HIn ρ r.c.toHCtx) (P : r.Pre) (hp : Placed SegmentsSegment.code k)
    (hA : r.At k A1 (Q r.MemF r.VA1) g st) : r.Reach ρ k B1 (Q r.MemF r.VB1) st :=
  P.edge hR hI (B := B1) hp hA wA1 ok_A1.1 ok_A1.2 rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil)
    rfl (fun _ _ h h' ↦ memF_step h h') fun d _ _ hv ↦
      ⟨t39_keep rfl hv.1, red_of (A1.envAt k g d) hv.2 fun _ ↦ rfl⟩

theorem Pre.e3 (hR : ρ.Ok) (hI : HIn ρ r.c.toHCtx) (P : r.Pre) (hp : Placed SegmentsSegment.code k)
    (hA : r.At k B1 (Q r.MemF r.VB1) g st) : r.Reach ρ k N (Q r.MemF r.VN) st :=
  P.edge hR hI (B := N) hp hA wB1 ok_B1.1 ok_B1.2 rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil)
    rfl (fun _ _ h h' ↦ memF_step h h') fun d _ _ hv ↦
      ⟨t39_keep rfl hv.1, limbs_of (B1.envAt k g d) hv.2 (j := 44) fun _ ↦ rfl⟩

theorem Pre.e4 (hR : ρ.Ok) (hI : HIn ρ r.c.toHCtx) (P : r.Pre) (hp : Placed SegmentsSegment.code k)
    (hA : r.At k N (Q r.MemF r.VN) g st) : r.Reach ρ k A2 (Q r.MemF r.VA2) st :=
  P.edge hR hI (B := A2) hp hA wN ok_N.1 ok_N.2 rfl rfl rfl rfl (by decide) rfl
    (fun _ _ h h' ↦ memF_step h h') fun d hg _ hv ↦ by
      have h := norm_of (N.envAt k g d) (g' := gOf σ2 (N.envAt k g d)) fun _ ↦ rfl
      rw [show (N.envAt k g d).vars = g from rfl, kG_eq hg, hv.2] at h
      exact ⟨t39_keep rfl hv.1, h, (f3_keep rfl rfl rfl).trans hv.2⟩

theorem Pre.e5 (hR : ρ.Ok) (hI : HIn ρ r.c.toHCtx) (P : r.Pre) (hp : Placed SegmentsSegment.code k)
    (hInv : InvE ρ)
    (hA : r.At k A2 (Q r.MemF r.VA2) g st) : r.Reach ρ k F (Q r.MemO r.VF) st :=
  P.call hR hI hp hInv hA fun d g' _ hv hk h47 ↦ by
    refine ⟨?_, ?_, ?_⟩
    · unfold T39; rw [hk 39 (by decide)]; exact hv.1
    · rw [h47, eval_nRed, show (A2.envAt k g d).vars = g from rfl, hv.2.1.1, hv.2.1.2,
        ← reduce_halves]
      show _ = inv64 ((mulUnreduced r.kF r.mF).reduce).c0
      rw [F192Unreduced.reduce_eq]
      rfl
    · rw [← hv.2.2]
      simp only [f3, hk 44 (by decide), hk 45 (by decide), hk 46 (by decide)]

theorem Pre.e6 (hR : ρ.Ok) (hI : HIn ρ r.c.toHCtx) (P : r.Pre) (hp : Placed SegmentsSegment.code k)
    (hA : r.At k F (Q r.MemO r.VF) g st) : r.Reach ρ k A3 (Q r.MemO r.VA3) st :=
  P.edge hR hI (B := A3) hp hA wF ok_F.1 ok_F.2 rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil)
    rfl (fun _ _ h h' ↦ memO_step h h') fun d _ _ hv ↦ by
      have h := unred_t (F.envAt k g d) (g' := gOf σ3 (F.envAt k g d)) fun _ ↦ rfl
      rw [show (F.envAt k g d).vars = g from rfl, hv.2.2, hv.2.1] at h
      exact ⟨t39_keep rfl hv.1, h⟩

theorem Pre.e7 (hR : ρ.Ok) (hI : HIn ρ r.c.toHCtx) (P : r.Pre) (hp : Placed SegmentsSegment.code k)
    (hA : r.At k A3 (Q r.MemO r.VA3) g st) : r.Reach ρ k B3 (Q r.MemO r.VB3) st :=
  P.edge hR hI (B := B3) hp hA wA3 ok_A3.1 ok_A3.2 rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil)
    rfl (fun _ _ h h' ↦ memO_step h h') fun d _ _ hv ↦
      ⟨t39_keep rfl hv.1, red_of (A3.envAt k g d) hv.2 fun _ ↦ rfl⟩

theorem Pre.e8 (hR : ρ.Ok) (hI : HIn ρ r.c.toHCtx) (P : r.Pre) (hp : Placed SegmentsSegment.code k)
    (hA : r.At k B3 (Q r.MemO r.VB3) g st) : r.Reach ρ k T (Q r.MemO r.VT) st :=
  P.edge hR hI (B := T) hp hA wB3 ok_B3.1 ok_B3.2 rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil)
    rfl (fun _ _ h h' ↦ memO_step h h') fun d _ _ hv ↦
      ⟨t39_keep rfl hv.1, limbs_of (B3.envAt k g d) hv.2 (j := 48) fun _ ↦ rfl⟩

theorem Pre.e9 (hR : ρ.Ok) (hI : HIn ρ r.c.toHCtx) (P : r.Pre) (hp : Placed SegmentsSegment.code k)
    (hA : r.At k T (Q r.MemO r.VT) g st) : r.Reach ρ k A4 (Q r.MemO r.VA4) st :=
  P.edge hR hI (B := A4) hp hA wT ok_T.1 ok_T.2 rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil)
    rfl (fun _ _ h h' ↦ memO_step h h') fun d hg _ hv ↦ by
      have h := unred_q (T.envAt k g d) (g' := gOf σ4 (T.envAt k g d)) fun _ ↦ rfl
      rw [show (T.envAt k g d).vars = g from rfl, hg.c, hv.2] at h
      exact ⟨t39_keep rfl hv.1, h⟩

theorem Pre.e10 (hR : ρ.Ok) (hI : HIn ρ r.c.toHCtx) (P : r.Pre) (hp : Placed SegmentsSegment.code k)
    (hA : r.At k A4 (Q r.MemO r.VA4) g st) : r.Reach ρ k B4 (Q r.MemO r.VB4) st :=
  P.edge hR hI (B := B4) hp hA wA4 ok_A4.1 ok_A4.2 rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil)
    rfl (fun _ _ h h' ↦ memO_step h h') fun d _ _ hv ↦
      ⟨t39_keep rfl hv.1, red_of (A4.envAt k g d) hv.2 fun _ ↦ rfl⟩

theorem Pre.e11 (hR : ρ.Ok) (hI : HIn ρ r.c.toHCtx) (P : r.Pre) (hp : Placed SegmentsSegment.code k)
    (hA : r.At k B4 (Q r.MemO r.VB4) g st) : r.Reach ρ k X (Q r.MemO r.VX) st :=
  P.edge hR hI (B := X) hp hA wB4 ok_B4.1 ok_B4.2 rfl rfl rfl rfl (by decide) rfl
    (fun _ _ h h' ↦ memO_step h h') fun d _ _ hv ↦
      ⟨t39_keep rfl hv.1, limbs_of (B4.envAt k g d) hv.2 (j := 51) fun _ ↦ rfl⟩

/-- `Reach` then a cut's continuation. -/
theorem Reach.then {B : Cut2} {Qb : (Nat → BitVec 64) → MachineData → Prop}
    {R : MachineState → Prop} (h : r.Reach ρ k B Qb st)
    (next : ∀ g st', r.At k B Qb g st' → Eventually ρ.tr R st') :
    Eventually ρ.tr R st :=
  Eventually.bindR h fun _ ⟨g, hA⟩ ↦ next g _ hA

/-- **The piece's run to `X`.** -/
theorem Pre.run (hR : ρ.Ok) (hI : HIn ρ r.c.toHCtx) (P : r.Pre) (hp : Placed SegmentsSegment.code k)
    (hInv : InvE ρ) :
    r.Reach ρ k X (Q r.MemO r.VX) ⟨r.m, Host.addrOf (k + 8641)⟩ :=
  (P.e1 hR hI hp P.entry_at).then fun _ _ h ↦ (P.e2 hR hI hp h).then fun _ _ h ↦
    (P.e3 hR hI hp h).then fun _ _ h ↦ (P.e4 hR hI hp h).then fun _ _ h ↦ (P.e5 hR hI hp hInv h).then fun _ _ h ↦
    (P.e6 hR hI hp h).then fun _ _ h ↦ (P.e7 hR hI hp h).then fun _ _ h ↦ (P.e8 hR hI hp h).then fun _ _ h ↦
    (P.e9 hR hI hp h).then fun _ _ h ↦ (P.e10 hR hI hp h).then fun _ _ h ↦ P.e11 hR hI hp h

/-! ## At `X` -/

omit [Host] in
/-- A word of a cut's frame, read back: the bytes of `x` at the frame's `o + 8` (from `R - 8`). -/
theorem wordAt_of_known {d : DataMem} {R x : BitVec 64} {o : Nat}
    (h : ∀ i < 8, d.get? (R - 8#64 + BitVec.ofNat 64 (o + 8 + i)) = some (Sym.byteOf x i)) :
    WordAt d (R + BitVec.ofNat 64 o) 8 x.toNat :=
  wordAt_of_digits ((show (256 : Nat) ^ 8 = 2 ^ 64 from rfl) ▸ x.isLt) fun i hi ↦ by
    have e : R + BitVec.ofNat 64 o + BitVec.ofNat 64 i = R - 8#64 + BitVec.ofNat 64 (o + 8 + i) := by
      rw [FrameAddress.sub8_add _ _ (by omega), show o + 8 + i - 8 = o + i by omega,
        BitVec.ofNat_add, BitVec.add_assoc]
    rw [e, h i hi, Sym.byteOf, Nat.pow_mul]

/-- The piece's writes are no read-only data. -/
theorem Pre.W_ro (P : r.Pre) {p : BitVec 64} (hW : r.Wm p) : ¬ RoByte p := by
  intro hro
  have hnwF : NoWrap (frameReg r.c.R).1 (frameReg r.c.R).2 := P.fr.noWrap
  rcases hW with hs | ⟨hf, -⟩
  · have hs' : scratchRet r.m (r.c.S + 8) p := by
      unfold scratchRet at hs ⊢; rw [P.pre.rsp, ← P.op.rsp]; exact hs
    obtain ⟨x, hx, -, hca, -⟩ := P.on.ro hro
    exact not_inRange_of_apart' hca.1 (ProverX64V3Clmul.Execute.SegWalk.stack_noWrap P.on.rt.1)
      hca.2.1 hx hs'
  · have F := P.fr
    rcases hro with ((⟨l, hl, hin⟩ | hin) | hin | ⟨x, hx, hin⟩ | ⟨x, hx, hin⟩ | ⟨x, hx, hin⟩)
    · exact not_inRange_of_apart' (P.on.consts.1 l hl).2.2.1 hnwF
        (F.lookups l hl _ List.mem_cons_self) hin hf
    · rcases hin with hin | hin
      · exact not_inRange_of_apart' P.on.consts.2.2.1 hnwF F.frob hin hf
      · exact not_inRange_of_apart' P.on.consts.2.1.2.1.2.1 hnwF F.errno hin hf
    · exact not_inRange_of_apart' P.on.vtable.1.2 hnwF F.vtable hin hf
    · exact not_inRange_of_apart' (P.on.pool_solid (List.mem_append_left _
        (List.mem_append_left _ hx))).1 hnwF (F.pools x (List.mem_append_left _ hx)) hin hf
    · exact not_inRange_of_apart' (P.on.pool_solid (List.mem_append_left _
        (List.mem_append_right _ hx))).1 hnwF (F.pools x (List.mem_append_right _ hx)) hin hf
    · exact not_inRange_of_apart' (P.on.pool_solid (List.mem_append_right _ hx)).1 hnwF
        (F.segConsts x hx) hin hf

/-- **The piece's memory effect is a step** of the machine to itself: the frame's writes and
`F64::inv`'s stack. -/
theorem Pre.step_X (P : r.Pre) {d : MachineData} (hk : Kept r.m.dmem d.dmem)
    (hw : r.MemO d) :
    SegStep r.c.rt (r.c.S + 8) r.σ r.c.sa r.h r.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh r.tb r.Wm
      r.σ r.h r.s r.tb r.m d := by
  have O := P.on
  refine SegStep.of_writes (X := fun p ↦ r.WrF p ∨ r.Ob p) O.rt.2.1 O.rt.2.2.1 O.rt.2.2.2.2.1
    O.held.live hk hw (fun p hp ↦ .inr ?_) (fun p hp ↦ ?_) (fun l hl i hi hp ↦ ?_)
    (O.held.agree hk fun p hp ↦ hw p fun hx ↦ ?_) rfl (fun p hp ↦ ?_)
  · rcases hp with hp | hp
    · exact .inr (P.wrF_frame hp)
    · exact .inl (P.ob_scratch0 hp)
  · rcases hp with hp | hp
    · exact P.fr.notOwned p ⟨_, List.mem_singleton_self _, (P.wrF_frame hp).1⟩
    · exact O.rt.2.2.2.1 p (P.ob_scratch hp)
  · rcases hp with hp | hp
    · exact P.fr.got l hl i hi (P.wrF_frame hp).1
    · exact O.rt.2.2.2.2.2 l hl i hi (P.ob_scratch hp)
  · rcases hx with hx | hx
    · exact foot_not_frame O.held P.fr hp (P.wrF_frame hx).1
    · exact (O.foot hp).2.1 (P.ob_scratch hx)
  · rcases hp with hp | hp
    · exact mapped_byte P.fr.mapped (P.wrF_frame hp).1
    · exact mapped_byte O.rt.1.2.2 (P.ob_scratch hp)

omit [Host] in
/-- The quotient's word is `c · k⁻¹`. -/
theorem qF_toE : r.vc * r.vk⁻¹ = r.qF.toE :=
  (quot_toE (k := r.kF) (c := r.cF) rfl rfl rfl rfl).symm

/-- **At `X`, `BPutPre`** with the quotient and the cell `t`. -/
theorem Pre.out (P : r.Pre) (hA : r.At k X (Q r.MemO r.VX) g st) :
    st.pc = Host.addrOf (k + 8805) ∧
      BPutPre r.c r.aa r.ab r.ac r.s (cellT r.ha r.aa r.ab) (r.vc * r.vk⁻¹) st.data := by
  obtain ⟨hg, hdf, hM, hT, hq⟩ := hA.p
  have hm := hA.m
  obtain ⟨b0, -⟩ := base_f (k := k) (B := X) rfl (g := g) (d := st.data)
  rw [hg.base] at b0
  have M := P.pre.toMid
  have hk : Kept r.m.dmem st.data.dmem := hA.kept
  have reg_of : ∀ (rr : Reg64) (j : Nat), X.S.reg rr = some (.var j) → reg st.data rr = g j :=
    fun rr j h ↦ hm.regs rr _ h
  have hrsp : rspOf st.data = r.c.R := by
    show st.data.regs.get64 .rsp = _
    rw [hm.regs .rsp (.ptr 0 8) rfl]
    show (X.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [b0]
    exact BitVec.sub_add_cancel _ _
  have known : ∀ (o : Nat) (j : Nat), (⟨0, o + 8, 8, .var j⟩ : Write) ∈ X.S.known →
      WordAt st.data.dmem (r.c.R + BitVec.ofNat 64 o) 8 (g j).toNat := fun o j hw ↦
    wordAt_of_known fun i hi ↦ by
      have := hm.known _ hw i hi
      rwa [show (X.envAt k g st.data).base 0 = r.c.R - 8#64 from b0] at this
  -- The frame's words, kept.
  have kept : ∀ {o n v : Nat}, 0 < n → o + n ≤ 2800 →
      (o + n ≤ 64 ∨ (80 ≤ o ∧ o + n ≤ 144) ∨ (160 ≤ o ∧ o + n ≤ 192) ∨ 208 ≤ o) →
      WordAt r.m.dmem (r.c.R + BitVec.ofNat 64 o) n v →
      WordAt st.data.dmem (r.c.R + BitVec.ofNat 64 o) n v := fun hn hon hsep hw ↦
    P.word_kept hM hn hon hsep hw
  have hs := P.step_X hk hM
  have hMid : Mid r.c false r.ac r.s st.data :=
    M.of_step P.step P.rows P.on P.fr P.lk P.off hs (fun _ h ↦ h) (fun _ h ↦ P.W_ro h) rfl rfl hrsp
      hdf ((reg_of .r15 15 rfl).trans (hA.fixed.regs .r15))
      (fun p hp hfw ↦ hM p fun hx ↦ hx.elim (fun h ↦ hfw (P.wrF_fw h))
        fun h ↦ P.ob_not_frame h hp)
      (kept (o := 96) (by decide) (by decide) (by decide) M.acW)
      (kept (o := 48) (by decide) (by decide) (by decide) M.acW48)
      (kept (o := 112) (by decide) (by decide) (by decide) M.tag)
      (by
        have := kept (o := 0) (n := 8) (by decide) (by decide) (by decide)
          (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact M.segW)
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this)
      (kept (o := 176) (by decide) (by decide) (by decide) M.pendW)
      (kept (o := 488) (by decide) (by decide) (by decide) M.fixW)
  have q0 : g 51 = r.qF.c0 := congrArg F192.c0 hq
  have q1 : g 52 = r.qF.c1 := congrArg F192.c1 hq
  have q2 : g 53 = r.qF.c2 := congrArg F192.c2 hq
  have hv : r.vc * r.vk⁻¹ = r.qF.toE := qF_toE
  have r12 : reg st.data .r12 = reg r.m .r12 := (reg_of .r12 12 rfl).trans (hA.fixed.regs .r12)
  have rbp : reg st.data .rbp = reg r.m .rbp := (reg_of .rbp 7 rfl).trans (hA.fixed.regs .rbp)
  refine ⟨hA.pc, { hMid with
    aaW := kept (o := 32) (by decide) (by decide) (by decide) P.pre.aaW
    abW := kept (o := 24) (by decide) (by decide) (by decide) P.pre.abW
    r12 := by rw [r12]; exact P.pre.r12
    rbp := by rw [rbp]; exact P.pre.rbp
    aaLt := P.pre.aaLt
    abLt := P.pre.abLt
    nbump := P.pre.nbump
    fit := P.pre.fit
    v64 := ?_
    v192 := ?_
    v2 := ?_
    rbx := ?_
    tLt := ?_ }⟩
  · rw [hv]
    have w0 := known 64 51 (by decide)
    have w1 := known 72 52 (by decide)
    rw [q0] at w0
    rw [q1] at w1
    exact ⟨w0, w1⟩
  · rw [hv]
    have w0 := known 192 51 (by decide)
    have w1 := known 200 52 (by decide)
    rw [q0] at w0
    rw [q1] at w1
    exact ⟨w0, w1⟩
  · rw [hv, reg_of .r14 53 rfl, q2]
    rfl
  · rw [reg_of .rbx 39 rfl]
    exact hT
  · unfold cellT
    split
    · exact P.pre.abLt
    · exact P.pre.aaLt

end IC

/-! ## The contract -/

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx}

/-- **(e) The quotient meets `InvSpec`**, given `F64::inv`'s contract and its stack within the
handler's callees'. -/
theorem inv_spec (hR : ρ.Ok) (hIn : HIn ρ c.toHCtx) (hp : Placed SegmentsSegment.code k)
    (hInv : InvE ρ)
    (hS : Field.Inv.invStack ≤ c.S) : InvSpec ρ k c := by
  intro aa ab ac s ha vk vc m H _ _ _ hI
  obtain ⟨σ1, h1, tb1, hs0, hra, hOn, hFr, hlk, hro⟩ := hI.step
  obtain ⟨b, hbW, hb⟩ := hI.code
  let r : IC := ⟨c, aa, ab, ac, s, ha, vk, vc, m, b, σ1, h1, tb1⟩
  have P : r.Pre := ⟨H, hI, hS, hbW, hb, hs0, hra, hOn, hFr, hlk, hro⟩
  exact Eventually.bindR (P.run hR hIn hp hInv) fun st ⟨g, hA⟩ ↦ .done _ (.inl (P.out hA))

end

#guard_axioms inv_spec

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv
