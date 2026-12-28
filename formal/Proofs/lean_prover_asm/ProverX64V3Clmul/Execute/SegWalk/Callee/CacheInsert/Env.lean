module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Model
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Arith
public import ProverX64V3Clmul.Hash.StepVals
public import ProverX64V3Clmul.Hash.Cap.Facts
public import ProverAsm.Commit.X64.Arith
public import ProverX64V3Clmul.Hash.Cache

/-!
# The cache's insert (x86-64): the walks' environment and values

`cenv F a st rs ro`: region 0 the frame (56 bytes at `F`), region 1 the header (32 at `a`), then `rs`, those
of `ro` read-only. `cenv_wf`, `match_c`: it is well formed and describes the state. The values: the key's
hash and `h2`, a group's masks (`mask_bits`, `spc_bits`), the bucket of a mask's lowest byte (`idx_eval`),
the mask without it (`clr_eval`, `zB_eval`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime (WordAt RunCfg)
open ProverX64V3Clmul.Execute.SegWalk.Callee.Over (OkAt xL withX body kS byteV_xL)
open ProverX64V3Clmul.Pool.Fixups (byteV vbyte H2At movmskB_getLsbD and_mask_mod)
open ProverX64V3Clmul.Hash (add64 and64 sub64 shl4 mul_ofNat bucket_end toNat_lt64)

@[expose] public section

/-- The environment of `st`: the frame at `F`, the header at `a`, then `rs`, `ro` read-only. -/
abbrev cenv (F a : BitVec 64) (st : MachineData) (rs : List (BitVec 64 × Nat)) (ro : List Nat)
    (ret : BitVec 64 := 0) : Env :=
  { Env.ofMachine st ((F, 56) :: (a, 32) :: rs) (fun _ ↦ 0) ret with roRegions := ro }

/-- The frame and the header: data memory, not wrapping, apart. -/
structure CBase (F a : BitVec 64) (d : DataMem) : Prop where
  frame : Mapped d F 56
  frameNw : NoWrap F 56
  hdr : Mapped d a 32
  hdrNw : NoWrap a 32
  apart : Apart F 56 a 32

/-- A region apart from the frame and the header, mapped, not wrapping. -/
def COff (F a : BitVec 64) (d : DataMem) (b : BitVec 64) (n : Nat) : Prop :=
  Mapped d b n ∧ NoWrap b n ∧ Apart F 56 b n ∧ Apart a 32 b n

/-- **The frame and the header are the run's**, in each memory. -/
def Frd (E : RunCfg) (F a : BitVec 64) : Prop :=
  ∀ d, (∀ q, InRange F 56 q → E.Rd d q ∧ E.Wr d q) ∧ ∀ q, InRange a 32 q → E.Rd d q ∧ E.Wr d q

end

public section

/-- **A walk from an environment `cenv`** (`walk_exp`), its regions the run's. -/
theorem walk_c [Host] {E : RunCfg} (hE : E.Ok) {k : Nat} (hp : Placed ProverX64V3Clmul.Execute.ExecuteFoldInsert.code k) {i : Nat}
    {S : SState} {es : List ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Exp}
    (hw : ProverX64V3Clmul.Execute.SegWalk.Callee.Over.chk (wk i S) es = true) {F a : BitVec 64} (hU : Frd E F a) {st : MachineState}
    {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} (hrs : RAcc E st.data.dmem ro rs)
    (hwf : (cenv F a st.data rs ro ret).WFRo) (hret : AllOf (fun e ↦ e.stop.RetOk (cenv F a st.data rs ro ret) k) es)
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match (cenv F a st.data rs ro ret) S st.data) {R : MachineState → Prop}
    (cont : AllOf (fun e ↦ ∀ S, e.ok S = true → ∀ st', Match (cenv F a st.data rs ro ret) S st'.data →
      CondsOk (cenv F a st.data rs ro ret) e.conds → e.stop.Ok (cenv F a st.data rs ro ret) k st' → Eventually E.tr R st') es) :
    Eventually E.tr R st := by
  have key : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (cenv F a st.data rs ro ret).regions[r]? = some (b, n) → ∀ i < n,
      E.Rd st.data.dmem (b + BitVec.ofNat 64 i) ∧ (r ∉ ro → E.Wr st.data.dmem (b + BitVec.ofNat 64 i)) := by
    intro r b n hb i hi
    match r, hb with
    | 0, hb => cases hb; exact ((hU _).1 _ (ProverX64V3Clmul.Hash.inRange_add _ hi)).imp_right fun h _ ↦ h
    | 1, hb => cases hb; exact ((hU _).2 _ (ProverX64V3Clmul.Hash.inRange_add _ hi)).imp_right fun h _ ↦ h
    | r + 2, hb => exact hrs r b n hb i hi
  exact walk_exp hE hp hw hwf hret (fun r b n hb i hi ↦ (key r b n hb i hi).1)
    (fun r b n hb hr i hi ↦ (key r b n hb i hi).2 hr) hpc hm cont

theorem CBase.kept {F a : BitVec 64} {d d' : DataMem} (h : CBase F a d) (hk : Kept d d') : CBase F a d' :=
  ⟨fun i hi ↦ hk _ (h.frame i hi), h.frameNw, fun i hi ↦ hk _ (h.hdr i hi), h.hdrNw, h.apart⟩

theorem COff.kept {F a b : BitVec 64} {n : Nat} {d d' : DataMem} (h : COff F a d b n) (hk : Kept d d') :
    COff F a d' b n := ⟨fun i hi ↦ hk _ (h.1 i hi), h.2⟩

/-- A part of such a region. -/
theorem COff.sub {F a b : BitVec 64} {d : DataMem} {n o k : Nat} (h : COff F a d b n) (hk : o + k ≤ n)
    (h0 : 0 < k) : COff F a d (b + BitVec.ofNat 64 o) k := by
  obtain ⟨hm, hnw, h1, h2⟩ := h
  unfold NoWrap at hnw
  have hb : (b + BitVec.ofNat 64 o).toNat = b.toNat + o := toNat_add_ofNat _ _ (by omega)
  refine ⟨fun i hi ↦ by rw [addr_add]; exact hm _ (by omega), by unfold NoWrap; omega, ?_, ?_⟩
  all_goals unfold Apart at *; rw [hb]; omega

variable [Kraken.Labels] {F a : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat}
  {ret : BitVec 64}

omit [Kraken.Labels] in
/-- **The environment is well formed**, the further regions pairwise apart. -/
theorem cenv_wf (hb : CBase F a st.dmem) (hrs : ∀ e ∈ rs, COff F a st.dmem e.1 e.2)
    (hpw : rs.Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2) : (cenv F a st rs ro ret).WFRo := by
  refine ProverAsm.Runtime.X64.FinishGrow.wfro_of (fun x hx ↦ ?_) (fun x hx ↦ ?_) ?_
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact hb.frameNw
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hb.hdrNw
    · exact (hrs _ hx).2.1
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact hb.frame
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hb.hdr
    · exact (hrs _ hx).1
  · refine List.pairwise_cons.2 ⟨fun e he ↦ ?_, List.pairwise_cons.2 ⟨fun e he ↦ (hrs e he).2.2.2, hpw⟩⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact hb.apart
    · exact (hrs e he).2.2.1

omit [Kraken.Labels] in
theorem cenv_one {b : BitVec 64} {n : Nat} (hb : CBase F a st.dmem) (h : COff F a st.dmem b n) :
    (cenv F a st [(b, n)] ro ret).WFRo :=
  cenv_wf hb (by simpa using h) (List.pairwise_singleton _ _)

omit [Kraken.Labels] in
theorem cenv_nil (hb : CBase F a st.dmem) : (cenv F a st [] ro ret).WFRo :=
  cenv_wf hb (fun _ h ↦ by cases h) List.Pairwise.nil

omit [Kraken.Labels] in
theorem cenv_base {r : Nat} {b : BitVec 64} {n : Nat} (h : rs[r]? = some (b, n)) :
    (cenv F a st rs ro ret).base (r + 2) = b := by
  simp [Env.base, Env.ofMachine, h]

omit [Kraken.Labels] in
theorem cenv_base0 : (cenv F a st rs ro ret).base 0 = F := rfl

omit [Kraken.Labels] in
theorem cenv_base1 : (cenv F a st rs ro ret).base 1 = a := rfl

/-- The state a cut describes. -/
theorem match_c {sizes : List Nat} {known : List (Reg64 × Sym)} {labels : List (Label × Nat)}
    {bounds : List (Sym × Nat)} {al : List (Sym × Nat × Int)} (hreg : RegionsOk sizes rs)
    (hk : AllOf (fun p ↦ reg st p.1 = p.2.eval (cenv F a st rs ro ret)) known)
    (hl : AllOf (fun p ↦ (cenv F a st rs ro ret).base p.2 = (Kraken.Labels.label! p.1).toBitVec) labels)
    (hb : AllOf (fun p ↦ (p.1.eval (cenv F a st rs ro ret)).toNat < p.2) bounds)
    (hal : AllOf (fun p ↦ p.1.eval (cenv F a st rs ro ret) =
      (cenv F a st rs ro ret).base p.2.1 + BitVec.ofInt 64 p.2.2) al) :
    Match (cenv F a st rs ro ret) (withX (initRo ro (56 :: 32 :: sizes) known labels bounds al)) st :=
  (((match_ofMachine_ro (m := st) (regions := (F, 56) :: (a, 32) :: rs) (vars := fun _ ↦ 0) (ret := ret)
    (ro := ro) (sregions := 56 :: 32 :: sizes) (known := known) (labels := labels) (bounds := bounds)
    (aliases := al) ⟨rfl, rfl, hreg⟩ hk hl hb hal).withVReg .mm0 (vecOk_vreg .mm0)).withVReg .mm1
      (vecOk_vreg .mm1) |>.withVReg .mm2 (vecOk_vreg .mm2)).withVReg .mm3 (vecOk_vreg .mm3)

omit [Kraken.Labels] in
theorem ofInt0 (x : BitVec 64) : x + BitVec.ofInt 64 0 = x := by
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- The body's registers. -/
theorem body_ok (hrsp : rspOf st = F + 8#64) (hrdi : reg st .rdi = a) :
    AllOf (fun p ↦ reg st p.1 = p.2.eval (cenv F a st rs ro ret)) body :=
  ⟨by show rspOf st = F + BitVec.ofInt 64 8; rw [hrsp]; rfl,
    by show reg st .rdi = a + BitVec.ofInt 64 0; rw [hrdi, ofInt0], trivial⟩

/-! ## Values -/

omit [Kraken.Labels] in
/-- A vector register of the environment. -/
theorem cenv_mm {r : RegMm} : (cenv F a st rs ro ret).zmms r = st.zmms.get512 r := rfl

variable {env : Env}

omit [Kraken.Labels] in
theorem ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by simp

theorem eq64 {x y : Sym} : (SBool.cmp .eq .W64 x y).eval env = decide ((x.eval env).toNat = (y.eval env).toNat) :=
  ProverAsm.Commit.X64.eq_toNat _ _

/-- **The key's hash.** -/
theorem hash_eval {key : UInt64} (h : env.regs .rsi = key.toBitVec) : (hashS.eval env).toNat = ProverX64V3Clmul.Hash.hash64 key := by
  show (BinOp.apply .xor .W64 (BinOp.apply .mulhi .W64 (BitVec.ofNat 64 11400714819323198485) (env.regs .rsi))
    (BinOp.apply .mul .W64 (BitVec.ofNat 64 11400714819323198485) (env.regs .rsi))).toNat = _
  have hx : ∀ x y : BitVec 64, BinOp.apply .xor .W64 x y = x ^^^ y := fun x y ↦ by
    simp only [BinOp.apply, low_W64, ext_W64]
  have hm : ∀ x y : BitVec 64, BinOp.apply .mul .W64 x y = x * y := fun x y ↦ by
    simp only [BinOp.apply, low_W64, ext_W64]
  have hh : ∀ x y : BitVec 64, (BinOp.apply .mulhi .W64 x y).toNat = x.toNat * y.toNat / 2 ^ 64 := fun x y ↦
    ProverX64V3Clmul.HashCap.mulhi_nat x y
  have hK : (BitVec.ofNat 64 11400714819323198485).toNat = 0x9e3779b97f4a7c15 := rfl
  rw [hx, hm, BitVec.toNat_xor, hh, BitVec.toNat_mul, h, hK, Nat.xor_comm, Nat.mul_comm]
  rfl

/-- Its `h2`. -/
theorem h2_eval {h : Nat} (hr : (env.regs .r12).toNat = h) :
    (h2S.eval env).toNat = (ProverAsm.Runtime.HashTable.h2 h).toNat := by
  have := ProverX64V3Clmul.Hash.shr_nat (env.regs .r12) (n := 57) (by decide)
  rw [show (h2S.eval env).toNat = _ from this, hr, ProverAsm.Runtime.HashTable.h2, UInt8.toNat_ofNat']
  omega

/-- **XMM0's bytes are the key's `h2`.** -/
theorem h2At_h2L {h : Nat} (hr : (env.regs .r12).toNat = h) {z : BitVec 512} (hv : VecOk env h2L z) :
    H2At z (ProverAsm.Runtime.HashTable.h2 h).toNat := by
  intro q hq
  rw [vbyte, hv (q / 8) (by omega)]
  have hl : vlaneAt h2L (q / 8) = rep8 (mkUn .trunc .W8 (.un .trunc .W32 h2S)) := by
    rcases (by omega : q / 8 = 0 ∨ q / 8 = 1) with h | h <;> simp [vlaneAt, h2L, mkLanes, h]
  have he : (Sym.un .trunc .W32 h2S).eval env = UnOp.apply .trunc .W32 (h2S.eval env) := rfl
  have hlt := (ProverAsm.Runtime.HashTable.h2 h).toNat_lt
  rw [hl, eval_rep8, ProverX64V3Clmul.Pool.Fixups.rep8bv_byte _ (Nat.mod_lt _ (by decide)), toNat_low, he]
  simp only [UnOp.apply, toNat_ext, toNat_low, Width.bits]
  rw [h2_eval hr]
  omega

/-- **A mask of the bytes two vectors share.** -/
theorem mask_bits (x y : List Sym) (j : Nat) :
    (((movmskB 16 (cmpeqBLanes 2 x y)).eval env).toNat).testBit j =
      (decide (j < 16) && decide (byteV env x j = byteV env y j)) := by
  rw [← BitVec.getLsbD, ProverX64V3Clmul.Pool.Fixups.movmsk_cmpeq_getLsbD]

/-- **A mask of a vector's bytes' top bits.** -/
theorem spc_bits (ls : List Sym) (j : Nat) :
    (((movmskB 16 ls).eval env).toNat).testBit j = (decide (j < 16) && decide (0x80 ≤ byteV env ls j)) := by
  rw [← BitVec.getLsbD, movmskB_getLsbD (by decide)]
  congr 1
  have hx : byteV env ls j < 256 := Nat.mod_lt _ (by decide)
  generalize byteV env ls j = x at hx ⊢
  rcases Nat.lt_or_ge x 0x80 with h | h
  · rw [Nat.testBit_lt_two_pow (by omega : x < 2 ^ 7)]; simp [h]
  · have : x.testBit 7 = true := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, show x / 2 ^ 7 = 1 by omega]
      rfl
    simp [this, h]

theorem spc_lt (ls : List Sym) : ((movmskB 16 ls).eval env).toNat < 2 ^ 16 := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  rw [spc_bits]
  simp [show ¬j < 16 by omega]

/-- `tzcnt` of a 16-bit mask. -/
theorem ctz_eval {M : Sym} {R : Nat} (hR : (M.eval env).toNat = R) :
    (Sym.un .ctz .W32 M).eval env = BitVec.ofNat 64 (BitVec.ofNat 32 R).ctz.toNat := by
  have hlow : low .W32 (M.eval env) = BitVec.ofNat 32 R := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_low, hR, BitVec.toNat_ofNat]
  show ext .W32 (low .W32 (M.eval env)).ctz = _
  rw [hlow]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ext, BitVec.toNat_ofNat]
  have := (BitVec.ofNat 32 R).ctz.isLt
  omega

/-- **The bucket of a mask's lowest byte**, `(pos + tzcnt) & mask`. -/
theorem idx_eval {pos mask R : Nat} {P M : Sym} (hP : P.eval env = BitVec.ofNat 64 pos)
    (hR : (M.eval env).toNat = R) (hD : env.regs .rdx = BitVec.ofNat 64 mask) (hm : mask < 2 ^ 64) :
    (idxS P M).eval env = BitVec.ofNat 64 ((pos + (BitVec.ofNat 32 R).ctz.toNat) &&& mask) := by
  show BinOp.apply .and .W64 (BinOp.apply .add .W64 (P.eval env) ((Sym.un .ctz .W32 M).eval env)) (env.regs .rdx) = _
  rw [ctz_eval hR, hP, hD, add64, and64, ← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, and_mask_mod hm,
    toNat_lt64 (Nat.lt_of_le_of_lt Nat.and_le_right hm)]

/-- `Over`'s registers for the lowest bit's clearing, R9 there, R10 here. -/
abbrev env9 (env : Env) : Env := { env with regs := fun _ ↦ env.regs .r10 }

theorem zB_eval {R : Nat} (h : env.regs .r10 = BitVec.ofNat 64 R) (h1 : 1 ≤ R) (hR : R < 2 ^ 16) :
    zB.eval env = !decide (R &&& (R - 1) = 0) :=
  ProverX64V3Clmul.Execute.SegWalk.Callee.Over.eval_zB (env := env9 env) h h1 hR

theorem clr_eval {R : Nat} (h : env.regs .r10 = BitVec.ofNat 64 R) (h1 : 1 ≤ R) (hR : R < 2 ^ 16) :
    clrLow.eval env = BitVec.ofNat 64 (R &&& (R - 1)) :=
  ProverX64V3Clmul.Execute.SegWalk.Callee.Over.eval_clrLow (env := env9 env) h h1 hR

/-- `h2`'s byte. -/
theorem h2_byte {b : UInt8} (h : (env.regs .rcx).toNat = b.toNat) :
    Sym.byteOf ((Sym.un .trunc .W8 (.reg .rcx)).eval env) 0 = b := by
  show Sym.byteOf (UnOp.apply .trunc .W8 (env.regs .rcx)) 0 = _
  have e : ∀ v : BitVec 64, Sym.byteOf (UnOp.apply .trunc .W8 v) 0 = UInt8.ofNat (v.toNat % 256) := fun v ↦ by
    simp only [Sym.byteOf, UnOp.apply, toNat_ext, toNat_low, Width.bits, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  rw [e, h, Nat.mod_eq_of_lt b.toNat_lt, UInt8.ofNat_toNat]

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert
