module

public import ProverX64V3Clmul.Runtime.Threads.Start.Segs
public import ProverX64V3Clmul.Runtime.Threads.Start.HeadWalks
import all ProverX64V3Clmul.Runtime.Threads.Start.Walks
import all ProverX64V3Clmul.Runtime.Threads.Start.HeadWalks

/-!
# The loop head's segments on a worker's start path (threads, a thread's start)

The walks of `Start/HeadWalks.lean` and the head's frame walks of `Start/Walks.lean`, on the one path a new worker
takes, as runs on their bytes: the frame (the 128 bytes at `fsp`), and for `sArrW` the pool's two words of the
workers' array (the 16 bytes at `p + 576`, read only). A leaf's branch condition excludes the leaves off the path:

- `sArrW_run` (14 → 24): the worker's number below the array's length, so no bounds panic; R13 the record 8 below its
  `Once` word, R12 and R15 the thread's block, the frame's word at 56 three times the number;
- `sCur_run'` (25 → 27): `CURRENT` above `2` (set), so no `init_current`;
- `sInc_run'` (28 → 31): the count's increment did not overflow; RAX the handle, stored at 24;
- `sOnce3_run` (32, the `Once` word `3`) → 247, `hInit247_run` (247 → the call at 250, RDI the record, RSI the
  frame's slot at 24), `cOnceRet_run` (251 → 34), `cBack0_run` (34, the slot at 24 `0`, → 48: RBX stored at 8,
  `CURRENT`'s address at 16), `sGot_run'` (50 → 51, R13 `0`).

Each keeps the frame's words it does not write (`FrKept`).
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Pool
open ProverAsm.Runtime.LibcWitness (inRange_ofNat)

@[expose] public section

/-- The frame's `m` bytes at `fsp + o` are as at `u`. -/
def FrKept (fsp : BitVec 64) (o m : Nat) (u st : MachineData) : Prop :=
  ∀ q, InRange (fsp + BitVec.ofNat 64 o) m q → st.dmem.get? q = u.dmem.get? q

/-- The environment of `sArrW`: the frame, and the pool's words (read only). -/
abbrev envA (fsp pw : BitVec 64) (u : MachineData) : Env :=
  { Env.ofMachine u [(fsp, 128), (pw, 16)] (fun _ ↦ 0) 0 with roRegions := [1] }

end

public section

theorem envA_wf {fsp pw : BitVec 64} {u : MachineData} (hf : Mapped u.dmem fsp 128) (hnw : NoWrap fsp 128)
    (hg : Mapped u.dmem pw 16) (hgn : NoWrap pw 16) (hap : Apart fsp 128 pw 16) : (envA fsp pw u).WFRo :=
  Env.wf_of_ro ⟨⟨hf, hnw⟩, ⟨hg, hgn⟩, trivial⟩ fun r r' b₁ b₂ n₁ n₂ hro hne hb hb' ↦ by
    match r, r', hb, hb' with
    | 0, 0, _, _ => exact absurd rfl hne
    | 0, 1, hb, hb' => cases hb; cases hb'; exact hap
    | 0, _ + 2, _, hb' => simp at hb'
    | 1, _, _, _ => exact absurd (List.mem_singleton_self 1) hro
    | _ + 2, _, hb, _ => simp at hb

/-! The leaves' branch conditions and values, on the walk's start. -/

section
variable [Kraken.Labels] {E : Env}

/-- `jae` after `cmpq 8(%pool), %rbx`, taken: the array's length is at most the number. -/
theorem cond_notUlt {x y : BitVec 64} (hx : E.regs .rbx = x) (hy : (Sym.load 1 8 8).eval E = y)
    (h : (SBool.not (.cmp .ult .W64 (.reg .rbx) (.load 1 8 8))).eval E = true) : y.toNat ≤ x.toNat := by
  subst hx hy
  simp [SBool.eval, Sym.eval, CmpOp.apply, BitVec.ult] at h ⊢
  omega

/-- `jbe` after `cmpq $2, %rax`, taken: RAX is at most `2`. -/
theorem cond_le2 {x : BitVec 64} (hx : E.regs .rax = x)
    (h : ((SBool.cmp .ult .W64 (.reg .rax) (.lit 2)).or (.cmp .eq .W64 (.reg .rax) (.lit 2))).eval E = true) :
    x.toNat ≤ 2 := by
  subst hx
  simp [SBool.eval, Sym.eval, CmpOp.apply, BitVec.ult, Width.bits] at h
  rcases h with h | h <;> bv_omega

omit [Kraken.Labels] in
private theorem add64 (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by simp [BinOp.apply, low, ext]

omit [Kraken.Labels] in
private theorem mul64 (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by simp [BinOp.apply, low, ext]

/-- The record's address: the array plus 24 times the number. -/
theorem eval_r13 {a b : BitVec 64} (ha : (Sym.load 1 0 8).eval E = a) (hb : E.regs .rbx = b) :
    (Sym.bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rbx)
      (.lit 2))) (.lit 8))).eval E = a + b * 24#64 := by
  subst ha hb
  simp only [Sym.eval, add64, mul64]
  bv_omega

/-- Three times the number. -/
theorem eval_x3 {b : BitVec 64} (hb : E.regs .rbx = b) :
    (Sym.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rbx) (.lit 2))).eval E = b * 3#64 := by
  subst hb
  simp only [Sym.eval, add64, mul64]
  bv_omega

/-- `addq $-16, %rax`. -/
theorem eval_m16 {x : BitVec 64} (hx : E.regs .rax = x) :
    (Sym.bin .add .W64 (.lit 18446744073709551600) (.reg .rax)).eval E = x - 16#64 := by
  subst hx
  simp only [Sym.eval, add64]
  bv_omega

end

section
variable [Host] {k : Nat} {fsp p : BitVec 64}
  (hp : Placed Closure0Closure1Closure12.code k) (hnw : fsp.toNat + 128 ≤ 2 ^ 64)
include hp hnw

/-- **The workers' array's bounds check and the record's address** (14 → `CURRENT`'s load, 24): the worker's number
(RBX) below the array's length (the pool's word at `p + 584`), so no bounds panic; R13 the array (the pool's word at
`p + 576`) plus 24 times the number, R15 the thread's block (RAX), the frame's word at 56 three times the number. It
reads the frame and the pool's two words (the 16 bytes at `pw`, `p + 576`) and writes the frame. -/
theorem sArrW_run {u : MachineState} (hu : HAt k fsp p 14 u) {pw : BitVec 64} (hpw : pw = p + 576#64)
    (hg : Mapped u.data.dmem pw 16) (hgn : NoWrap pw 16) (hap : Apart fsp 128 pw 16)
    {n : Nat} (hlen : WordAt u.data.dmem (pw + 8#64) 8 n) (hlt : (reg u.data .rbx).toNat < n) :
    Eventually (fun s P ↦ step1Acc (fun q ↦ InRange fsp 128 q ∨ InRange pw 16 q) (InRange fsp 128) Host.exe s P ∧
        HeadPc s.pc)
      (fun st ↦ HAt k fsp p 24 st ∧ reg st.data .rax = reg u.data .rax ∧ reg st.data .rbx = reg u.data .rbx ∧
        reg st.data .r15 = reg u.data .rax ∧
        reg st.data .r13 = BitVec.ofNat 64 (wordOf u.data.dmem pw 8) + reg u.data .rbx * 24#64 ∧
        st.data.df = u.data.df ∧ WordAt st.data.dmem (fsp + BitVec.ofNat 64 56) 8 (reg u.data .rbx * 3#64).toNat)
      u := by
  have hwf := envA_wf hu.mapped hnw hg hgn hap
  have hm : Match (envA fsp pw u.data) hPoolW u.data :=
    match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨by
        show rspOf u.data = fsp + BitVec.ofInt 64 0
        rw [hu.rsp, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero], by
        show reg u.data .r14 = pw + BitVec.ofInt 64 (-576)
        rw [hu.r14, hpw, BitVec.add_assoc, show (576#64 : BitVec 64) + BitVec.ofInt 64 (-576) = 0#64 by decide,
          BitVec.add_zero], trivial⟩ trivial trivial trivial
  have hn64 : n < 2 ^ 64 := hlen.2 ▸ wordOf_lt8 _ _
  have h8 : (Sym.load 1 8 8).eval (envA fsp pw u.data) = BitVec.ofNat 64 n := Hrk.load_eval rfl hlen
  have h0 : (Sym.load 1 0 8).eval (envA fsp pw u.data) = BitVec.ofNat 64 (wordOf u.data.dmem pw 8) :=
    Hrk.load_eval (show pw + BitVec.ofNat 64 0 = pw by rw [BitVec.add_zero]) ⟨fun j hj ↦ hg j (by omega), rfl⟩
  have hrbx : (envA fsp pw u.data).regs .rbx = reg u.data .rbx := rfl
  refine walkOk (C := (· ∉ hCuts)) hp sArrW hwf (fun r b n hb j hj ↦ ?_) (fun r b n hb hro j hj ↦ ?_) hu.pc hm
    ⟨trivial, trivial, trivial⟩ ⟨fun _ ⟨_, hc, _⟩ ↦ ?_, fun st ⟨hs, _, hq⟩ ↦ .done _ ⟨⟨hq, ?_, ?_, ?_⟩,
      hs.regs .rax _ rfl, hs.regs .rbx _ rfl, hs.regs .r15 _ rfl, ?_, hs.df, ?_⟩, trivial⟩ (fun _ h ↦ h)
    (fun j hj hl ↦ ⟨k, j, hp, headPath_hCuts hj hl, rfl⟩) (by decide)
  · match r, hb with
    | 0, hb => cases hb; exact .inl (inRange_ofNat hj (by decide))
    | 1, hb => cases hb; exact .inr (inRange_ofNat hj (by decide))
    | _ + 2, hb => simp at hb
  · match r, hb with
    | 0, hb => cases hb; exact inRange_ofNat hj (by decide)
    | 1, _ => exact absurd (List.mem_singleton_self 1) hro
    | _ + 2, hb => simp at hb
  · have h := cond_notUlt hrbx h8 hc.1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64] at h
    omega
  · refine (hs.regs .rsp _ rfl).trans ?_
    show fsp + BitVec.ofInt 64 0 = fsp
    rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  · refine (hs.regs .r14 _ rfl).trans ?_
    show pw + BitVec.ofInt 64 (-576) = p
    rw [hpw, BitVec.add_assoc, show (576#64 : BitVec 64) + BitVec.ofInt 64 (-576) = 0#64 by decide,
      BitVec.add_zero]
  · exact fun j hj ↦ hs.kept_ro hwf _ (hu.mapped j hj)
  · exact (hs.regs .r13 _ rfl).trans (eval_r13 h0 hrbx)
  · have h := word_sym_at hs (E := envA fsp pw u.data) (r := 0) (a := fsp) rfl (o := 56) (by omega)
      (v := .bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rbx) (.lit 2))) (by decide)
    rwa [eval_x3 hrbx] at h

/-- **After `CURRENT`'s load** (25), `CURRENT` set (above `2`): to the `lock incq` (27), no register or byte
changed. -/
theorem sCur_run' {u : MachineState} (hu : HAt k fsp p 25 u) (hax : 2 < (reg u.data .rax).toNat) :
    Eventually (HAcc fsp) (fun st ↦ HAt k fsp p 27 st ∧ (∀ r, r ≠ .rsp → reg st.data r = reg u.data r) ∧
      st.data.df = u.data.df ∧ FrKept fsp 0 128 u.data st.data) u := by
  have hrax : (envH fsp u.data 0).regs .rax = reg u.data .rax := rfl
  refine hwalk (ret := 0) hp sCur hnw hu ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨_, hc, _⟩ ↦ ?_, fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_hat hnw hu hs rfl rfl hq,
      fun r hr ↦ hs.regs r (.reg r) (by cases r <;> first | rfl | exact absurd rfl hr),
      hs.df, leaf_bytes_kept hs (by omega) (by decide)⟩, trivial⟩
  have h := cond_le2 hrax hc.1
  omega

/-- **After the count's `lock incq`** (28), the flags of an increment that did not overflow (SF = OF, ZF clear): to
the `Once` word's load (31), RAX the handle (16 below `CURRENT`'s word) and stored at the frame's 24; every other
register kept, the frame's words at 0 to 24 and from 32 on kept. -/
theorem sInc_run' {u : MachineState} (hu : HAt k fsp p 28 u) (hsf : u.data.status.sf = u.data.status.of)
    (hzf : u.data.status.zf = false) :
    Eventually (HAcc fsp) (fun st ↦ HAt k fsp p 31 st ∧ reg st.data .rax = reg u.data .rax - 16#64 ∧
      (∀ r, r ≠ .rsp → r ≠ .rax → reg st.data r = reg u.data r) ∧ st.data.df = u.data.df ∧
      WordAt st.data.dmem (fsp + BitVec.ofNat 64 24) 8 (reg u.data .rax - 16#64).toNat ∧
      FrKept fsp 32 96 u.data st.data ∧ FrKept fsp 0 24 u.data st.data) u := by
  have hrax : (envH fsp u.data 0).regs .rax = reg u.data .rax := rfl
  have hv : (Sym.bin .add .W64 (.lit 18446744073709551600) (.reg .rax)).eval (envH fsp u.data 0) =
      reg u.data .rax - 16#64 := eval_m16 hrax
  refine hwalk (ret := 0) hp sInc hnw hu ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨_, hc, _⟩ ↦ ?_, fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_hat hnw hu hs rfl rfl hq,
      (hs.regs .rax _ rfl).trans hv,
      fun r h1 h2 ↦ hs.regs r (.reg r) (by cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2),
      hs.df, by
        have h := word_sym_at hs (r := 0) (a := fsp) rfl (o := 24) (by omega)
          (v := .bin .add .W64 (.lit 18446744073709551600) (.reg .rax)) (by decide)
        rwa [hv] at h,
      leaf_bytes_kept hs (by omega) (by decide), leaf_bytes_kept hs (by omega) (by decide)⟩, trivial⟩
  have h := hc.1
  simp [SBool.eval, Env.ofMachine, hsf, hzf] at h

/-- **After the `Once` word's load** (32), the word `3` in RAX: to `.LBB576_54` (247), no register or byte
changed. -/
theorem sOnce3_run {u : MachineState} (hu : HAt k fsp p 32 u) (hax : reg u.data .rax = 3#64) :
    Eventually (HAcc fsp) (fun st ↦ HAt k fsp p 247 st ∧ (∀ r, r ≠ .rsp → reg st.data r = reg u.data r) ∧
      st.data.df = u.data.df ∧ FrKept fsp 0 128 u.data st.data) u :=
  fwalkOk (Ok := HeadPc) (ret := 0) hp sOnce3 hnw hu.pc hu.mapped
    (match_ofMachine ⟨rfl, trivial⟩ ⟨by
      show rspOf u.data = fsp + BitVec.ofInt 64 0
      rw [hu.rsp, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero], hax, trivial⟩ trivial trivial trivial)
    ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_hat hnw hu hs rfl rfl hq, fun r hr ↦
        if h : r = .rax then h ▸ (hs.regs .rax _ rfl).trans hax.symm
        else hs.regs r (.reg r) (by cases r <;> first | rfl | exact absurd rfl hr | exact absurd rfl h),
      hs.df, leaf_bytes_kept hs (by omega) (by decide)⟩, trivial⟩
    (fun j hj hl ↦ ⟨k, j, hp, headPath_hCuts hj hl, rfl⟩) (by decide)

/-- **`.LBB576_54`** (247): to the call of `OnceLock::initialize` (250), RDI the record (R13), RSI the frame's slot
at 24; every other register and the frame kept. -/
theorem hInit247_run {u : MachineState} (hu : HAt k fsp p 247 u) :
    Eventually (HAcc fsp) (fun st ↦ HAt k fsp p 250 st ∧ reg st.data .rdi = reg u.data .r13 ∧
      reg st.data .rsi = fsp + BitVec.ofNat 64 24 ∧
      (∀ r, r ≠ .rsp → r ≠ .rdi → r ≠ .rsi → reg st.data r = reg u.data r) ∧
      st.data.df = u.data.df ∧ FrKept fsp 0 128 u.data st.data) u :=
  hwalkOn hp (fun _ h ↦ List.mem_append_right _ h) hInit247 hnw hu (ret := 0) ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_hat hnw hu hs rfl rfl hq, hs.regs .rdi _ rfl, leaf_ptr (o := 24) hs rfl,
      fun r h1 h2 h3 ↦ hs.regs r (.reg r) (by
        cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3),
      hs.df, leaf_bytes_kept hs (by omega) (by decide)⟩, trivial⟩
    (by decide)

/-- **Back from `OnceLock::initialize`** (251): the jump back to `.LBB576_4` (34), no register or byte changed. -/
theorem cOnceRet_run {u : MachineState} (hu : HAt k fsp p 251 u) :
    Eventually (HAcc fsp) (fun st ↦ HAt k fsp p 34 st ∧ (∀ r, r ≠ .rsp → reg st.data r = reg u.data r) ∧
      st.data.df = u.data.df ∧ FrKept fsp 0 128 u.data st.data) u :=
  hwalkOn hp (fun _ h ↦ List.mem_append_right _ h) cOnceRet hnw hu (ret := 0) ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_hat hnw hu hs rfl rfl hq,
      fun r hr ↦ hs.regs r (.reg r) (by cases r <;> first | rfl | exact absurd rfl hr),
      hs.df, leaf_bytes_kept hs (by omega) (by decide)⟩, trivial⟩
    (by decide)

/-- **`.LBB576_4`** (34), the frame's slot at 24 `0` (the reference moved into the record): RBX to the frame's 8,
the `lock decq` skipped, `CURRENT`'s address (R15 plus its `@DTPOFF`) to the frame's 16, to the GOT load of
`syscall` (48); R13, R14 and RBP kept, the frame's words at 24 and 56 kept. -/
theorem cBack0_run {u : MachineState} (hu : HAt k fsp p 34 u)
    (h0 : ∀ j < 8, u.data.dmem.get? (fsp + BitVec.ofNat 64 (24 + j)) = some 0) :
    Eventually (HAcc fsp) (fun st ↦ HAt k fsp p 48 st ∧ reg st.data .r13 = reg u.data .r13 ∧
      reg st.data .r14 = reg u.data .r14 ∧ reg st.data .rbp = reg u.data .rbp ∧ st.data.df = u.data.df ∧
      WordAt st.data.dmem (fsp + BitVec.ofNat 64 16) 8
        (reg u.data .r15 + (Kraken.label! currentDtpoffLabel).toBitVec).toNat ∧
      FrKept fsp 56 8 u.data st.data ∧ FrKept fsp 24 8 u.data st.data) u :=
  fwalkOk (Ok := HeadPc) (ret := 0) hp cBack0 hnw hu.pc hu.mapped
    ((envH_match hu.rsp 0).withKnownBytes fun j hj ↦ by
      show u.data.dmem.get? (fsp + BitVec.ofNat 64 (24 + j)) = some (byteOf (BitVec.ofNat 64 0) j)
      rw [h0 j hj]
      simp [byteOf])
    ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_hat hnw hu hs rfl rfl hq, hs.regs .r13 _ rfl, hs.regs .r14 _ rfl,
      hs.regs .rbp _ rfl, hs.df,
      word_sym_at hs (r := 0) (a := fsp) rfl (o := 16) (by omega)
        (v := .bin .add .W64 (.reg .r15) (.label currentDtpoffLabel)) (by decide),
      leaf_bytes_kept hs (by omega) (by decide), leaf_bytes_kept hs (by omega) (by decide)⟩, trivial⟩
    (fun j hj hl ↦ ⟨k, j, hp, headPath_hCuts hj hl, rfl⟩) (by decide)

/-- **After the GOT loads** (50): to the generation load (51), R13 `0`; every other register, the frame kept. -/
theorem sGot_run' {u : MachineState} (hu : HAt k fsp p 50 u) :
    Eventually (HAcc fsp) (fun st ↦ HAt k fsp p 51 st ∧ reg st.data .r13 = 0#64 ∧
      (∀ r, r ≠ .rsp → r ≠ .r13 → reg st.data r = reg u.data r) ∧ st.data.df = u.data.df ∧
      FrKept fsp 0 128 u.data st.data) u :=
  hwalk (ret := 0) hp sGot hnw hu ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_hat hnw hu hs rfl rfl hq, (hs.regs .r13 _ rfl).trans rfl,
      fun r h1 h2 ↦ hs.regs r (.reg r) (by cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2),
      hs.df, leaf_bytes_kept hs (by omega) (by decide)⟩, trivial⟩

end

end

end ProverAsm.Threads.Start
