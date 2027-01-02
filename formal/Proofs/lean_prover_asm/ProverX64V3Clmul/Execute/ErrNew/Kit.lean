module

public import ProverX64V3Clmul.Execute.ErrNew.Frame
public import ProverAsm.Runtime.X64.Reserve
public import ProverX64V3Clmul.Execute.FormatFn

/-!
# `ExecError::new`'s kit (x86-64)

What the steps of `ExecError::new`'s proof share (`Front.lean`, `Calls.lean`):

- the facts of the cuts (`LoopP`, `NameP`, `MalP`, `MalRetP`, `McpP`, `StrP`), the run's end
  (`Done`) and a cut's continuation (`Reach`);
- the program's sites as the code reads them (`sites_parts`, `fns_parts`, `entry_facts`,
  `NameOk.facts`);
- the bytes the function only reads, the entry's at every cut (`ro_eq`, `mk_ro`) and loaded
  (`load_of`);
- what the function writes, its stack and `out` (`mine_ok`, `RtAt.step`, `StrP.step`);
- a callee's stack (`callee_rtpre`, `scratch_out`), its arguments in the frame (`frame_readOk`),
  its blocks (`handed_up`);
- `out`, the tail's new region (`fresh_out`).
-/

namespace ProverX64V3Clmul.Execute.ErrNew

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Execute.SegWalk
open ProverX64V3Clmul.Execute (unknownFnLabel lineTemplateLabel errConsts errConstRegions ErrBytesAt)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub toNat_off cZero cZero_spec
  word_of_bytes add_ofNat_sub)
open ProverAsm.Runtime.X64.Reserve (ult_eq beq_eq load_wordAt)
open ProverX64V3Clmul.Hints (HandedAll)

public section
/-! ## The facts of the cuts -/

section
variable [Host]

/-- `fn_ranges`' pointer and length in the program at RSI. -/
@[expose] def Fns (m0 : MachineData) (fp fl : Nat) : Prop :=
  WordAt m0.dmem (reg m0 .rsi + 32#64) 8 fp ∧ WordAt m0.dmem (reg m0 .rsi + 40#64) 8 fl

/-- **A site's name** `(a, len)`: `<unknown fn>`, or the name of function `i` of the program. -/
@[expose] def NameOk (m0 : MachineData) (a len : BitVec 64) : Prop :=
  (a = addrOf unknownFnLabel ∧ len = 12#64) ∨ ∃ fp fl i sp sl : Nat, Fns m0 fp fl ∧ i < fl ∧
    WordAt m0.dmem (BitVec.ofNat 64 (fp + 32 * i + 8)) 8 sp ∧
    WordAt m0.dmem (BitVec.ofNat 64 (fp + 32 * i + 16)) 8 sl ∧ a = BitVec.ofNat 64 sp ∧
    len = BitVec.ofNat 64 sl

/-- **`fn_at`'s loop**, entry `i` next (ghost 22 its address, ghost 23 the bytes of entries left):
before any call. -/
@[expose] def LoopP (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  P0 rt σ0 m0 g d ∧ ∃ fp fl i : Nat, Fns m0 fp fl ∧ i < fl ∧ g 22 = BitVec.ofNat 64 (fp + 32 * i) ∧
    (g 23).toNat = 32 * (fl - i)

/-- **The line's `u32`** (ghost 21), a word the function reads: before any call. -/
@[expose] def LineP (E : RunCfg) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  P0 rt σ0 m0 g d ∧ ∀ j < 4, RoByte E σ0 S m0 (g 21 + BitVec.ofNat 64 j)

/-- **The name found** (ghosts 24, 25), before any call. -/
@[expose] def NameP (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  P0 rt σ0 m0 g d ∧ NameOk m0 (g 24) (g 25)

/-- **A `String`'s capacity and pointer** owning `eb`: below `2^63`, `eb` empty for capacity `0`,
else its block. -/
@[expose] def StrOk (cap ptr : BitVec 64) (eb : List Region) : Prop :=
  cap.toNat < 2 ^ 63 ∧ ((cap = 0 ∧ eb = []) ∨ (cap ≠ 0 ∧ eb = [(ptr, cap.toNat)]))

/-- **The site's `String`** (capacity `g ic`, pointer `g ip`), its block `eb` handed out and live:
the runtime at some `σ1`. -/
@[expose] def StrP (rt : Runtime) (σ0 : RtState) (S : Nat) (m0 : MachineData) (ic ip : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ ∃ σ1 eb, RtAt rt σ0 m0 σ1 d ∧ StrOk (g ic) (g ip) eb ∧ LiveSwap σ0 σ1 [] eb ∧
    HandedAll S σ0 σ1 m0 d eb

end

/-! ## Ghosts and regions -/

/-- A ghost `σ` does not give. -/
theorem sv_of_lookup {σ : List (Nat × Sym)} {j : Nat} (h : σ.lookup j = none) :
    sv σ j = .var j := by
  simp [sv, h]

/-- `σ` gives no ghost below `18`. -/
theorem lookup_low {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, 18 ≤ q.1) {j : Nat} (hj : j < 18) :
    σ.lookup j = none := by
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    have hq := hσ q List.mem_cons_self
    rw [List.lookup_cons, show (j == q.1) = false from by simp; omega]
    exact ih fun q' h ↦ hσ q' (List.mem_cons_of_mem _ h)

section
variable [Host] {E : RunCfg} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **The ghosts after an edge** keep the entry's: `σ` gives none below `18`. -/
theorem fixed_gOf {g : Nat → BitVec 64} {env : Env} (hv : env.vars = g) (hf : Fixed m0 fsz g)
    {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, 18 ≤ q.1) : Fixed m0 fsz (gOf σ env) :=
  hf.of_low fun j hj ↦ by
    show (sv σ j).eval env = g j
    rw [sv_of_lookup (lookup_low hσ hj), ← hv]
    rfl

/-- **The regions of a cut inside the function**, from the entry's ghosts and the slots'. -/
theorem mk_regions_of {g : Nat → BitVec 64} (hf : Fixed m0 fsz g) (h18 : g 18 = gotAddr "malloc")
    (h19 : g 19 = gotAddr "memcpy") {i : Nat} {more : List (Nat × Nat)} {regs : List (Reg64 × Sym)}
    {words : List Write} {al : List (Sym × Nat × Int)} {ret : Nat} {ro : List Nat} {r14 : Sym} :
    (mk i more regs words al ret ro r14).regions g = frameRs m0 ++ more.map fun q ↦ (g q.1, q.2) := by
  show [(g 17, 152), (g 2, 72), (g 18, 8), (g 19, 8)] ++ more.map _ = _
  rw [hf.base_eq, show g 2 = reg m0 .rcx from hf.regs .rcx, h18, h19]
  rfl

/-! ## The program's sites -/

/-- **The program's sites' facts**, as the code reads them: the header's words and bytes, the
functions' entries, the lines. -/
theorem sites_parts (hpre : Pre E rt S σ0 m0) :
    ∃ fp fl lp ll : Nat, Fns m0 fp fl ∧ WordAt m0.dmem (reg m0 .rsi + 56#64) 8 lp ∧
      WordAt m0.dmem (reg m0 .rsi + 64#64) 8 ll ∧ NoWrap (reg m0 .rsi + 32#64) 40 ∧
      (∀ j < 40, RoByte E σ0 S m0 (reg m0 .rsi + 32#64 + BitVec.ofNat 64 j)) ∧
      Mapped m0.dmem (BitVec.ofNat 64 fp) (32 * fl) ∧ NoWrap (BitVec.ofNat 64 fp) (32 * fl) ∧
      (∀ j < 32 * fl, RoByte E σ0 S m0 (BitVec.ofNat 64 fp + BitVec.ofNat 64 j)) ∧
      Mapped m0.dmem (BitVec.ofNat 64 lp) (4 * ll) ∧ NoWrap (BitVec.ofNat 64 lp) (4 * ll) ∧
      (∀ j < 4 * ll, RoByte E σ0 S m0 (BitVec.ofNat 64 lp + BitVec.ofNat 64 j)) ∧
      ∀ i < fl, ∃ sp sl : Nat, WordAt m0.dmem (BitVec.ofNat 64 (fp + 32 * i + 8)) 8 sp ∧
        WordAt m0.dmem (BitVec.ofNat 64 (fp + 32 * i + 16)) 8 sl ∧ sl < 2 ^ 63 ∧
        NoWrap (BitVec.ofNat 64 sp) sl ∧
        ∀ j < sl, RoByte E σ0 S m0 (BitVec.ofNat 64 sp + BitVec.ofNat 64 j) := by
  have hs := hpre.pre.2.2.2.2.2.2.2.1
  obtain ⟨fp, fl, lp, ll, hfp, hfl, hlp, hll, -, hnh, hmf, hnf, hml, hnl, hn⟩ := hs
  have hro : ∀ {q}, sitesFoot m0.dmem (reg m0 .rsi) q → RoByte E σ0 S m0 q := sites_ro hpre
  have foot : ∀ {q}, ((∃ j < 32 * fl, q = BitVec.ofNat 64 fp + BitVec.ofNat 64 j) ∨
      (∃ j < 4 * ll, q = BitVec.ofNat 64 lp + BitVec.ofNat 64 j) ∨
      ∃ i < fl, (∃ j < 8, q = BitVec.ofNat 64 (fp + 32 * i + 8) + BitVec.ofNat 64 j) ∨
        (∃ j < 8, q = BitVec.ofNat 64 (fp + 32 * i + 16) + BitVec.ofNat 64 j) ∨
        ∃ sp sl : Nat, WordAt m0.dmem (BitVec.ofNat 64 (fp + 32 * i + 8)) 8 sp ∧
          WordAt m0.dmem (BitVec.ofNat 64 (fp + 32 * i + 16)) 8 sl ∧
          ∃ j < sl, q = BitVec.ofNat 64 sp + BitVec.ofNat 64 j) → RoByte E σ0 S m0 q :=
    fun h ↦ hro (.inr ⟨fp, fl, lp, ll, hfp, hfl, hlp, hll, h⟩)
  refine ⟨fp, fl, lp, ll, ⟨hfp, hfl⟩, hlp, hll, hnh, fun j hj ↦ hro (.inl ⟨j, hj, rfl⟩), hmf, hnf,
    fun j hj ↦ foot (.inl ⟨j, hj, rfl⟩), hml, hnl, fun j hj ↦ foot (.inr (.inl ⟨j, hj, rfl⟩)),
    fun i hi ↦ ?_⟩
  obtain ⟨sp, sl, hsp, hsl, hlt, -, hnw⟩ := hn i hi
  exact ⟨sp, sl, hsp, hsl, hlt, hnw,
    fun j hj ↦ foot (.inr (.inr ⟨i, hi, .inr (.inr ⟨sp, sl, hsp, hsl, j, hj, rfl⟩)⟩))⟩

/-- **A name's bytes**: below `2^63` of them, not wrapping, each read only. -/
theorem NameOk.facts (hpre : Pre E rt S σ0 m0) {a len : BitVec 64} (h : NameOk m0 a len) :
    len.toNat < 2 ^ 63 ∧ NoWrap a len.toNat ∧
      ∀ j < len.toNat, RoByte E σ0 S m0 (a + BitVec.ofNat 64 j) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨fp, fl, i, sp, sl, hfns, hi, hsp, hsl, rfl, rfl⟩
  · have hc := hpre.pre.2.2.2.2.2.2.2.2.2
    have hu : (addrOf unknownFnLabel, 12) ∈ errConstRegions := by
      simp [errConstRegions, errConsts]
    have hb := hc.1 _ (List.mem_cons_self (a := (unknownFnLabel, _)))
    have hca := hc.2 _ hu
    refine ⟨by decide, hca.1, fun j hj ↦ ConstArea.roByte (fun i hi ↦ ?_) hca hpre.pre.1.1
      (fun d q hq ↦ hpre.acc.consts d q ⟨_, hu, hq⟩) hj⟩
    have := hb i (by simpa using hi)
    rw [this]
    rfl
  · obtain ⟨fp', fl', lp, ll, ⟨hfp, hfl⟩, -, -, -, -, -, -, -, -, -, -, hn⟩ := sites_parts hpre
    obtain rfl := LoopEnv.wordAt_unique hfns.1 hfp
    obtain rfl := LoopEnv.wordAt_unique hfns.2 hfl
    obtain ⟨sp', sl', hsp', hsl', hlt, hnw, hro⟩ := hn i hi
    obtain rfl := LoopEnv.wordAt_unique hsp hsp'
    obtain rfl := LoopEnv.wordAt_unique hsl hsl'
    have hsl64 : (BitVec.ofNat 64 sl).toNat = sl := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [hsl64]
    exact ⟨hlt, hnw, hro⟩

/-- **A name is short**, if the run needs it: its bytes are among the sites'. -/
theorem NameOk.short (hpre : Pre E rt S σ0 m0) {a len : BitVec 64} (h : NameOk m0 a len) : AnyStop E ∨ len.toNat < 2 ^ 59 := by
  refine hpre.acc.short.imp_right fun hs ↦ ?_
  rcases h with ⟨-, rfl⟩ | ⟨fp, fl, i, sp, sl, hfns, hi, hsp, hsl, rfl, rfl⟩
  · decide
  · obtain ⟨fp', fl', lp, ll, hfp, hfl, hlp, hll, -, -, -, -, -, -, hn⟩ := hpre.pre.2.2.2.2.2.2.2.1
    obtain rfl := LoopEnv.wordAt_unique hfns.1 hfp
    obtain rfl := LoopEnv.wordAt_unique hfns.2 hfl
    obtain ⟨sp', sl', hsp', hsl', hlt, -, hnw⟩ := hn i hi
    obtain rfl := LoopEnv.wordAt_unique hsp hsp'
    obtain rfl := LoopEnv.wordAt_unique hsl hsl'
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hs _ _ hnw fun j hj ↦ .inr ⟨fp, fl, lp, ll, hfp, hfl, hlp, hll, .inr (.inr ⟨i, hi, .inr (.inr ⟨sp, sl, hsp, hsl, j, hj, rfl⟩)⟩)⟩

omit [Host] in
/-- `x + 32 - 32`. -/
theorem add_32_sub (x : BitVec 64) : x + 32#64 + BitVec.ofInt 64 (-32) = x := by
  rw [BitVec.add_assoc, show 32#64 + BitVec.ofInt 64 (-32) = 0#64 by decide, BitVec.add_zero]

/-- `pc` as the code reads it: EDX zero-extended. -/
theorem pcS_eval {env : Env} : (pcS.eval env).toNat = (env.vars 3).toNat % 2 ^ 32 := by
  show (UnOp.apply .trunc .W32 (env.vars 3)).toNat = _
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth]
  have := (env.vars 3).isLt
  omega

/-- **`len ≤ pc`**, as the header's test computes it. -/
theorem ule_eval {env : Env} {a b : Sym} :
    (SBool.or (.cmp .ult .W64 a b) (.cmp .eq .W64 a b)).eval env =
      decide ((a.eval env).toNat ≤ (b.eval env).toNat) := by
  show (CmpOp.apply .ult .W64 (a.eval env) (b.eval env) ||
    CmpOp.apply .eq .W64 (a.eval env) (b.eval env)) = _
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, ult_eq, beq_eq]
  by_cases h1 : (a.eval env).toNat < (b.eval env).toNat <;>
    by_cases h2 : (a.eval env).toNat = (b.eval env).toNat <;> simp [h1, h2] <;> omega

/-- **`x - 32 = 0`**, the loops' end test, of a value of at least `32`. -/
theorem sub32_eval {env : Env} {x : Sym} :
    (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551584) x) (.lit 0)).eval env =
      decide ((x.eval env).toNat = 32) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584)
    (x.eval env)) (BitVec.ofNat 64 0) = _
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, beq_eq,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  have := (x.eval env).isLt
  by_cases h : (x.eval env).toNat = 32 <;> simp [h]
  omega

end
section
variable [Host]

/-- **The name's new block** (ghost 26, the name's `g 25` bytes), handed out and live: the
runtime at some `σ1`. -/
@[expose] def BlockP (rt : Runtime) (σ0 : RtState) (S : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ σ1, RtAt rt σ0 m0 σ1 d ∧ g 26 ≠ 0 ∧ Handed S σ0 σ1 (fun _ ↦ False) m0 d (g 26) (g 25).toNat ∧
    LiveSwap σ0 σ1 [] [(g 26, (g 25).toNat)]

/-- **Before `malloc`**: the name found, not empty, before any call. -/
@[expose] def MalP (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  NameP rt σ0 m0 g d ∧ g 25 ≠ 0

/-- **After `malloc`**: its result (ghost 26) null, or the name's new block. -/
@[expose] def MalRetP (rt : Runtime) (σ0 : RtState) (S : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ NameOk m0 (g 24) (g 25) ∧ g 25 ≠ 0 ∧ (g 26 = 0 ∧ Host.refuses ∨ BlockP rt σ0 S m0 g d)

/-- **Before `memcpy`**: the name and its new block. -/
@[expose] def McpP (rt : Runtime) (σ0 : RtState) (S : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ NameOk m0 (g 24) (g 25) ∧ g 25 ≠ 0 ∧ BlockP rt σ0 S m0 g d

end

section
variable [Host]

/-- **The run's end**, `ExecErrorNewSpec`'s: the return with `ErrNewPost`, or a stop in `Stp`. -/
@[expose] def Done (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (st : MachineState) :
    Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    ErrNewPost rt S σ0 (fun i ↦ m0.dmem.get? (reg m0 .rcx + BitVec.ofNat 64 i)) m0 st.data) ∨
    Stp st

/-- **`format_inner` on the site's template under the run `E`** (`SiteFormatSpec`), its stops in `Stp`; `SiteIn`: the bytes of the run that it takes
beside its stack. -/
@[expose] def SiteFormatFn (Stp : MachineState → Prop) (E : RunCfg) (rt : Runtime) (S : Nat) (σ : RtState) : Prop :=
  E.FnOr Stp S (Kraken.label! formatInnerLabel) (fun m ↦ SiteFormatPre rt S σ m ∧ SiteIn E S σ m) (SiteFormatPost rt S σ)

/-- **Cut `c` with facts `P` reaches the end.** -/
@[expose] def Reach (Stp : MachineState → Prop) (E : RunCfg) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (k : Nat) (c : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) : Prop :=
  ∀ g st, At2 k m0 fsz (Out σ0 S m0) NoH c P g st (rtRel σ0.own) →
    Eventually (E.tr) (Done Stp rt S σ0 m0) st

end

/-! ## Values -/

section
variable [Host]

/-- A ghost an edge's `σ` does not give keeps its value. -/
theorem gOf_keep {σ : List (Nat × Sym)} {env : Env} {j : Nat} (h : σ.lookup j = none) :
    gOf σ env j = env.vars j := by
  show (sv σ j).eval env = _
  rw [sv_of_lookup h]
  rfl

omit [Host] in
theorem ofNat_toNat' (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [Host] in
theorem addr_sub (b a : BitVec 64) : a = b + BitVec.ofNat 64 (a - b).toNat := by
  rw [ofNat_toNat', BitVec.add_comm, BitVec.sub_add_cancel]

omit [Host] in
theorem lt8 (x : BitVec 64) : x.toNat < 256 ^ 8 := x.isLt

omit [Host] in
theorem not_unm {m0 : MachineData} {a : BitVec 64} (h : (m0.dmem.get? a).isSome) : ¬Unm m0 a :=
  fun hu ↦ by
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at h
    cases h

omit [Host] in
/-- The word 8 bytes hold, as `word` reads it. -/
theorem word_of_wordAt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) :
    word d a = BitVec.ofNat 64 v :=
  word_of_bytes fun i hi ↦ by
    rw [ProverX64V3Clmul.Hints.get?_of_wordAt h hi, ProverX64V3Clmul.Hints.byteOf_eq',
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show v < 2 ^ 64 from LoopEnv.lt_of_wordAt h)]

/-- **A word a leaf wrote**, `n ≤ 8` bytes of `v` at `o` in region `r`. -/
theorem wordAt_wr {env : Env} {S' : SState} {d : MachineData} (hm : Match env S' d) {r o n : Nat}
    {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) (hle : o + n ≤ sz) {v : Sym}
    (hw : ∀ i < n, findWrite r (o + i) S'.mem = some (v, i)) (hlt : (v.eval env).toNat < 256 ^ n) :
    WordAt d.dmem (b + BitVec.ofNat 64 o) n (v.eval env).toNat :=
  wordAt_of_digits hlt fun i hi ↦ by
    have := hm.bytesAt_write hb hle hw i (by simpa using hi)
    simp only [List.getElem_map, List.getElem_range] at this
    rw [this]
    unfold Sym.byteOf
    rw [Nat.pow_mul]

omit [Host] in
/-- **A load** of 8 bytes at `o` of region `r`, whose bytes are the entry's. -/
theorem load_of {m0 : MachineData} {env : Env} {r : Nat} {b : BitVec 64} {n : Nat}
    (hb : env.base r = b)
    (he : ∀ j < n, env.mem0.get? (b + BitVec.ofNat 64 j) = m0.dmem.get? (b + BitVec.ofNat 64 j))
    {o v : Nat} (ho : o + 8 ≤ n) (hw : WordAt m0.dmem (b + BitVec.ofNat 64 o) 8 v) :
    env.load r o 8 = BitVec.ofNat 64 v := by
  subst hb
  refine load_wordAt (hw.of_agree fun i hi ↦ ?_)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact he (o + i) (by omega)

/-- **The line's address**, `lines + 4 pc`. -/
theorem lineA_eval {env : Env} {lp : Nat} (hl : env.load 4 24 8 = BitVec.ofNat 64 lp) :
    lineA.eval env = BitVec.ofNat 64 lp + BitVec.ofNat 64 (4 * ((env.vars 3).toNat % 2 ^ 32)) := by
  show BinOp.apply .add .W64 (env.load 4 24 8)
    (BinOp.apply .mul .W64 (UnOp.apply .trunc .W32 (env.vars 3)) (BitVec.ofNat 64 4)) = _
  rw [hl]
  simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  omega

/-- `len ≤ pc`, from a leaf's condition. -/
theorem ule_of {env : Env} {a b : Sym} {c : Bool}
    (h : (SBool.or (.cmp .ult .W64 a b) (.cmp .eq .W64 a b)).eval env = c) :
    c = decide ((a.eval env).toNat ≤ (b.eval env).toNat) := by
  rw [← h]
  exact ule_eval

/-- The loops' end test, from a leaf's condition. -/
theorem sub32_of {env : Env} {x : Sym} {c : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551584) x) (.lit 0)).eval env = c) :
    c = decide ((x.eval env).toNat = 32) := by
  rw [← h]
  exact sub32_eval

/-- **`x - 32`**, the loops' bytes left after an entry, of at least `32`. -/
theorem addm32_toNat {env : Env} {x : Sym} (h : 32 ≤ (x.eval env).toNat) :
    ((Sym.bin .add .W64 (.lit 18446744073709551584) x).eval env).toNat = (x.eval env).toNat - 32 := by
  show (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (x.eval env)).toNat = _
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  have := (x.eval env).isLt
  omega

omit [Host] in
theorem shiftCount5 : shiftCount .W64 (BitVec.ofNat 64 5) = 5 := by decide

/-- **`x << 5`**, the functions' bytes, `32 fl`. -/
theorem shl5_toNat {env : Env} {x : Sym} (h : 32 * (x.eval env).toNat < 2 ^ 64) :
    ((Sym.bin .shl .W64 x (.lit 5)).eval env).toNat = 32 * (x.eval env).toNat := by
  show (BinOp.apply .shl .W64 (x.eval env) (BitVec.ofNat 64 5)).toNat = _
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, shiftCount5,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

end

/-! ## The function's bytes -/

section
variable [Host] {E : RunCfg} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **What the function writes**, its stack (the frame, the return address) and `out`: data memory
at the entry, none of the runtime's, none of its GOT slots. -/
theorem mine_ok (hpre : Pre E rt S σ0 m0) {a : BitVec 64}
    (h : scratchRet m0 S a ∨ InRange (reg m0 .rdi) errBytes a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧
      ∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ a := by
  rcases h with h | h
  · refine ⟨?_, hpre.pre.1.2.2.2.1 a h, fun l hl i hi he ↦ hpre.pre.1.2.2.2.2.2 l hl i hi (he ▸ h)⟩
    rw [addr_sub (rspOf m0 - BitVec.ofNat 64 S) a]
    exact hpre.pre.1.1.2.2 _ h
  · obtain ⟨hmo, -, hno, hga, -⟩ := hpre.pre.2.2.2.1
    refine ⟨?_, hno a ⟨_, List.mem_singleton_self _, h⟩, fun l hl i hi he ↦ hga l hl i hi (he ▸ h)⟩
    rw [addr_sub (reg m0 .rdi) a]
    exact hmo _ h

/-- The function's writes, the runtime at `σ1`: none of its memory, none of its GOT slots. -/
theorem mine_rt (hpre : Pre E rt S σ0 m0) {σ1 : RtState} {d : MachineData}
    (hrt : RtAt rt σ0 m0 σ1 d) {a : BitVec 64}
    (h : scratchRet m0 S a ∨ InRange (reg m0 .rdi) errBytes a) :
    ¬σ1.own a ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ a := by
  obtain ⟨hm, hno, hg⟩ := mine_ok hpre h
  exact ⟨fun ho ↦ (hrt.2.2.2.1 a ho).elim hno (not_unm hm), hg⟩

/-- **`RtAt` across writes** that the runtime does not own, to none of its GOT slots, each to a
byte of data memory at the entry or before the write. -/
theorem RtAt.step {σ1 : RtState} {d d' : MachineData} (hrt : RtAt rt σ0 m0 σ1 d)
    {W : BitVec 64 → Prop} (hso : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem)
    (hW : ∀ a, W a → ¬σ1.own a ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ a)
    (hM : ∀ a, W a → (m0.dmem.get? a).isSome ∨ (d.dmem.get? a).isSome) :
    RtAt rt σ0 m0 σ1 d' :=
  ⟨rt.inv_frame σ1 _ _ hrt.1 fun a ha ↦ hso a fun hw ↦ (hW a hw).1 ha,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 hk,
    RtTail.frame hrt.2.2.1 hso fun l hl i hi hw ↦
      (hW _ hw).2 l hl i hi rfl,
    hrt.2.2.2.1, holeKept_step hrt.2.2.2.2 hso hM⟩

omit [Host] in
theorem handed_kept {S : Nat} {σ σ' : RtState} {G : BitVec 64 → Prop} {m d d' : MachineData}
    {b : BitVec 64} {n : Nat} (hk : Kept d.dmem d'.dmem) (h : Handed S σ σ' G m d b n) :
    Handed S σ σ' G m d' b n :=
  ⟨fun i hi ↦ hk _ (h.1 i hi), h.2.1, h.2.2⟩

/-- **A block a callee handed out** is one handed out to the function. -/
theorem handed_up (hpre : Pre E rt S σ0 m0) {S' : Nat} {σ' : RtState} {d1 d2 : MachineData}
    (hk : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) {b : BitVec 64} {n : Nat}
    (h : Handed S' σ0 σ' (fun _ ↦ False) d1 d2 b n) :
    Handed S σ0 σ' (fun _ ↦ False) m0 d2 b n := by
  refine ⟨h.1, h.2.1, fun i hi ↦ ?_⟩
  obtain ⟨h1, h2, -⟩ := h.2.2 i hi
  have h1' : σ0.own (b + BitVec.ofNat 64 i) ∨ (m0.dmem.get? (b + BitVec.ofNat 64 i)).isNone ∨
      False := h1.elim .inl fun h ↦ h.elim (fun h ↦ (hk.isNoneRt h).imp_right .inl) fun h ↦ h.elim
  refine ⟨h1', h2, fun hs ↦ ?_⟩
  obtain ⟨hm, hno, -⟩ := mine_ok hpre (.inl hs)
  rcases h1' with h | h | h
  · exact hno h
  · exact not_unm hm h
  · exact h

/-- **The site's `String` across writes** to the function's stack and `out`. -/
theorem StrP.step (hpre : Pre E rt S σ0 m0) {ic ip ic' ip' : Nat} {g g' : Nat → BitVec 64}
    {d d' : MachineData} (hP : StrP rt σ0 S m0 ic ip g d) {W : BitVec 64 → Prop}
    (hso : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem)
    (hW : ∀ a, W a → scratchRet m0 S a ∨ InRange (reg m0 .rdi) errBytes a) (hdf : d'.df = d.df)
    (h1 : g' ic' = g ic) (h2 : g' ip' = g ip) : StrP rt σ0 S m0 ic' ip' g' d' := by
  obtain ⟨hd, σ1, eb, hrt, hok, hls, hha⟩ := hP
  exact ⟨hdf.trans hd, σ1, eb, hrt.step hso hk (fun a h ↦ mine_rt hpre hrt (hW a h))
      fun a h ↦ .inl (mine_ok hpre (hW a h)).1,
    by rw [h1, h2]; exact hok, hls, fun b hb ↦ handed_kept hk (hha b hb)⟩

/-- **The name's block across writes** to the function's stack. -/
theorem BlockP.step (hpre : Pre E rt S σ0 m0) {g g' : Nat → BitVec 64} {d d' : MachineData}
    (hP : BlockP rt σ0 S m0 g d) {W : BitVec 64 → Prop} (hso : SameOutside d.dmem d'.dmem W)
    (hk : Kept d.dmem d'.dmem) (hW : ∀ a, W a → scratchRet m0 S a) (h25 : g' 25 = g 25)
    (h26 : g' 26 = g 26) : BlockP rt σ0 S m0 g' d' := by
  obtain ⟨σ1, hrt, hne, hh, hls⟩ := hP
  refine ⟨σ1, hrt.step hso hk (fun a h ↦ mine_rt hpre hrt (.inl (hW a h)))
    fun a h ↦ .inl (mine_ok hpre (.inl (hW a h))).1, ?_⟩
  rw [h25, h26]
  exact ⟨hne, handed_kept hk hh, hls⟩

/-- A frame range's writes (`InLim`, region 0, up to `144` bytes): the function's scratch stack. -/
theorem inLim_scratch (hpre : Pre E rt S σ0 m0) (hS : 144 ≤ S) {env : Env}
    (h0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 144, 152))
    {lim : List (Nat × Nat × Nat)} (hl : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 144) {a : BitVec 64}
    (ha : InLim env lim a) : scratch m0 S a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  obtain ⟨hq0, hq1⟩ := hl q hq
  rw [hq0, h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hst := hpre.pre.1.1
  have hS0 := hst.1
  have hS1 := hst.2.1
  have hb0 := frameBase_toNat hst hS
  unfold scratch
  rw [X64.FinishGrow.inRange_nat (by unfold NoWrap; rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- **Bytes `[o, o + n)` of the frame**, by their addresses. -/
theorem frame_range (hpre : Pre E rt S σ0 m0) (hS : 144 ≤ S) {o n : Nat} (h : o + n ≤ 152)
    (ho : o < 152) {p : BitVec 64} :
    InRange (rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 o) n p ↔
      (rspOf m0).toNat - 144 + o ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - 144 + o + n := by
  have hst := hpre.pre.1.1
  have h1 := hst.1
  have h2 := hst.2.1
  have hb := frameBase_toNat hst hS
  have ht : (rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 o).toNat =
      (rspOf m0).toNat - 144 + o := by
    rw [toNat_add_ofNat _ _ (by omega), hb]
  rw [X64.FinishGrow.inRange_nat (by unfold NoWrap; rw [ht]; omega), ht]

/-! ## The sites -/

/-- **The functions' entries**, from `Fns`: not wrapping, read only; each entry's name. -/
theorem fns_parts (hpre : Pre E rt S σ0 m0) {fp fl : Nat} (hf : Fns m0 fp fl) :
    fp < 2 ^ 64 ∧ NoWrap (BitVec.ofNat 64 fp) (32 * fl) ∧
      (∀ j < 32 * fl, RoByte E σ0 S m0 (BitVec.ofNat 64 fp + BitVec.ofNat 64 j)) ∧
      ∀ i < fl, ∃ sp sl : Nat, WordAt m0.dmem (BitVec.ofNat 64 (fp + 32 * i + 8)) 8 sp ∧
        WordAt m0.dmem (BitVec.ofNat 64 (fp + 32 * i + 16)) 8 sl := by
  obtain ⟨fp', fl', lp, ll, ⟨hfp, hfl⟩, -, -, -, -, -, hnf, hrf, -, -, -, hn⟩ := sites_parts hpre
  obtain rfl := LoopEnv.wordAt_unique hf.1 hfp
  obtain rfl := LoopEnv.wordAt_unique hf.2 hfl
  refine ⟨LoopEnv.lt_of_wordAt hf.1, hnf, hrf, fun i hi ↦ ?_⟩
  obtain ⟨sp, sl, hsp, hsl, -⟩ := hn i hi
  exact ⟨sp, sl, hsp, hsl⟩

/-- **The functions' bytes are fewer than `2^64`**: they are read only, and the stack is not. -/
theorem fns_lt (hpre : Pre E rt S σ0 m0) {fp n : Nat}
    (hro : ∀ j < n, RoByte E σ0 S m0 (BitVec.ofNat 64 fp + BitVec.ofNat 64 j)) : n < 2 ^ 64 := by
  refine Classical.byContradiction fun h ↦ ?_
  have hst := hpre.pre.1.1
  have := hro (rspOf m0 - BitVec.ofNat 64 fp).toNat
    (by have := (rspOf m0 - BitVec.ofNat 64 fp).isLt; omega)
  rw [← addr_sub (BitVec.ofNat 64 fp) (rspOf m0)] at this
  have h1 := hst.1
  exact this.2.2.1 ((scratchRet_iff hst).mpr ⟨by omega, by omega⟩)

/-- **Entry `i` of the functions**: 32 bytes at `fp + 32 i`, not wrapping, read only. -/
theorem entry_facts (hpre : Pre E rt S σ0 m0) {fp fl i : Nat} (hf : Fns m0 fp fl)
    (hi : i < fl) :
    NoWrap (BitVec.ofNat 64 (fp + 32 * i)) 32 ∧
      ∀ j < 32, RoByte E σ0 S m0 (BitVec.ofNat 64 (fp + 32 * i) + BitVec.ofNat 64 j) := by
  obtain ⟨hlt, hnw, hro, -⟩ := fns_parts hpre hf
  unfold NoWrap at hnw
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hnw
  refine ⟨?_, fun j hj ↦ ?_⟩
  · unfold NoWrap
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [← BitVec.ofNat_add, Nat.add_assoc, BitVec.ofNat_add]
    exact hro (32 * i + j) (by omega)

end

section
variable [Host] {E : RunCfg} {Stp : MachineState → Prop} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData} {k : Nat}

/-- A read byte is data memory at every cut. -/
theorem RoByte.mapped {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {S' : SState} {d : MachineData} {a : BitVec 64}
    (hA : At2 k m0 fsz (Out σ0 S m0) NoH c P g st (rtRel σ0.own)) (hm : Match (c.envAt k g st.data) S' d)
    (ha : RoByte E σ0 S m0 a) : (d.dmem.get? a).isSome :=
  hm.kept_ro hA.wf _ (hA.kept.getRt ha.2.1 ha.1)

/-! ## Cuts inside the function -/

/-- A cut inside the function: its frame is region 0. -/
theorem mk_h0 {O : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {i : Nat} {more : List (Nat × Nat)} {regs : List (Reg64 × Sym)} {words : List Write}
    {al : List (Sym × Nat × Int)} {ret : Nat} {ro : List Nat} {r14 : Sym}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 fsz O H (mk i more regs words al ret ro r14) P g st rel) :
    ((mk i more regs words al ret ro r14).regions g)[0]? =
      some (rspOf m0 - BitVec.ofNat 64 144, 152) := by
  rw [mk_regions hA]
  rfl

omit [Host] in
/-- A cut inside the function: its dirty bytes are the frame's first `144`. -/
theorem mk_dirty {i : Nat} {more : List (Nat × Nat)} {regs : List (Reg64 × Sym)}
    {words : List Write} {al : List (Sym × Nat × Int)} {ret : Nat} {ro : List Nat} {r14 : Sym} :
    ∀ q ∈ (mk i more regs words al ret ro r14).dirty, q.1 = 0 ∧ q.2.2 ≤ 144 := by
  intro q hq
  simp only [mk, List.mem_singleton] at hq
  subst hq
  exact ⟨rfl, by decide⟩

/-- A read byte after a walk's writes into the frame. -/
theorem ro_same (hpre : Pre E rt S σ0 m0) (hS : 144 ≤ S) {env : Env}
    (h0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 144, 152))
    {lim : List (Nat × Nat × Nat)} (hl : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 152) {d d' : DataMem}
    (hso : SameOutside d d' (InLim env lim)) {a : BitVec 64} (ha : RoByte E σ0 S m0 a) :
    d'.get? a = d.get? a :=
  hso a fun h ↦ ha.2.2.1 (inLim_frame hpre hS h0 hl h)

/-- **A read byte at a cut** is the entry's. -/
theorem ro_eq (hpre : Pre E rt S σ0 m0) (hS : 144 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S m0) NoH c P g st (rtRel σ0.own))
    (h0 : (c.regions g)[0]? = some (rspOf m0 - BitVec.ofNat 64 144, 152))
    (hd : ∀ q ∈ c.dirty, q.1 = 0 ∧ q.2.2 ≤ 144) {a : BitVec 64} (ha : RoByte E σ0 S m0 a) :
    st.data.dmem.get? a = m0.dmem.get? a :=
  hA.frame a fun h ↦ by
    rcases h with h | h | h | h
    · exact ha.2.2.1 (inLim_frame hpre hS h0 (fun q hq ↦ ⟨(hd q hq).1, by have := (hd q hq).2; omega⟩) h)
    · exact h
    · exact ha.not_out h
    · exact not_unm ha.1 h

/-- **A read byte at a cut inside the function** is the entry's. -/
theorem mk_ro (hpre : Pre E rt S σ0 m0) (hS : 144 ≤ S)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {i : Nat} {more : List (Nat × Nat)} {regs : List (Reg64 × Sym)} {words : List Write}
    {al : List (Sym × Nat × Int)} {ret : Nat} {ro : List Nat} {r14 : Sym}
    (hA : At2 k m0 fsz (Out σ0 S m0) NoH (mk i more regs words al ret ro r14) P g st (rtRel σ0.own))
    {a : BitVec 64} (ha : RoByte E σ0 S m0 a) : st.data.dmem.get? a = m0.dmem.get? a :=
  ro_eq hpre hS hA (mk_h0 hA) mk_dirty ha

/-- **The program's header** at a cut, region 4: its base `RSI + 32`, by the alias
`RSI = base - 32`. -/
theorem hdr_base {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {O : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 fsz O H c P g st rel) (hal : c.S.aliases.lookup (.var 4) = some (4, -32)) :
    (c.envAt k g st.data).base 4 = reg m0 .rsi + 32#64 := by
  have h := hA.m.aliases (.var 4) 4 (-32) hal
  have h4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  change g 4 = _ at h
  rw [← h4, h, BitVec.add_assoc, show BitVec.ofInt 64 (-32) + 32#64 = 0#64 by decide,
    BitVec.add_zero]

/-- The alias `RSI = base - 32` at a cut whose region 4 is the header (ghost 20). -/
theorem alias4 {c : Cut2} {g : Nat → BitVec 64} {d : MachineData} {kk : Nat}
    (hb : (c.regions g)[4]? = some (g 20, 40)) (h4 : g 4 = reg m0 .rsi)
    (h20 : g 20 = reg m0 .rsi + 32#64) :
    (Sym.var 4).eval (c.envAt kk g d) = (c.envAt kk g d).base 4 + BitVec.ofInt 64 (-32) := by
  show g 4 = _
  rw [Env.base_eq (env := c.envAt kk g d) hb, h20, h4, BitVec.add_assoc,
    show 32#64 + BitVec.ofInt 64 (-32) = 0#64 by decide, BitVec.add_zero]

/-- **The regions after an edge** to a cut inside the function, from a cut whose slots' ghosts are
their labels'. -/
theorem edge_regions {c : Cut2} {g : Nat → BitVec 64} {d : MachineData} {kk : Nat}
    (hf : Fixed m0 fsz g) (h18 : g 18 = gotAddr "malloc") (h19 : g 19 = gotAddr "memcpy")
    {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, 18 ≤ q.1) (h18' : σ.lookup 18 = none)
    (h19' : σ.lookup 19 = none) {i : Nat} {more : List (Nat × Nat)} {regs : List (Reg64 × Sym)}
    {words : List Write} {al : List (Sym × Nat × Int)} {ret : Nat} {ro : List Nat} {r14 : Sym} :
    (mk i more regs words al ret ro r14).regions (gOf σ (c.envAt kk g d)) =
      frameRs m0 ++ more.map fun q ↦ (gOf σ (c.envAt kk g d) q.1, q.2) :=
  mk_regions_of (fixed_gOf rfl hf hσ) ((gOf_keep h18').trans h18) ((gOf_keep h19').trans h19)

/-- The regions of a cut inside the function without regions of its own are `frameRs`. -/
theorem frameRs_bytes (hE : E.Ok) (hpre : Pre E rt S σ0 m0) (hS : 144 ≤ S) {env : Env}
    (he : env.regions = frameRs m0) {r : Nat} {b : BitVec 64} {n : Nat}
    (h : env.regions[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧ ¬Out σ0 S m0 (b + BitVec.ofNat 64 i) := by
  rw [he] at h
  exact ((frameRs_facts hE hpre hS).1 _ (List.mem_of_getElem? h)).2 i hi


/-- **A leaf at a cut**, the function's outer memory and no heap: `At2.next` with no bounds and
the frame covered (`covered`). -/
theorem step_to {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {S' : SState}
    (hA : At2 k m0 fsz (Out σ0 S m0) NoH A P g st (rtRel σ0.own)) (hm : Match (A.envAt k g st.data) S' st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {p : Nat}
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B p S' lim = true)
    (hfr : Fresh2 m0 st'.data (Out σ0 S m0) B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : B.bounds = []) (hcov : (A.dirty ++ lim).all (covered σ [] A B) = true)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 fsz (Out σ0 S m0) NoH B P' (gOf σ (A.envAt k g st.data)) st' (rtRel σ0.own) :=
  hA.next hm hpc hok hfr hal (fun q hq ↦ by rw [hbd] at hq; cases hq)
    (fun a h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) hcov (h.elim id False.elim))) hP

/-- **A read byte after a walk** from a cut inside the function, its writes in the frame: the
entry's. -/
theorem mk_ro' (hpre : Pre E rt S σ0 m0) (hS : 144 ≤ S)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {i : Nat} {more : List (Nat × Nat)} {regs : List (Reg64 × Sym)} {words : List Write}
    {al : List (Sym × Nat × Int)} {ret : Nat} {ro : List Nat} {r14 : Sym}
    (hA : At2 k m0 fsz (Out σ0 S m0) NoH (mk i more regs words al ret ro r14) P g st (rtRel σ0.own))
    {S' : SState} {d : MachineData}
    (hm : Match ((mk i more regs words al ret ro r14).envAt k g st.data) S' d)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S' lim = true)
    (hl : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 152) {a : BitVec 64} (ha : RoByte E σ0 S m0 a) :
    d.dmem.get? a = m0.dmem.get? a :=
  (ro_same hpre hS (mk_h0 hA) hl (hm.sameOutside_within hA.wf hw) ha).trans (mk_ro hpre hS hA ha)

/-! ## A callee's stack -/

/-- **A callee's stack**, entered with RSP at the frame's base: its `S'` bytes and return address
are the function's stack. -/
theorem scr_callee (hpre : Pre E rt S σ0 m0) {S' : Nat} (hS : S' + 144 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 144) {a : BitVec 64} (ha : scratchRet d S' a) :
    scratchRet m0 S a := by
  have hS0 := hpre.pre.1.1.1
  have hS1 := hpre.pre.1.1.2.1
  have h144 := rsp_sub (x := rspOf m0) (n := 144) (by omega)
  unfold scratchRet at ha ⊢
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 144 - BitVec.ofNat 64 S').toNat =
      (rspOf m0).toNat - 144 - S' := by rw [rsp_sub (by omega), h144]
  rw [inRange_iff (by omega), h3] at ha
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A callee's stack, by its addresses. -/
theorem scr_callee_iff (hpre : Pre E rt S σ0 m0) {S' : Nat} (hS : S' + 144 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 144) {a : BitVec 64} :
    scratchRet d S' a ↔ (rspOf m0).toNat - 144 - S' ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 136 := by
  have hS0 := hpre.pre.1.1.1
  have hS1 := hpre.pre.1.1.2.1
  have h144 := rsp_sub (x := rspOf m0) (n := 144) (by omega)
  unfold scratchRet
  rw [hd]
  have h3 : (rspOf m0 - BitVec.ofNat 64 144 - BitVec.ofNat 64 S').toNat =
      (rspOf m0).toNat - 144 - S' := by rw [rsp_sub (by omega), h144]
  rw [inRange_iff (by omega), h3]
  omega

/-- **A callee's stack is data memory**, the function's. -/
theorem callee_stack (hpre : Pre E rt S σ0 m0) {S' : Nat} (hS : S' + 144 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 144)
    (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem) : StackOk d S' := by
  obtain ⟨hS0, hS1, hmap⟩ := hpre.pre.1.1
  have hlo := rsp_sub (x := rspOf m0) hS0
  have h144 := rsp_sub (x := rspOf m0) (n := 144) (by omega)
  refine ⟨by rw [hd, h144]; omega, by rw [hd, h144]; omega, fun i hi ↦ ?_⟩
  have := hk.getRt (hpre.pre.1.2.2.2.1 _ (inRange_lt (by omega))) (hmap (S - 144 - S' + i) (by omega))
  have he : rspOf m0 - BitVec.ofNat 64 144 - BitVec.ofNat 64 S' + BitVec.ofNat 64 i =
      rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 144 - S' + i) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [rsp_sub (by omega), h144]; omega), rsp_sub (by omega), h144,
      toNat_add_ofNat _ _ (by omega), hlo]
    omega
  rw [hd, he]
  exact this

/-- **A callee's `RtPre`**, entered with RSP at the frame's base, the runtime as at the entry. -/
theorem callee_rtpre (hpre : Pre E rt S σ0 m0) {S' : Nat} (hS : S' + 144 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 144)
    (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem) (hinv : rt.Inv σ0 d.dmem) (hgs : GotSlots σ0 d.dmem) :
    RtPre rt S' σ0 d :=
  ⟨callee_stack hpre hS hd hk, hinv, hpre.pre.1.2.2.1.kept_rt hk,
    fun a ha ↦ hpre.pre.1.2.2.2.1 a (scr_callee hpre hS hd ha), hgs,
    fun l hl i hi h ↦ hpre.pre.1.2.2.2.2.2 l hl i hi (scr_callee hpre hS hd h)⟩

/-- A callee's scratch stack is the function's outer memory. -/
theorem scratch_out (hpre : Pre E rt S σ0 m0) {S' : Nat} (hS : S' + 144 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 144) {a : BitVec 64}
    (ha : scratch d S' a) : Out σ0 S m0 a := by
  have hS0 := hpre.pre.1.1.1
  have hS1 := hpre.pre.1.1.2.1
  have h144 := rsp_sub (x := rspOf m0) (n := 144) (by omega)
  unfold scratch at ha
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 144 - BitVec.ofNat 64 S').toNat =
      (rspOf m0).toNat - 144 - S' := by rw [rsp_sub (by omega), h144]
  rw [inRange_iff (by omega), h3] at ha
  refine .inr ?_
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A call leaf's RSP, `ptr 0 0`: the frame's base. -/
theorem call_rsp {env : Env} {S' : SState} {d : MachineData}
    (h0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 144, 152)) (hm : Match env S' d)
    (hs : S'.reg .rsp = some (.ptr 0 0)) : rspOf d = rspOf m0 - BitVec.ofNat 64 144 := by
  rw [show rspOf d = _ from hm.regs .rsp (.ptr 0 0) hs]
  show env.base 0 + BitVec.ofInt 64 0 = _
  rw [Env.base_eq h0]
  exact BitVec.add_zero _

/-- **A callee's argument in the frame**, bytes `[o, o + n)`, `8 ≤ o`, apart from its result
`[24, 48)`: `ReadOk`. -/
theorem frame_readOk (hpre : Pre E rt S σ0 m0) {S' : Nat} (hS : S' + 144 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 144) (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem)
    {o n : Nat} (ho : 8 ≤ o) (h : o + n ≤ 152) (hn : 0 < n) (hdis : o + n ≤ 24 ∨ 48 ≤ o) :
    ReadOk σ0 d S' (rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 24)
      (rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 o, n) := by
  have hS0 : 144 ≤ S := by omega
  have hst := hpre.pre.1.1
  have h1 := hst.1
  have h2 := hst.2.1
  have hb := frameBase_toNat hst hS0
  have ht : (rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 o).toNat =
      (rspOf m0).toNat - 144 + o := by
    rw [toNat_add_ofNat _ _ (by omega), hb]
  have hbyte : ∀ i < n, scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 o +
      BitVec.ofNat 64 i) ∧ (rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 o +
      BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 144 + o + i := fun i hi ↦ by
    have hti : (rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat =
        (rspOf m0).toNat - 144 + o + i := by rw [toNat_add_ofNat _ _ (by omega), ht]
    exact ⟨(scratchRet_iff hst).mpr (by rw [hti]; omega), hti⟩
  refine ⟨fun i hi ↦ hk.getRt (mine_ok hpre (.inl (hbyte i hi).1)).2.1 (mine_ok hpre (.inl (hbyte i hi).1)).1, ?_, fun i hi ↦ ?_⟩
  · show (rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 o).toNat + n ≤ 2 ^ 64
    omega
  show ¬σ0.own (rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
    ¬scratchRet d S' (rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
    ¬InRange (rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 24) 24
      (rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
  refine ⟨(mine_ok hpre (.inl (hbyte i hi).1)).2.1, fun hs ↦ ?_, fun hr ↦ ?_⟩
  · rw [scr_callee_iff hpre hS hd, (hbyte i hi).2] at hs
    omega
  · rw [frame_range hpre hS0 (o := 24) (n := 24) (by decide) (by decide), (hbyte i hi).2] at hr
    omega

/-- **A callee's result in the frame**, bytes `[24, 48)`: `OutOk`. -/
theorem frame_outOk (hpre : Pre E rt S σ0 m0) {S' : Nat} (hS : S' + 144 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 144) (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem) :
    OutOk σ0 d S' (rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 24) 24 := by
  have hS0 : 144 ≤ S := by omega
  have hst := hpre.pre.1.1
  have h1 := hst.1
  have h2 := hst.2.1
  have hb := frameBase_toNat hst hS0
  have ht : (rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 24).toNat =
      (rspOf m0).toNat - 144 + 24 := by
    rw [toNat_add_ofNat _ _ (by omega), hb]
  have hin : ∀ p, InRange (rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 24) 24 p →
      scratchRet m0 S p := fun p hp ↦ by
    rw [frame_range hpre hS0 (o := 24) (n := 24) (by decide) (by decide)] at hp
    exact (scratchRet_iff hst).mpr (by omega)
  have hd' : (rspOf d - BitVec.ofNat 64 S').toNat = (rspOf m0).toNat - 144 - S' := by
    rw [hd, rsp_sub (by omega), hb]
  refine ⟨fun i hi ↦ (fun h ↦ hk.getRt h.2.1 h.1) (mine_ok hpre (.inl (hin _ ?_))), by unfold NoWrap; omega,
    fun p ⟨r, hr, hp⟩ ↦ ?_, fun l hl i hi hr ↦ (mine_ok hpre (.inl (hin _ hr))).2.2 l hl i hi rfl,
    by unfold Apart; omega⟩
  · rw [frame_range hpre hS0 (o := 24) (n := 24) (by decide) (by decide), toNat_add_ofNat _ _ (by omega), ht]
    omega
  · simp only [List.mem_singleton] at hr
    subst hr
    exact (mine_ok hpre (.inl (hin _ hp))).2.1

/-- **A read range** (`RoByte`s) as a callee's argument: `ReadOk`. -/
theorem ro_readOk (hpre : Pre E rt S σ0 m0) {S' : Nat} (hS : S' + 144 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 144) {a : BitVec 64} {n : Nat}
    (hmap : Mapped d.dmem a n) (hnw : NoWrap a n)
    (hro : ∀ i < n, RoByte E σ0 S m0 (a + BitVec.ofNat 64 i)) :
    ReadOk σ0 d S' (rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 24) (a, n) := by
  refine ⟨hmap, hnw, fun i hi ↦ ?_⟩
  show ¬σ0.own (a + BitVec.ofNat 64 i) ∧ ¬scratchRet d S' (a + BitVec.ofNat 64 i) ∧
    ¬InRange (rspOf m0 - BitVec.ofNat 64 144 + BitVec.ofNat 64 24) 24 (a + BitVec.ofNat 64 i)
  refine ⟨(hro i hi).2.1, fun hs ↦ (hro i hi).2.2.1 (scr_callee hpre hS hd hs), fun hr ↦
    (hro i hi).2.2.1 ((scratchRet_iff hpre.pre.1.1).mpr ?_)⟩
  rw [frame_range hpre (by omega) (o := 24) (n := 24) (by decide) (by decide)] at hr
  have := hpre.pre.1.1.1
  omega

/-- The run reads the strings of `ExecError::new`. -/
theorem errConst_reads (hpre : Pre E rt S σ0 m0) {p : Label × List UInt8} (hp : p ∈ errConsts) :
    Reads E (InRange (addrOf p.1) p.2.length) := fun d q hq ↦
  hpre.acc.consts d q ⟨(addrOf p.1, p.2.length), List.mem_map_of_mem (f := fun p : Label × List UInt8 ↦ (addrOf p.1, p.2.length)) hp, hq⟩

/-- **The strings `ExecError::new` reads**, where the read bytes are the entry's. -/
theorem errBytes_at (hpre : Pre E rt S σ0 m0) {d : DataMem}
    (he : ∀ {a}, RoByte E σ0 S m0 a → d.get? a = m0.dmem.get? a) : ErrBytesAt d := by
  obtain ⟨heb, hca⟩ := hpre.pre.2.2.2.2.2.2.2.2.2
  intro p hp i hi
  have hc := hca _ (List.mem_map_of_mem hp)
  have hmap : Mapped m0.dmem (addrOf p.1) p.2.length := fun j hj ↦ by rw [heb p hp j hj]; rfl
  rw [he (ConstArea.roByte hmap hc hpre.pre.1.1 (errConst_reads hpre hp) hi)]
  exact heb p hp i hi

/-- **`out`, the tail's new region** (region 4): the error's 104 bytes, apart from the frame, the
fault and the GOT slots, none of the function's outer memory. -/
theorem fresh_out (hpre : Pre E rt S σ0 m0) (hS : 144 ≤ S) {B : Cut2} {g' : Nat → BitVec 64}
    {d : MachineData} (hreg : B.regions g' = frameRs m0 ++ [(reg m0 .rdi, errBytes)])
    (hborn : B.born = []) (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem) : Fresh2 m0 d (Out σ0 S m0) B g' 4 := by
  obtain ⟨hmo, hnwo, hno, hga, hapo⟩ := hpre.pre.2.2.2.1
  have hst := hpre.pre.1.1
  have h1 := hst.1
  have h2 := hst.2.1
  have hb := frameBase_toNat hst hS
  have hgs := hpre.pre.1.2.2.2.2.1
  have hfl : (frameRs m0).length = 4 := rfl
  intro r hr b n hbr
  have hlt := (List.getElem?_eq_some_iff.mp hbr).1
  rw [hreg] at hlt hbr
  simp only [List.length_append, List.length_singleton, hfl] at hlt
  have hr4 : r = 4 := by omega
  subst hr4
  rw [List.getElem?_append_right (by rw [hfl])] at hbr
  simp only [hfl, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbr
  obtain ⟨rfl, rfl⟩ := hbr
  refine ⟨fun i hi ↦ hk.getRt (hno _ ⟨_, List.mem_singleton_self _, inRange_lt hi⟩) (hmo i hi), hnwo, fun r2 b2 n2 hne h2' _ ↦ ?_, fun _ i hi ho ↦ ?_,
    fun h ↦ by rw [hborn] at h; cases h⟩
  · rw [hreg] at h2'
    have hlt2 := (List.getElem?_eq_some_iff.mp h2').1
    simp only [List.length_append, List.length_singleton, hfl] at hlt2
    rw [List.getElem?_append_left (by rw [hfl]; omega)] at h2'
    have hmem := List.mem_of_getElem? h2'
    simp only [frameRs, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · unfold Apart at hapo ⊢
      rw [hb]
      rw [rsp_sub h1] at hapo
      omega
    · exact apart_comm hpre.pre.2.2.2.2.2.2.1
    · exact apart_comm (LoopEnv.apart_of_forall (hgs.1 "malloc" (by decide)).2.1 hnwo
        (by decide) (by decide) fun j hj ↦ hga "malloc" (by decide) j hj)
    · exact apart_comm (LoopEnv.apart_of_forall (hgs.1 "memcpy" (by decide)).2.1 hnwo
        (by decide) (by decide) fun j hj ↦ hga "memcpy" (by decide) j hj)
  · rcases ho with ho | ho
    · refine hno _ ⟨_, List.mem_singleton_self _, ?_⟩ ho
      show (reg m0 .rdi + BitVec.ofNat 64 i - reg m0 .rdi).toNat < errBytes
      rw [add_ofNat_sub]
      unfold errBytes at hi ⊢
      omega
    · rw [X64.FinishGrow.inRange_nat (by unfold NoWrap; rw [rsp_sub h1]; omega), rsp_sub h1,
        toNat_off hnwo hi] at ho
      unfold Apart at hapo
      rw [rsp_sub h1] at hapo
      omega

end

end

end ProverX64V3Clmul.Execute.ErrNew
