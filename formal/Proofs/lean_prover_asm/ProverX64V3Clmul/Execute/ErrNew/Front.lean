module

public import ProverX64V3Clmul.Execute.ErrNew.Frame
public import ProverAsm.Runtime.X64.Reserve
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Execute.ErrNew.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecErrorNew

/-!
# `ExecError::new`'s site lookup (x86-64)

`Program::site_at(pc)` up to the site's `String`: from the entry (`entry_step`) through the
program's header (`hdr_step`), the line (`line_step`) and `fn_at`'s loops (`loopL_run`,
`loopN_run`) to the call of `format_inner` (cut `fmt`), the call of `malloc` (cut `mal`) or the
empty name's `String` (cut `str`). The memory these read is the entry's (`ro_eq`, `load_ro`): the
program's sites (`SitesAt`), whose bytes the precondition puts off the stack and none of the
runtime's (`SitesOff`).

The name a path ends with is `NameOk`: `<unknown fn>`, or the name of one of the program's
functions. Which one does not matter: `ExecErrorNewSpec` states the error's site `String`, not
its text.
-/

namespace ProverX64V3Clmul.Execute.ErrNew

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Execute.SegWalk
open ProverX64V3Clmul.Execute (unknownFnLabel lineTemplateLabel errConsts errConstRegions)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub inRange_nat toNat_off cZero cZero_spec)
open ProverAsm.Runtime.X64.Reserve (ult_eq beq_eq)
open ProverX64V3Clmul.Hints (HandedAll)
open ProverX64V3Clmul.Execute.ExecErrorNew (code)

set_option Elab.async false

public section

/-! ## The walks -/

@[expose] public section

sym_walk wEntry := run code (jumpTable code) [12] entry.i entry.S
sym_walk wHdr := run code (jumpTable code) [14, 57] hdr.i hdr.S
sym_walk wLine := run code (jumpTable code) [57, 41, 32] line.i line.S
sym_walk wLoopL := run code (jumpTable code) [41, 32] loopL.i loopL.S
sym_walk wNoLine := run code (jumpTable code) [86, 71] noLine.i noLine.S
sym_walk wLoopN := run code (jumpTable code) [86, 71, 96] loopN.i loopN.S

end

/-! ## The facts of the cuts -/

section
variable [Kraken.Labels]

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
  P0 rt σ0 g d ∧ ∃ fp fl i : Nat, Fns m0 fp fl ∧ i < fl ∧ g 22 = BitVec.ofNat 64 (fp + 32 * i) ∧
    (g 23).toNat = 32 * (fl - i)

/-- **The name found** (ghosts 24, 25), before any call. -/
@[expose] def NameP (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  P0 rt σ0 g d ∧ NameOk m0 (g 24) (g 25)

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
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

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
theorem sites_parts (hpre : ErrNewPre rt S σ0 m0) :
    ∃ fp fl lp ll : Nat, Fns m0 fp fl ∧ WordAt m0.dmem (reg m0 .rsi + 56#64) 8 lp ∧
      WordAt m0.dmem (reg m0 .rsi + 64#64) 8 ll ∧ NoWrap (reg m0 .rsi + 32#64) 40 ∧
      (∀ j < 40, RoByte σ0 S m0 (reg m0 .rsi + 32#64 + BitVec.ofNat 64 j)) ∧
      Mapped m0.dmem (BitVec.ofNat 64 fp) (32 * fl) ∧ NoWrap (BitVec.ofNat 64 fp) (32 * fl) ∧
      (∀ j < 32 * fl, RoByte σ0 S m0 (BitVec.ofNat 64 fp + BitVec.ofNat 64 j)) ∧
      Mapped m0.dmem (BitVec.ofNat 64 lp) (4 * ll) ∧ NoWrap (BitVec.ofNat 64 lp) (4 * ll) ∧
      (∀ j < 4 * ll, RoByte σ0 S m0 (BitVec.ofNat 64 lp + BitVec.ofNat 64 j)) ∧
      ∀ i < fl, ∃ sp sl : Nat, WordAt m0.dmem (BitVec.ofNat 64 (fp + 32 * i + 8)) 8 sp ∧
        WordAt m0.dmem (BitVec.ofNat 64 (fp + 32 * i + 16)) 8 sl ∧ sl < 2 ^ 63 ∧
        NoWrap (BitVec.ofNat 64 sp) sl ∧
        ∀ j < sl, RoByte σ0 S m0 (BitVec.ofNat 64 sp + BitVec.ofNat 64 j) := by
  have hs := hpre.2.2.2.2.2.2.2.1
  obtain ⟨fp, fl, lp, ll, hfp, hfl, hlp, hll, -, hnh, hmf, hnf, hml, hnl, hn⟩ := hs
  have hro : ∀ {q}, sitesFoot m0.dmem (reg m0 .rsi) q → RoByte σ0 S m0 q := sites_ro hpre
  have foot : ∀ {q}, ((∃ j < 32 * fl, q = BitVec.ofNat 64 fp + BitVec.ofNat 64 j) ∨
      (∃ j < 4 * ll, q = BitVec.ofNat 64 lp + BitVec.ofNat 64 j) ∨
      ∃ i < fl, (∃ j < 8, q = BitVec.ofNat 64 (fp + 32 * i + 8) + BitVec.ofNat 64 j) ∨
        (∃ j < 8, q = BitVec.ofNat 64 (fp + 32 * i + 16) + BitVec.ofNat 64 j) ∨
        ∃ sp sl : Nat, WordAt m0.dmem (BitVec.ofNat 64 (fp + 32 * i + 8)) 8 sp ∧
          WordAt m0.dmem (BitVec.ofNat 64 (fp + 32 * i + 16)) 8 sl ∧
          ∃ j < sl, q = BitVec.ofNat 64 sp + BitVec.ofNat 64 j) → RoByte σ0 S m0 q :=
    fun h ↦ hro (.inr ⟨fp, fl, lp, ll, hfp, hfl, hlp, hll, h⟩)
  refine ⟨fp, fl, lp, ll, ⟨hfp, hfl⟩, hlp, hll, hnh, fun j hj ↦ hro (.inl ⟨j, hj, rfl⟩), hmf, hnf,
    fun j hj ↦ foot (.inl ⟨j, hj, rfl⟩), hml, hnl, fun j hj ↦ foot (.inr (.inl ⟨j, hj, rfl⟩)),
    fun i hi ↦ ?_⟩
  obtain ⟨sp, sl, hsp, hsl, hlt, -, hnw⟩ := hn i hi
  exact ⟨sp, sl, hsp, hsl, hlt, hnw,
    fun j hj ↦ foot (.inr (.inr ⟨i, hi, .inr (.inr ⟨sp, sl, hsp, hsl, j, hj, rfl⟩)⟩))⟩

/-- **A name's bytes**: below `2^63` of them, not wrapping, each read only. -/
theorem NameOk.facts (hpre : ErrNewPre rt S σ0 m0) {a len : BitVec 64} (h : NameOk m0 a len) :
    len.toNat < 2 ^ 63 ∧ NoWrap a len.toNat ∧
      ∀ j < len.toNat, RoByte σ0 S m0 (a + BitVec.ofNat 64 j) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨fp, fl, i, sp, sl, hfns, hi, hsp, hsl, rfl, rfl⟩
  · have hc := hpre.2.2.2.2.2.2.2.2.2
    have hu : (addrOf unknownFnLabel, 12) ∈ errConstRegions := by
      simp [errConstRegions, errConsts]
    have hb := hc.1 _ (List.mem_cons_self (a := (unknownFnLabel, _)))
    have hca := hc.2 _ hu
    refine ⟨by decide, hca.1, fun j hj ↦ ConstArea.roByte (fun i hi ↦ ?_) hca hpre.1.1 hj⟩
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

omit [Kraken.Labels] in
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
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData} {k : Nat}

/-- A read byte is data memory at every cut. -/
theorem RoByte.mapped {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {S' : SState} {d : MachineData} {a : BitVec 64}
    (hA : At2 k m0 fsz (Out σ0 S m0) NoH c P g st) (hm : Match (c.envAt k g st.data) S' d)
    (ha : RoByte σ0 S m0 a) : (d.dmem.get? a).isSome :=
  hm.kept_ro hA.wf _ (hA.kept _ ha.1)

/-- **The entry's walk** to `cmp 64(%rsi)` (`hdr`): the frame's pushes; region 4 the program's 40
bytes from `32`. -/
theorem entry_step (hp : Placed code k) (hpre : ErrNewPre rt S σ0 m0) (hS : 144 ≤ S) :
    Eventually (step1 Host.exe)
      (fun st ↦ ∃ g, At2 k m0 fsz (Out σ0 S m0) NoH hdr (P0 rt σ0) g st) ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) hpre hS
  obtain ⟨fp, fl, lp, ll, -, -, -, hnh, hhro, -⟩ := sites_parts hpre
  have he : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  refine At2.walk hp hA (cuts := [12]) (jt := jumpTable code) wEntry ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let g' := gOf [(20, .bin .add .W64 (.var 4) (.lit 32))] (entry.envAt k (g0 m0) m0)
  have h20 : g' 20 = reg m0 .rsi + 32#64 := by
    show BinOp.apply .add .W64 (g0 m0 Reg64.rsi.idx) (BitVec.ofNat 64 32) = _
    rw [hA.fixed.regs .rsi]
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  have hreg : hdr.regions g' = frameRs m0 ++ [] ++ [(reg m0 .rsi + 32#64, 40)] := by
    unfold hdr
    rw [mk_regions_of (fixed_gOf (env := entry.envAt k (g0 m0) m0) rfl hA.fixed
      (σ := [(20, .bin .add .W64 (.var 4) (.lit 32))]) (by decide))
      (show g' 18 = _ from g0_18 m0) (show g' 19 = _ from g0_19 m0)]
    show frameRs m0 ++ [(g' 20, 40)] = _
    rw [h20]
    rfl
  have h0 : (entry.envAt k (g0 m0) m0).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 144, 152) := by
    rw [he]; rfl
  refine .done _ ⟨g', hA.next (B := hdr) hm hpc (σ := [(20, .bin .add .W64 (.var 4) (.lit 32))])
    (p := 4) (lim := [(0, 96, 144)])
    (by decide +kernel)
    (fresh_ro hpre hS hreg (by decide) rfl (fun j hj ↦ RoByte.mapped hA hm (hhro j hj)) hnh
      (by decide) hhro)
    (fun q hq ↦ ?_) (fun q hq ↦ by cases hq)
    (fun a h ↦ .inl (covered_all (ex := []) (l := entry.dirty ++ [(0, 96, 144)]) (fun _ _ ↦ rfl)
      (by decide +kernel) (h.elim id False.elim)))
    (P0.step (g := g0 m0) hpre hS ⟨hA.p, hpre.1.2.1, hpre.1.2.2.2.2.1⟩ hm hA.wf rfl rfl h0
      (lim := [(0, 96, 144)]) (by decide +kernel) (by decide))⟩
  simp only [hdr, mk, List.mem_singleton] at hq
  subst hq
  have hb4 : (hdr.envAt k g' st'.data).base 4 = reg m0 .rsi + 32#64 :=
    Env.base_eq (n := 40) (show (hdr.regions g')[4]? = some (reg m0 .rsi + 32#64, 40) by
      rw [hreg]; rfl)
  show g0 m0 Reg64.rsi.idx = _
  rw [hb4, hA.fixed.regs .rsi]
  exact (add_32_sub _).symm

end

end

end ProverX64V3Clmul.Execute.ErrNew
