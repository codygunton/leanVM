module

public import Bridge.ProverAsm.Statement.Runtime.Libc
public import Bridge.ProverAsm.StatementX64.Image
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.GapRun
public import ProverAsm.Heavy
public import ProverX64V3Clmul.KeccakGkr.Frame
public import Elf.X64.Sym
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Isa.LinuxHashmapRandomKeys
public meta import Bridge.ProverX64V3Clmul.Code.Isa.LinuxHashmapRandomKeys

/-!
# Check: the old `HashmapRandomKeysSpec` promises entropy (untrusted)

`HashmapRandomKeysSpecOld` is `HashmapRandomKeysSpec` as it was on `b-errno-held` (c1c916017b): a
`Spec`, so the pinned `hashmap_random_keys` must return from every state meeting its precondition,
whatever the C library and the kernel do. The pinned code calls `getrandom` through its GOT slot and,
when the call fails with an error it neither retries nor falls back on, reads `errno` through
`__errno_location` and panics (`panic_fmt`, the listed environmental site `.LLinuxHashmapRandomKeys_46`).

`not_hashmapRandomKeysSpecOld` is a CONDITIONAL NEGATIVE TEST: on a host where the pinned code is placed,
from a state meeting the old precondition whose statics and GOT slots hold valid initial values (the
flag `GETRANDOM_AVAILABLE` `1`, std's initial `true`; the slots of `getrandom` and `__errno_location`
holding the loader's bindings) and where the C library's `getrandom` fails (`GetrandomFails`: it returns
`-1`, changing nothing else) with `errno` `61` (`ENODATA`, `ErrnoAt`), the run reaches `panic_fmt`
and, when no directive starts there or at the return address, never returns. So the old contract
holds only if the randomness source succeeds: an OS guarantee by fiat. The hypotheses are not
witnessed together here; the C library's behaviour enters only as the two named contracts
`GetrandomFails` and `ErrnoAt`, which describe a failing source, not a working one.
-/

namespace ProverAsm.Runtime.HashmapGap

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Isa ProverAsm.Runtime.Gap
open ProverX64V3Clmul.KeccakGkr (scratchRet_iff toNat_add_of_lt)

@[expose] public section

/-! ## The old contract and the failing source -/

def gaLabel : Label := "_RNvNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux9getrandom19GETRANDOM_AVAILABLE.0"
def grndLabel : Label := "_RNvNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux9getrandom23GRND_INSECURE_AVAILABLE.0"
def panicFmt : Label := "_RNvNtCskADBYZwJmSU_4core9panicking9panic_fmt"

/-- `HashmapRandomKeysSpec`'s precondition at c1c916017b. -/
def HrkPreOld [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ ∀ r ∈ getrandomStatics, Mapped m.dmem r.1 r.2 ∧
    NoWrap r.1 r.2 ∧ ∀ i < r.2, ¬ scratchRet m S (r.1 + BitVec.ofNat 64 i) ∧
      ¬ σ.own (r.1 + BitVec.ofNat 64 i)

/-- `HashmapRandomKeysSpec` at c1c916017b: a `Spec`. -/
def HashmapRandomKeysSpecOld [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! hashmapRandomKeysLabel) (HrkPreOld rt S σ)
    (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (fun p ↦ ∃ r ∈ getrandomStatics, InRange r.1 r.2 p) m m' ∧
      NoGift σ σ' m ∧ σ'.live = σ.live ∧ HoleKept m m') ∧ m'.df = false)

/-- **The C library's `getrandom` fails**: it returns `-1` and changes nothing else. -/
def GetrandomFails [Host] : Prop :=
  Spec (Kraken.label! "getrandom") (fun _ ↦ True)
    (fun m m' ↦ Saved m m' ∧ m'.dmem = m.dmem ∧ reg m' .rax = BitVec.ofNat 64 18446744073709551615)

/-- **`__errno_location` returns `p`** and changes nothing else. -/
def ErrnoAt [Host] (p : BitVec 64) : Prop :=
  Spec (Kraken.label! "__errno_location") (fun _ ↦ True)
    (fun m m' ↦ Saved m m' ∧ m'.dmem = m.dmem ∧ reg m' .rax = p)

/-! ## The walks -/

/-- From the entry: region 0 the 112 bytes below RSP and the return address, 1 and 2 the flags, 3 and 4
the GOT slots of `getrandom` and `__errno_location` (1 to 4 read only); `rbp − 64` 16-aligned; the flag
`GETRANDOM_AVAILABLE` `1`. -/
def sH1base : SState :=
  { init [120, 1, 1, 8, 8] [(.rsp, .ptr 0 112)]
      [(gaLabel, 1), (grndLabel, 2), ("getrandom@GOTPCREL", 3), ("__errno_location@GOTPCREL", 4)]
      [(.bin .and .W64 (.ptr 0 40) (.lit 15), 1)] with
      roRegions := [1, 2, 3, 4] }

def sH1 : SState := sH1base.withKnownBytes 1 0 1 (.lit 1)

/-- After `getrandom` (directive 33): RSP 8 into region 0, RBP at 104, RAX `-1`; region 1 the slot of
`__errno_location`. -/
def sH2 : SState :=
  { init [120, 8] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 104), (.rax, .lit 18446744073709551615)]
      [("__errno_location@GOTPCREL", 1)] with roRegions := [1] }

/-- After `__errno_location` (directive 36): RAX region 1, the `errno` word `61`. -/
def sH3base : SState := init [120, 4] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 104), (.rax, .ptr 1 0)]

def sH3 : SState := sH3base.withKnownBytes 1 0 4 (.lit 61)

/-- The entry walk's environment. -/
abbrev env1 [Kraken.Labels] (m : MachineData) (ret : BitVec 64) : Env :=
  { Env.ofMachine m [(rspOf m - 112#64, 120), ((Kraken.label! gaLabel).toBitVec, 1),
      ((Kraken.label! grndLabel).toBitVec, 1), (gotAddr "getrandom", 8), (gotAddr "__errno_location", 8)]
      (fun _ ↦ 0) ret with roRegions := [1, 2, 3, 4] }

end

set_option Elab.async false

sym_walk h1W := run LinuxHashmapRandomKeys.code LinuxHashmapRandomKeys.jumpTargets [52] 0 sH1
sym_walk h2W := run LinuxHashmapRandomKeys.code LinuxHashmapRandomKeys.jumpTargets [] 33 sH2
sym_walk h3W := run LinuxHashmapRandomKeys.code LinuxHashmapRandomKeys.jumpTargets [] 36 sH3

public section

/-- The `getrandom` slot's test. -/
abbrev grCond : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 3 0 8) (.load 3 0 8)) (.lit 0)

/-- **From the entry with the flag `1`**: a null `getrandom` (the cut at 52, the `syscall` path) or the
call through the slot, returning to 33. -/
theorem h1_eq : run LinuxHashmapRandomKeys.code LinuxHashmapRandomKeys.jumpTargets [52] 0 sH1 =
    some [⟨[(grCond, true)], h1W.S0, .at 52⟩, ⟨[(grCond, false)], h1W.S1, .callAt (.load 3 0 8) 33⟩] := h1W

/-- **After `getrandom`'s `-1`**: the call of `__errno_location`, returning to 36. -/
theorem h2_eq : run LinuxHashmapRandomKeys.code LinuxHashmapRandomKeys.jumpTargets [] 33 sH2 =
    some [⟨[], h2W.S0, .callAt (.load 1 0 8) 36⟩] := h2W

/-- **With `errno` `61`**: the call of `panic_fmt`, whose return label is directive 182. -/
theorem h3_eq : run LinuxHashmapRandomKeys.code LinuxHashmapRandomKeys.jumpTargets [] 36 sH3 =
    some [⟨[], h3W.S0, .call panicFmt 182⟩] := h3W

theorem h1_regs : h1W.S1.reg .rsp = some (.ptr 0 0) ∧ h1W.S1.reg .rbp = some (.ptr 0 104) ∧
    ∀ w ∈ h1W.S1.mem, w.r = 0 ∧ w.off + w.n ≤ 120 := by decide
theorem h2_regs : h2W.S0.reg .rsp = some (.ptr 0 0) ∧ h2W.S0.reg .rbp = some (.ptr 0 104) ∧
    ∀ w ∈ h2W.S0.mem, w.r = 0 ∧ w.off + w.n ≤ 120 := by decide
theorem h3_rsp : h3W.S0.reg .rsp = some (.ptr 0 0) := by decide

theorem entry_zero : LinuxHashmapRandomKeys.entryOffset = 0 := by decide +kernel

/-! ## Helpers -/

/-- A byte off region 0, when every write is in region 0, is not written. -/
theorem not_written [Kraken.Labels] {env : Env} {S : SState} {b0 : BitVec 64} {n0 : Nat} {a : BitVec 64}
    (h0 : env.regions[0]? = some (b0, n0)) (hS : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ n0)
    (ha : ¬ (b0.toNat ≤ a.toNat ∧ a.toNat < b0.toNat + n0)) : ¬ Written env S a := by
  rintro ⟨w, hw, b, sz, hb, h1, h2⟩
  obtain ⟨hr, hn⟩ := hS w hw
  rw [hr, h0] at hb
  cases hb
  exact ha ⟨by omega, by omega⟩

/-- A word in `env.mem0`, loaded. -/
theorem load_self [Kraken.Labels] {env : Env} {r : Nat} {x : BitVec 64}
    (h : WordAt env.mem0 (env.base r) 8 x.toNat) : env.load r 0 8 = x := by
  rw [load_wordAt (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h),
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- An address off the 120 bytes from `rsp − 112`, when it is off the stack. -/
theorem off_frame {m : MachineData} {S : Nat} (hS : 112 ≤ S) (hR : S ≤ (rspOf m).toNat)
    (htop : (rspOf m).toNat + 8 ≤ 2 ^ 64) {a : BitVec 64} (ha : ¬ scratchRet m S a) :
    ¬ ((rspOf m - 112#64).toNat ≤ a.toNat ∧ a.toNat < (rspOf m - 112#64).toNat + 120) := by
  rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega)]
  rw [scratchRet_iff hR htop] at ha
  omega

end

/-! ## The run -/

section Run

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {m : MachineData} {p : BitVec 64}

/-- **From the state the run reaches `panic_fmt`**, with RSP 112 below the entry's. -/
theorem hrk_reach (hp : Placed LinuxHashmapRandomKeys.code k) (hP : HrkPreOld rt S σ m) (hS : 112 ≤ S)
    (h16 : (rspOf m).toNat % 16 = 8) (hga : WordAt m.dmem (Kraken.label! gaLabel).toBitVec 1 1)
    (hgs : WordAt m.dmem (gotAddr "getrandom") 8 (Kraken.label! "getrandom").toBitVec.toNat ∧
      NoWrap (gotAddr "getrandom") 8 ∧ ∀ i < 8, ¬ scratchRet m S (gotAddr "getrandom" + BitVec.ofNat 64 i))
    (hes : WordAt m.dmem (gotAddr "__errno_location") 8 (Kraken.label! "__errno_location").toBitVec.toNat ∧
      NoWrap (gotAddr "__errno_location") 8 ∧
      ∀ i < 8, ¬ scratchRet m S (gotAddr "__errno_location" + BitVec.ofNat 64 i))
    (hpw : WordAt m.dmem p 4 61 ∧ NoWrap p 4 ∧ ∀ i < 4, ¬ scratchRet m S (p + BitVec.ofNat 64 i))
    (hgr0 : (Kraken.label! "getrandom").toBitVec ≠ 0) (hfail : GetrandomFails) (herr : ErrnoAt p) :
    Eventually (step1 Host.exe)
      (fun t ↦ t.pc = Kraken.label! panicFmt ∧ rspOf t.data = rspOf m - 112#64 ∧
        retOf t.data = Host.addrOf (k + 182))
      ⟨m, Kraken.label! hashmapRandomKeysLabel⟩ := by
  obtain ⟨hrt, -, hst⟩ := hP
  have hR : S ≤ (rspOf m).toNat := hrt.1.1
  have htop := hrt.1.2.1
  have e112 : (rspOf m - 112#64).toNat = (rspOf m).toNat - 112 := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega)
  have hsn : NoWrap (rspOf m - 112#64) 120 := by unfold NoWrap; rw [e112]; omega
  have hsm : Mapped m.dmem (rspOf m - 112#64) 120 := fun i hi ↦
    (stackOk_down hrt.1 (show 112 ≤ S by omega)).2.2 i (by omega)
  have hin0 : ∀ q, InRange (rspOf m - 112#64) 120 q → scratchRet m S q := fun q hq ↦ by
    rw [inRange_iff hsn, e112] at hq
    rw [scratchRet_iff hR htop]; omega
  obtain ⟨hgam, hgan, hgao⟩ := hst _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨hgrm, hgrn, hgro⟩ := hst _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  -- Walk 1, from the entry.
  let E1 := env1 m (Host.addrOf (k + 33)).toBitVec
  have hwf1 : E1.WFRo := by
    refine Env.wf_of_ro ⟨⟨hsm, hsn⟩, ⟨hgam, hgan⟩, ⟨hgrm, hgrn⟩, ⟨hgs.1.1, hgs.2.1⟩, ⟨hes.1.1, hes.2.1⟩,
      trivial⟩ ?_
    intro r r' b b' n n' hro hne hb hb'
    match r, r', hb, hb' with
    | 0, 0, _, _ => exact absurd rfl hne
    | 0, 1, hb, hb' => cases hb; cases hb'
                       exact apart_of_no_byte (by decide) hsn fun i hi hin ↦ (hgao i hi).1 (hin0 _ hin)
    | 0, 2, hb, hb' => cases hb; cases hb'
                       exact apart_of_no_byte (by decide) hsn fun i hi hin ↦ (hgro i hi).1 (hin0 _ hin)
    | 0, 3, hb, hb' => cases hb; cases hb'
                       exact apart_of_no_byte (by decide) hsn fun i hi hin ↦ hgs.2.2 i hi (hin0 _ hin)
    | 0, 4, hb, hb' => cases hb; cases hb'
                       exact apart_of_no_byte (by decide) hsn fun i hi hin ↦ hes.2.2 i hi (hin0 _ hin)
    | 0, _ + 5, _, hb' => nomatch hb'
    | 1, _, _, _ => exact (hro (show 1 ∈ [1, 2, 3, 4] by decide)).elim
    | 2, _, _, _ => exact (hro (show 2 ∈ [1, 2, 3, 4] by decide)).elim
    | 3, _, _, _ => exact (hro (show 3 ∈ [1, 2, 3, 4] by decide)).elim
    | 4, _, _, _ => exact (hro (show 4 ∈ [1, 2, 3, 4] by decide)).elim
    | _ + 5, _, hb, _ => nomatch hb
  have hm0 : Match E1 sH1base m := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, rfl, ?_, ?_, trivial⟩
      ⟨?_, trivial⟩ trivial
    · show rspOf m = (rspOf m - 112#64) + BitVec.ofInt 64 112
      rw [show BitVec.ofInt 64 112 = 112#64 by decide, BitVec.sub_add_cancel]
    · show gotAddr "getrandom" = _
      rw [gotAddr, show gotLabel "getrandom" = "getrandom@GOTPCREL" by decide]
    · show gotAddr "__errno_location" = _
      rw [gotAddr, show gotLabel "__errno_location" = "__errno_location@GOTPCREL" by decide]
    · show ((Sym.bin .and .W64 (.ptr 0 40) (.lit 15)).eval E1).toNat < 1
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [show E1.base 0 = rspOf m - 112#64 from rfl, show BitVec.ofInt 64 40 = 40#64 by decide,
        BitVec.toNat_and, show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, toNat_add_of_lt (by rw [e112]; omega), e112]
      show ((rspOf m).toNat - 112 + 40) % 16 < 1
      omega
  have hm1 : Match E1 sH1 m := hm0.withKnownBytes fun i hi ↦ by
    have hi0 : i = 0 := by omega
    subst hi0
    show m.dmem.get? ((Kraken.label! gaLabel).toBitVec + BitVec.ofNat 64 (0 + 0)) =
      some (UInt8.ofNat ((BitVec.ofNat 64 1).toNat / 2 ^ (8 * 0)))
    rw [hga.byte (show 0 < 1 by decide)]
    rfl
  have hl3 : E1.load 3 0 8 = (Kraken.label! "getrandom").toBitVec := load_self hgs.1
  rw [show hashmapRandomKeysLabel = LinuxHashmapRandomKeys.entryLabel from rfl,
    hp.label LinuxHashmapRandomKeys.entry_at, entry_zero]
  refine walk_cases (st := ⟨m, Host.addrOf (k + 0)⟩) hp h1_eq hwf1 (fun lf hlf ↦ ?_) rfl hm1
    fun lf hlf st1 h ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl
    · trivial
    · rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · -- A null `getrandom`: excluded, its slot holds the loader's binding.
    obtain ⟨-, ⟨hc, -⟩, -⟩ := h
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, hl3, BitVec.and_self,
      beq_iff_eq] at hc
    exact absurd hc hgr0
  -- The call through the slot.
  obtain ⟨hm1', -, hpc1⟩ := h
  obtain ⟨d1, pc1⟩ := st1
  obtain ⟨hpc1, hret1⟩ := hpc1
  simp only at hpc1 hret1 hm1'
  have hrsp1 : rspOf d1 = rspOf m - 112#64 := by
    rw [show rspOf d1 = _ from hm1'.regs .rsp _ h1_regs.1]
    show (rspOf m - 112#64) + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  have hrbp1 : reg d1 .rbp = rspOf m - 112#64 + 104#64 := by
    rw [show reg d1 .rbp = _ from hm1'.regs .rbp _ h1_regs.2.1]
    show (rspOf m - 112#64) + BitVec.ofInt 64 104 = _
    rw [show BitVec.ofInt 64 104 = 104#64 by decide]
  have hk1 : Kept m.dmem d1.dmem := hm1'.kept_ro hwf1
  have hsame1 : ∀ a, ¬ scratchRet m S a → d1.dmem.get? a = m.dmem.get? a := fun a ha ↦
    hm1'.get?_mem0_ro hwf1 (not_written rfl h1_regs.2.2 (off_frame hS hR htop ha))
  rw [hpc1, show Sym.eval E1 (.load 3 0 8) = E1.load 3 0 8 from rfl, hl3, Int64.ofBitVec_toBitVec]
  refine Eventually.bind (hfail d1 trivial) fun st2 ⟨h2pc, h2rsp, ⟨hsv2, _⟩, hmem2, hrax2⟩ ↦ ?_
  obtain ⟨d2, pc2⟩ := st2
  simp only at h2pc h2rsp hsv2 hmem2 hrax2
  rw [hret1] at h2pc
  subst h2pc
  have hsame2 : ∀ a, ¬ scratchRet m S a → d2.dmem.get? a = m.dmem.get? a := fun a ha ↦ by
    rw [hmem2]; exact hsame1 a ha
  -- Walk 2, after `getrandom`.
  let E2 : Env := { Env.ofMachine d2 [(rspOf m - 112#64, 120), (gotAddr "__errno_location", 8)]
    (fun _ ↦ 0) (Host.addrOf (k + 36)).toBitVec with roRegions := [1] }
  have hes2 : WordAt d2.dmem (gotAddr "__errno_location") 8
      (Kraken.label! "__errno_location").toBitVec.toNat :=
    hes.1.of_agree fun i hi ↦ hsame2 _ (hes.2.2 i hi)
  have hwf2 : E2.WFRo := by
    refine Env.wf_of_ro ⟨⟨fun i hi ↦ by
      show (d2.dmem.get? (rspOf m - 112#64 + BitVec.ofNat 64 i)).isSome
      rw [hmem2]; exact hk1 _ (hsm i hi), hsn⟩, ⟨hes2.1, hes.2.1⟩, trivial⟩ ?_
    intro r r' b b' n n' hro hne hb hb'
    match r, r', hb, hb' with
    | 0, 0, _, _ => exact absurd rfl hne
    | 0, 1, hb, hb' => cases hb; cases hb'
                       exact apart_of_no_byte (by decide) hsn fun i hi hin ↦ hes.2.2 i hi (hin0 _ hin)
    | 0, _ + 2, _, hb' => nomatch hb'
    | 1, _, _, _ => exact (hro (show 1 ∈ [1] by decide)).elim
    | _ + 2, _, hb, _ => nomatch hb
  have hm2 : Match E2 sH2 d2 := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ ⟨?_, trivial⟩ trivial trivial
    · show rspOf d2 = (rspOf m - 112#64) + BitVec.ofInt 64 8
      rw [h2rsp, hrsp1, show BitVec.ofInt 64 8 = 8#64 by decide]
    · show reg d2 .rbp = (rspOf m - 112#64) + BitVec.ofInt 64 104
      rw [show reg d2 .rbp = reg d1 .rbp from hsv2 .rbp rfl, hrbp1, show BitVec.ofInt 64 104 = 104#64 by decide]
    · exact hrax2
    · show gotAddr "__errno_location" = _
      rw [gotAddr, show gotLabel "__errno_location" = "__errno_location@GOTPCREL" by decide]
  have hl1 : E2.load 1 0 8 = (Kraken.label! "__errno_location").toBitVec := load_self hes2
  refine walk_cases (st := ⟨d2, Host.addrOf (k + 33)⟩) hp h2_eq hwf2
    (fun lf hlf ↦ by rw [List.mem_singleton] at hlf; subst hlf; rfl) rfl hm2 fun lf hlf st3 h ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm3', -, hpc3⟩ := h
  obtain ⟨d3, pc3⟩ := st3
  obtain ⟨hpc3, hret3⟩ := hpc3
  simp only at hpc3 hret3 hm3'
  have hrsp3 : rspOf d3 = rspOf m - 112#64 := by
    rw [show rspOf d3 = _ from hm3'.regs .rsp _ h2_regs.1]
    show (rspOf m - 112#64) + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  have hrbp3 : reg d3 .rbp = rspOf m - 112#64 + 104#64 := by
    rw [show reg d3 .rbp = _ from hm3'.regs .rbp _ h2_regs.2.1]
    show (rspOf m - 112#64) + BitVec.ofInt 64 104 = _
    rw [show BitVec.ofInt 64 104 = 104#64 by decide]
  have hk3 : Kept d2.dmem d3.dmem := hm3'.kept_ro hwf2
  have hsame3 : ∀ a, ¬ scratchRet m S a → d3.dmem.get? a = m.dmem.get? a := fun a ha ↦ by
    rw [hm3'.get?_mem0_ro hwf2 (not_written rfl h2_regs.2.2 (off_frame hS hR htop ha))]
    exact hsame2 a ha
  rw [hpc3, show Sym.eval E2 (.load 1 0 8) = E2.load 1 0 8 from rfl, hl1, Int64.ofBitVec_toBitVec]
  refine Eventually.bind (herr d3 trivial) fun st4 ⟨h4pc, h4rsp, ⟨hsv4, _⟩, hmem4, hrax4⟩ ↦ ?_
  obtain ⟨d4, pc4⟩ := st4
  simp only at h4pc h4rsp hsv4 hmem4 hrax4
  rw [hret3] at h4pc
  subst h4pc
  -- Walk 3, with `errno` `61`.
  let E3 : Env := Env.ofMachine d4 [(rspOf m - 112#64, 120), (p, 4)] (fun _ ↦ 0) (Host.addrOf (k + 182)).toBitVec
  have hpw4 : WordAt d4.dmem p 4 61 :=
    hpw.1.of_agree fun i hi ↦ by rw [hmem4]; exact hsame3 _ (hpw.2.2 i hi)
  have hwf3 : E3.WF := by
    have a01 : Apart (rspOf m - 112#64) 120 p 4 :=
      apart_of_no_byte (by decide) hsn (fun i hi hin ↦ hpw.2.2 i hi (hin0 _ hin)) (by decide)
    refine Env.wf_of ⟨⟨fun i hi ↦ by
      show (d4.dmem.get? (rspOf m - 112#64 + BitVec.ofNat 64 i)).isSome
      rw [hmem4]
      exact hk3 _ (by
        show (d2.dmem.get? (rspOf m - 112#64 + BitVec.ofNat 64 i)).isSome
        rw [hmem2]; exact hk1 _ (hsm i hi)), hsn⟩,
      ⟨hpw4.1, hpw.2.1⟩, trivial⟩ ?_
    exact List.pairwise_pair.mpr a01
  have hm40 : Match E3 sH3base d4 := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ trivial trivial trivial
    · show rspOf d4 = (rspOf m - 112#64) + BitVec.ofInt 64 8
      rw [h4rsp, hrsp3, show BitVec.ofInt 64 8 = 8#64 by decide]
    · show reg d4 .rbp = (rspOf m - 112#64) + BitVec.ofInt 64 104
      rw [show reg d4 .rbp = reg d3 .rbp from hsv4 .rbp rfl, hrbp3, show BitVec.ofInt 64 104 = 104#64 by decide]
    · show reg d4 .rax = p + BitVec.ofInt 64 0
      rw [hrax4, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  have hm4 : Match E3 sH3 d4 := hm40.withKnownBytes fun i hi ↦ by
      show d4.dmem.get? (p + BitVec.ofNat 64 (0 + i)) = some (UInt8.ofNat ((BitVec.ofNat 64 61).toNat / 2 ^ (8 * i)))
      rw [Nat.zero_add, hpw4.byte hi, Nat.pow_mul]
      rfl
  refine walk_cases (st := ⟨d4, Host.addrOf (k + 36)⟩) hp h3_eq hwf3.toWFRo
    (fun lf hlf ↦ by rw [List.mem_singleton] at hlf; subst hlf; rfl) rfl hm4 fun lf hlf st5 h ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm5, -, hpc5, hret5⟩ := h
  refine .done _ ⟨hpc5, ?_, hret5⟩
  rw [show rspOf st5.data = _ from hm5.regs .rsp _ h3_rsp]
  show (rspOf m - 112#64) + BitVec.ofInt 64 0 = _
  rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]

/-- **From the state the call does not return**, when no directive starts at `panic_fmt` (a stop
entry: the model has no code there) or at the return address. -/
theorem hrk_not_returns (hp : Placed LinuxHashmapRandomKeys.code k) (hP : HrkPreOld rt S σ m)
    (hS : 112 ≤ S) (h16 : (rspOf m).toNat % 16 = 8) (hga : WordAt m.dmem (Kraken.label! gaLabel).toBitVec 1 1)
    (hgs : WordAt m.dmem (gotAddr "getrandom") 8 (Kraken.label! "getrandom").toBitVec.toNat ∧
      NoWrap (gotAddr "getrandom") 8 ∧ ∀ i < 8, ¬ scratchRet m S (gotAddr "getrandom" + BitVec.ofNat 64 i))
    (hes : WordAt m.dmem (gotAddr "__errno_location") 8 (Kraken.label! "__errno_location").toBitVec.toNat ∧
      NoWrap (gotAddr "__errno_location") 8 ∧
      ∀ i < 8, ¬ scratchRet m S (gotAddr "__errno_location" + BitVec.ofNat 64 i))
    (hpw : WordAt m.dmem p 4 61 ∧ NoWrap p 4 ∧ ∀ i < 4, ¬ scratchRet m S (p + BitVec.ofNat 64 i))
    (hgr0 : (Kraken.label! "getrandom").toBitVec ≠ 0) (hfail : GetrandomFails) (herr : ErrnoAt p)
    (hpanic : Host.exe.directivesAtAddress (Kraken.label! panicFmt) = [])
    (hna : Host.exe.directivesAtAddress (retOf m) = []) {X : MachineState → Prop}
    (hX : ∀ st, X st → st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64) :
    ¬ Eventually (step1 Host.exe) X ⟨m, Kraken.label! hashmapRandomKeysLabel⟩ := by
  intro hP'
  have hQ := hrk_reach hp hP hS h16 hga hgs hes hpw hgr0 hfail herr
  have hne : rspOf m + 8#64 ≠ rspOf m - 112#64 := by bv_omega
  refine never (eventually_weaken _ _ (fun _ ↦ False) _ (fun t ht ↦ ?_) (meet hP' hQ))
  rcases ht with ⟨hx, hq'⟩ | ⟨⟨h1, h2, -⟩, hp'⟩
  · obtain ⟨h1, h2⟩ := hX _ hx
    have hq := eventually_stuck (by rw [h1]; exact hna) hq'
    exact hne (h2.symm.trans hq.2.1)
  · obtain ⟨-, h2'⟩ := hX _ (eventually_stuck (by rw [h1]; exact hpanic) hp')
    exact hne (h2'.symm.trans h2)

/-- **The old contract fails when the randomness source fails**: a conditional negative test. -/
theorem not_hashmapRandomKeysSpecOld (hp : Placed LinuxHashmapRandomKeys.code k) (hP : HrkPreOld rt S σ m)
    (hS : 112 ≤ S) (h16 : (rspOf m).toNat % 16 = 8) (hga : WordAt m.dmem (Kraken.label! gaLabel).toBitVec 1 1)
    (hgs : WordAt m.dmem (gotAddr "getrandom") 8 (Kraken.label! "getrandom").toBitVec.toNat ∧
      NoWrap (gotAddr "getrandom") 8 ∧ ∀ i < 8, ¬ scratchRet m S (gotAddr "getrandom" + BitVec.ofNat 64 i))
    (hes : WordAt m.dmem (gotAddr "__errno_location") 8 (Kraken.label! "__errno_location").toBitVec.toNat ∧
      NoWrap (gotAddr "__errno_location") 8 ∧
      ∀ i < 8, ¬ scratchRet m S (gotAddr "__errno_location" + BitVec.ofNat 64 i))
    (hpw : WordAt m.dmem p 4 61 ∧ NoWrap p 4 ∧ ∀ i < 4, ¬ scratchRet m S (p + BitVec.ofNat 64 i))
    (hgr0 : (Kraken.label! "getrandom").toBitVec ≠ 0) (hfail : GetrandomFails) (herr : ErrnoAt p)
    (hpanic : Host.exe.directivesAtAddress (Kraken.label! panicFmt) = [])
    (hna : Host.exe.directivesAtAddress (retOf m) = []) :
    ¬ HashmapRandomKeysSpecOld rt S :=
  fun h ↦ hrk_not_returns hp hP hS h16 hga hgs hes hpw hgr0 hfail herr hpanic hna
    (fun _ h' ↦ ⟨h'.1, h'.2.1⟩) (h σ m hP)

/-- **The failing source ends at the contract's own stop**: the state `hrk_reach` reaches is
`hrkSite46` (`panic_fmt` after `.LLinuxHashmapRandomKeys_46`), so the fixed contract
(`SpecOrStopIn AtHrkStop`) admits this run. -/
theorem hrk_envStop (hp : Placed LinuxHashmapRandomKeys.code k) (hP : HrkPreOld rt S σ m) (hS : 112 ≤ S)
    (h16 : (rspOf m).toNat % 16 = 8) (hga : WordAt m.dmem (Kraken.label! gaLabel).toBitVec 1 1)
    (hgs : WordAt m.dmem (gotAddr "getrandom") 8 (Kraken.label! "getrandom").toBitVec.toNat ∧
      NoWrap (gotAddr "getrandom") 8 ∧ ∀ i < 8, ¬ scratchRet m S (gotAddr "getrandom" + BitVec.ofNat 64 i))
    (hes : WordAt m.dmem (gotAddr "__errno_location") 8 (Kraken.label! "__errno_location").toBitVec.toNat ∧
      NoWrap (gotAddr "__errno_location") 8 ∧
      ∀ i < 8, ¬ scratchRet m S (gotAddr "__errno_location" + BitVec.ofNat 64 i))
    (hpw : WordAt m.dmem p 4 61 ∧ NoWrap p 4 ∧ ∀ i < 4, ¬ scratchRet m S (p + BitVec.ofNat 64 i))
    (hgr0 : (Kraken.label! "getrandom").toBitVec ≠ 0) (hfail : GetrandomFails) (herr : ErrnoAt p) :
    Eventually (step1 Host.exe) AtHrkStop ⟨m, Kraken.label! hashmapRandomKeysLabel⟩ := by
  have hl : Kraken.label! ".LLinuxHashmapRandomKeys_46" = Host.addrOf (k + 182) := hp.label (j := 182) rfl
  refine (hrk_reach hp hP hS h16 hga hgs hes hpw hgr0 hfail herr).mono fun t ⟨h1, _, h3⟩ ↦
    .inl ⟨h1, ?_⟩
  show retOf t.data = Kraken.label! ".LLinuxHashmapRandomKeys_46" - Int64.ofNat 0
  rw [h3, hl, show Int64.ofNat 0 = 0 from rfl, Int64.sub_zero]

end Run

/-- `hashmap_random_keys`' own stops are environmental stops (`envSites`). -/
theorem atEnvStop_of_atHrkStop [Kraken.Labels] {st : MachineState} (h : AtHrkStop st) :
    ProverAsm.Statement.AtEnvStop st := by
  rcases h with h | h
  · exact .inr ⟨hrkSite46, by simp [ProverAsm.Statement.envSites, hrkSite46], h⟩
  · exact .inr ⟨hrkSite41, by simp [ProverAsm.Statement.envSites, hrkSite41], h⟩

#guard_axioms hrk_reach
#guard_axioms not_hashmapRandomKeysSpecOld
#guard_axioms hrk_envStop

/-! ## The statics at the program's start -/

/-- At the program's start (`Fresh`: the image's bytes, `Rodata.lean`'s `proverData`) `hashmap_random_keys`'
statics are valid: both flags `1`, `DEVICE`'s `Once` word `3`. -/
theorem randomStatics_of_fresh [Kraken.Labels] {d : DataMem}
    (ha : ProverAsm.Statement.X64.Fresh d hrkAvail) (hi : ProverAsm.Statement.X64.Fresh d hrkInsecure)
    (hd : ProverAsm.Statement.X64.Fresh d hrkDevice) : RandomStatics d := by
  have at0 : ∀ (a : BitVec 64) (i : Nat), a + BitVec.ofNat 64 i = a + BitVec.ofNat 64 0 + BitVec.ofNat 64 (0 + i) :=
    fun a i ↦ by rw [add_ofNat_add, Nat.zero_add, Nat.zero_add]
  refine ⟨⟨1, Nat.le_refl 1, ?_⟩, ⟨1, Nat.le_refl 1, ?_⟩, .inl ?_⟩
  · have hr := ha (hrkAvail, [NativeRustcX64.BinaryBridge.RelroItem.bytes [1]])
      (List.mem_of_getElem? (i := 8) rfl) rfl 0 (by decide)
    refine wordAt_of_digits (by decide) fun i hi ↦ ?_
    rw [at0]
    refine (hr (0 + i) (by simp; omega)).trans ?_
    match i, hi with
    | 0, _ => rfl
  · have hr := hi (hrkInsecure, [NativeRustcX64.BinaryBridge.RelroItem.bytes [1]])
      (List.mem_of_getElem? (i := 9) rfl) rfl 0 (by decide)
    refine wordAt_of_digits (by decide) fun i hi ↦ ?_
    rw [at0]
    refine (hr (0 + i) (by simp; omega)).trans ?_
    match i, hi with
    | 0, _ => rfl
  · have hr := hd (hrkDevice, [NativeRustcX64.BinaryBridge.RelroItem.bytes [3, 0, 0, 0, 0, 0, 0, 0]])
      (List.mem_of_getElem? (i := 10) rfl) rfl 0 (by decide)
    refine wordAt_of_digits (by decide) fun i hi ↦ ?_
    rw [at0]
    refine (hr (0 + i) (by simp; omega)).trans ?_
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl

#guard_axioms randomStatics_of_fresh

end ProverAsm.Runtime.HashmapGap
