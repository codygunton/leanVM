module

public import Bridge.ProverAsm.Statement.Runtime.Pool
public import Bridge.ProverAsm.StatementX64.Image
public import ProverAsm.Runtime.GapRun
public import ProverAsm.Runtime.OncePreGap
public import ProverAsm.Runtime.TlsAccess
public import ProverX64V3Clmul.Calib.Run
public import ProverX64V3Clmul.KeccakGkr.Frame
public import Elf.X64.Sym
public import Elf.X64.Sym.LoadBytes
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Isa.OnceCall
public meta import Bridge.ProverX64V3Clmul.Code.Isa.OnceCall
public import Bridge.ProverX64V3Clmul.Code.Pool.ParallelPoolClosure0
public meta import Bridge.ProverX64V3Clmul.Code.Pool.ParallelPoolClosure0

/-!
# Check: the old `PoolInitSpec` admits `POOL`'s word `1`, from which the pinned setup waits for good

Untrusted. `PoolInitSpecOld` is `PoolInitSpec` (`Statement/Runtime/Pool.lean`) as it was at
f48870b882: it asks of `POOL`'s `Once` word only `PoolUninit` (not `0`), so the word `1` (running)
is admitted.

`not_poolInitSpecOld`: on a host where the pinned `OnceLock<&Pool>::initialize` and `Once::call` are
placed, no directive starts at `syscall`'s address (`Once::call`'s futex wait, `syscall(202, word,
FUTEX_WAIT_PRIVATE, 1, …)`, never returns: nothing else changes the word in the sequential view),
the environmental stop entries are no directive's either and not `syscall`'s address (`hstops`), from
any `m₀` meeting the runtime's precondition with `S ≥ 160`, `POOL`, `TOPOLOGY` and
`GLOBAL_PANIC_COUNT` as `PoolOk` says, and the `__errno_location` GOT slot mapped off the stack
(`OncePreGap.ErrnoSlot`), `PoolInitSpecOld rt S off` is false. The countermodel (`poolState`): `m₀`
with `POOL`'s word `1` and the return address `syscall`'s address. It meets the old precondition
(`pool_pre`). The setup finds the word not `0` and calls `Once::call` (`initW`); `Once::call`, from
`1`, sets `QUEUED` (`1 → 5`) and calls `syscall` through its GOT slot to wait (`waitW`), where the
machine stays (`pool_run`). Neither the return nor an environmental stop is reached. `pool_blocked`:
`PoolFresh` (word `3`) excludes it.

`hstops` makes this host one without the stop entries' code: it is not an `AllPlaced` host. The
claim is one countermodel under these named hypotheses, not a statement about the end statements'
hosts.
-/

namespace ProverAsm.Runtime.PoolGap

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Isa ProverX64V3Clmul.Pool
open ProverX64V3Clmul.KeccakGkr (scratchRet_iff toNat_add_of_lt)
open ProverX64V3Clmul.Calib (stackBelow_toNat frame_noWrap)
open ProverAsm.Runtime.Gap
open ProverAsm.Runtime.OncePreGap (ErrnoSlot envG entry_zero)

@[expose] public section

/-- `PoolInitSpec` at f48870b882. -/
def PoolInitSpecOld [Host] (rt : Runtime) (S off : Nat) : Prop :=
  ∀ σ T, SpecOrStopIn ProverAsm.Statement.AtEnvStop (Kraken.label! poolInitLabel)
    (fun m ↦ RtPre rt S σ m ∧ TopologyAt T m.dmem ∧ PoolUninit m.dmem ∧ NoPanic m.dmem ∧
      Mapped m.dmem (addrOf poolLabel) 16 ∧ NoWrap (addrOf poolLabel) 16 ∧
      (∀ p, InRange (addrOf poolLabel) 16 p → ¬ scratchRet m S p) ∧
      GotApart (addrOf poolLabel) 16)
    (fun m m' ↦ ∃ σ' p wp tbs, RtPost rt S σ σ' (InRange (addrOf poolLabel) 16) m m' ∧
      NoGift σ σ' m ∧ KeepsLive σ σ' ∧ PoolAt p wp T m'.dmem ∧
      (∀ q, PoolMem p wp T m'.dmem q →
        (σ.own q ∨ (m.dmem.get? q).isNone) ∧ ¬ σ'.own q ∧ ¬ scratchRet m S q) ∧
      PoolLive σ' p wp T m'.dmem ∧ WorkersFresh S σ σ' p wp T tbs off m m' ∧ HoleKept m m')

/-- **The host properties of the statics the countermodel needs** at `m₀`: `POOL`'s 16 bytes data
memory that does not wrap around, not the runtime's, off the stack, apart from the GOT slots and from
`__errno_location`'s; `TOPOLOGY` valid with `T` workers and no panic; `TOPOLOGY`'s and
`GLOBAL_PANIC_COUNT`'s bytes off `POOL` and off the stack. -/
def PoolOk [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (m₀ : MachineData) : Prop :=
  Mapped m₀.dmem (addrOf poolLabel) 16 ∧ NoWrap (addrOf poolLabel) 16 ∧
    (∀ p, InRange (addrOf poolLabel) 16 p → ¬ σ.own p ∧ ¬ scratchRet m₀ S p) ∧
    GotApart (addrOf poolLabel) 16 ∧
    (∀ i < 8, ¬ InRange (addrOf poolLabel) 16 (gotAddr "__errno_location" + BitVec.ofNat 64 i)) ∧
    TopologyAt T m₀.dmem ∧ NoPanic m₀.dmem ∧
    ∀ p, InRange (addrOf topologyLabel) 24 p ∨ InRange (addrOf globalPanicCountLabel) 8 p →
      ¬ InRange (addrOf poolLabel) 16 p ∧ ¬ scratchRet m₀ S p

/-- **The countermodel's entry**: `m₀` with `POOL`'s word (8 bytes from `8`) `1` and the return
address `syscall`'s. -/
def poolState [Kraken.Labels] (m₀ : MachineData) : MachineData :=
  { m₀ with
    dmem := (Mem.storeInt (Mem.storeInt m₀.dmem (addrOf poolLabel + 8#64) 8 (1#64).toInt)
      (rspOf m₀) 8 (Kraken.label! "syscall").toBitVec.toInt) }

/-- The setup's entry: region 0 its 48 bytes and the return address, region 1 `POOL`, its word known `1`. -/
def sInit : SState :=
  (init [56, 16] [(.rsp, .ptr 0 48)] [(poolLabel, 1)]).withKnownBytes 1 8 4 (.lit 1)

/-- `Once::call`'s entry from the setup: as `OncePreGap.sEntry`, RDX unknown, the word known `1`. -/
def sOnce : SState :=
  ({ init [120, 4, 8, 8] [(.rsp, .ptr 0 112), (.rdi, .ptr 1 0)]
      [("syscall@GOTPCREL", 2), ("__errno_location@GOTPCREL", 3)] with roRegions := [2, 3] }).withKnownBytes
    1 0 4 (.lit 1)

end

set_option Elab.async false

sym_walk initW := run ParallelPoolClosure0.code ParallelPoolClosure0.jumpTargets [] 0 sInit
sym_walk waitW := run OnceCall.code OnceCall.jumpTargets [] 0 sOnce

public section

theorem initW_eq : run ParallelPoolClosure0.code ParallelPoolClosure0.jumpTargets [] 0 sInit =
    some [⟨[], initW.S0, .call onceCallLabel 17⟩] := initW

theorem waitW_eq : run OnceCall.code OnceCall.jumpTargets [] 0 sOnce =
    some [⟨[], waitW.S0, .callAt (.load 2 0 8) 63⟩] := waitW

theorem initW_rsp : initW.S0.reg .rsp = some (.ptr 0 0) := by decide
theorem initW_rdi : initW.S0.reg .rdi = some (mkAdd64 (.label poolLabel) (.lit 8)) := by decide
theorem initW_mem : ∀ w ∈ initW.S0.mem, w.r = 0 ∧ w.off + w.n ≤ 56 := by decide
theorem waitW_rsp : waitW.S0.reg .rsp = some (.ptr 0 0) := by decide
theorem pool_entry_zero : ParallelPoolClosure0.entryOffset = 0 := by decide +kernel

/-! ## The countermodel's state -/

section State

variable [Kraken.Labels] {rt : Runtime} {S T : Nat} {σ : RtState} {m₀ : MachineData}

theorem pool_retOf : retOf (poolState m₀) = Kraken.label! "syscall" :=
  (retOf_of_loadInt (loadInt_storeInt_self _ _ _)).trans (Int64.ofBitVec_toBitVec _)

theorem pool_kept : Kept m₀.dmem (poolState m₀).dmem := fun p h ↦
  kept_storeInt _ _ _ p (kept_storeInt _ _ _ p h)

variable (h0 : RtPre rt S σ m₀) (hpo : PoolOk S σ T m₀)
include h0 hpo

theorem pool_nums :
    (rspOf m₀).toNat + 8 ≤ 2 ^ 64 ∧ (addrOf poolLabel).toNat + 16 ≤ 2 ^ 64 ∧
      (addrOf poolLabel + 8#64).toNat = (addrOf poolLabel).toNat + 8 ∧
      ∀ q, InRange (addrOf poolLabel) 16 q → q.toNat + S < (rspOf m₀).toNat ∨ (rspOf m₀).toNat + 8 ≤ q.toNat := by
  obtain ⟨hR, htop, -⟩ := h0.1
  obtain ⟨-, hnw, hoff, -⟩ := hpo
  refine ⟨htop, hnw, toNat_add_of_lt (by unfold NoWrap at hnw; omega), fun q hq ↦ ?_⟩
  have := (hoff q hq).2
  rw [scratchRet_iff hR htop] at this
  omega

/-- The word's 8 bytes from `POOL + 8`: `1`'s. -/
theorem pool_word_byte {i : Nat} (hi : i < 8) :
    (poolState m₀).dmem.get? (addrOf poolLabel + 8#64 + BitVec.ofNat 64 i) =
      some (UInt8.ofNat ((1#64).toNat / 2 ^ (8 * i))) := by
  obtain ⟨htop, hnw, h8, hap⟩ := pool_nums h0 hpo
  have hq : (addrOf poolLabel + 8#64 + BitVec.ofNat 64 i).toNat = (addrOf poolLabel).toNat + 8 + i := by
    rw [toNat_add_of_lt (by omega), h8]
  have hin : InRange (addrOf poolLabel) 16 (addrOf poolLabel + 8#64 + BitVec.ofNat 64 i) := by
    rw [inRange_iff hnw, hq]; omega
  show (Mem.storeInt _ (rspOf m₀) 8 _).get? _ = _
  rw [get?_storeInt_out (by rw [inRange_iff htop, hq]; have := hap _ hin; rw [hq] at this; omega)]
  exact get?_of_loadInt (loadInt_storeInt_self _ _ _) hi

/-- The countermodel changes only `POOL`'s word and the return address. -/
theorem pool_same : SameOutside m₀.dmem (poolState m₀).dmem
    (fun p ↦ InRange (addrOf poolLabel) 16 p ∨ InRange (rspOf m₀) 8 p) := by
  obtain ⟨htop, hnw, h8, -⟩ := pool_nums h0 hpo
  intro p hp
  rw [not_or, inRange_iff hnw, inRange_iff htop] at hp
  show (Mem.storeInt (Mem.storeInt m₀.dmem _ 8 _) _ 8 _).get? p = _
  rw [get?_storeInt_out (by rw [inRange_iff htop]; omega),
    get?_storeInt_out (by rw [inRange_iff (by omega), h8]; omega)]

/-- A word apart from what the countermodel changes is kept. -/
theorem pool_keep_word {a : BitVec 64} {n v : Nat} (hw : WordAt m₀.dmem a n v)
    (hoff : ∀ i < n, ¬ InRange (addrOf poolLabel) 16 (a + BitVec.ofNat 64 i) ∧
      ¬ scratchRet m₀ S (a + BitVec.ofNat 64 i)) :
    WordAt (poolState m₀).dmem a n v := by
  obtain ⟨hR, htop, -⟩ := h0.1
  refine hw.of_agree fun i hi ↦ pool_same h0 hpo _ fun h ↦ ?_
  rcases h with h | h
  · exact (hoff i hi).1 h
  · refine (hoff i hi).2 ?_
    rw [inRange_iff htop] at h
    rw [scratchRet_iff hR htop]; omega

/-- **The countermodel meets the old precondition.** -/
theorem pool_pre :
    RtPre rt S σ (poolState m₀) ∧ TopologyAt T (poolState m₀).dmem ∧ PoolUninit (poolState m₀).dmem ∧
      NoPanic (poolState m₀).dmem ∧ Mapped (poolState m₀).dmem (addrOf poolLabel) 16 ∧
      NoWrap (addrOf poolLabel) 16 ∧
      (∀ p, InRange (addrOf poolLabel) 16 p → ¬ scratchRet (poolState m₀) S p) ∧
      GotApart (addrOf poolLabel) 16 := by
  obtain ⟨hR, htop, -⟩ := h0.1
  have hpo' := hpo
  obtain ⟨hmap, hnw, hoff, hga, -, ⟨perf, eff, hp, he, hw, hT⟩, hnp, hsep⟩ := hpo'
  have hret : ∀ q, InRange (rspOf m₀) 8 q → scratchRet m₀ S q := fun q hq ↦ by
    rw [inRange_iff htop] at hq; rw [scratchRet_iff hR htop]; omega
  have hsepT : ∀ (o n : Nat) (a : BitVec 64), o + n ≤ 24 → a = addrOf topologyLabel + BitVec.ofNat 64 o →
      ∀ i < n, ¬ InRange (addrOf poolLabel) 16 (a + BitVec.ofNat 64 i) ∧
        ¬ scratchRet m₀ S (a + BitVec.ofNat 64 i) := fun o n a hon ha i hi ↦ by
    refine hsep _ (.inl ?_)
    rw [ha, add_ofNat_add]
    unfold InRange
    rw [toNat_add_ofNat_sub _ (by omega)]
    omega
  refine ⟨rtPre_of_writes h0 rfl pool_kept (pool_same h0 hpo) (fun p hp' ↦ ?_) fun l hl i hi hw' ↦ ?_,
    ⟨perf, eff, pool_keep_word h0 hpo hp (hsepT 0 8 _ (by omega) (by rw [BitVec.add_zero])),
      pool_keep_word h0 hpo he (hsepT 8 8 _ (by omega) rfl),
      pool_keep_word h0 hpo hw (hsepT 16 4 _ (by omega) rfl), hT⟩,
    ⟨1, wordAt_of_digits (by decide) fun i hi ↦ by rw [pool_word_byte h0 hpo (by omega), Nat.pow_mul]; rfl,
      by decide⟩,
    pool_keep_word h0 hpo hnp fun i hi ↦ hsep _ (.inr (by
      unfold InRange; rw [toNat_add_ofNat_sub _ (by omega)]; omega)),
    fun i hi ↦ pool_kept _ (hmap i hi), hnw, fun p hp' ↦ (hoff p hp').2, hga⟩
  · rcases hp' with hp' | hp'
    · exact (hoff p hp').1
    · exact h0.2.2.2.1 p (hret p hp')
  · rcases hw' with hw' | hw'
    · exact hga l hl i hi hw'
    · exact h0.2.2.2.2.2 l hl i hi (hret _ hw')

/-- **`PoolFresh` excludes the countermodel**: its word is `1`, not `3`. -/
theorem pool_blocked : ¬ PoolFresh S σ (poolState m₀) := by
  rintro ⟨hw, -⟩
  have h1 : WordAt (poolState m₀).dmem (addrOf poolLabel + 8#64) 4 1 :=
    wordAt_of_digits (by decide) fun i hi ↦ by rw [pool_word_byte h0 hpo (by omega), Nat.pow_mul]; rfl
  exact absurd (hw.2.symm.trans h1.2) (by decide)

end State

/-! ## The run -/

section Run

variable [Host] {k1 k2 : Nat} {rt : Runtime} {S T : Nat} {σ : RtState} {m₀ : MachineData}

/-- **From the countermodel's entry the pinned setup reaches `syscall`'s futex wait**, with RSP 160
below the entry's: the word `1` is not `0`, so it calls `Once::call`, which sets `QUEUED` and calls
`syscall` through its GOT slot. -/
theorem pool_run (hp1 : Placed ParallelPoolClosure0.code k1) (hp2 : Placed OnceCall.code k2)
    (h0 : RtPre rt S σ m₀) (hS : 160 ≤ S) (hpo : PoolOk S σ T m₀) (hen : ErrnoSlot S m₀) :
    Eventually (step1 Host.exe)
      (fun t ↦ t.pc = Kraken.label! "syscall" ∧ rspOf t.data = rspOf m₀ - 160#64)
      ⟨poolState m₀, Kraken.label! poolInitLabel⟩ := by
  obtain ⟨hR, htop, -⟩ := h0.1
  obtain ⟨-, hnw, h8, -⟩ := pool_nums h0 hpo
  have hpre := pool_pre h0 hpo
  have hrt := hpre.1
  have hsys : "syscall" ∈ runtimeSyms := by simp [runtimeSyms]
  have hgs := hrt.2.2.2.2.1.1 "syscall" hsys
  have hgs0 := h0.2.2.2.2.1.1 "syscall" hsys
  have hgo := h0.2.2.2.2.2
  have hpoolOff : ∀ q, InRange (addrOf poolLabel) 16 q → ¬ scratchRet m₀ S q := fun q hq ↦ (hpo.2.2.1 q hq).2
  have hsub1 : ∀ q, InRange (addrOf poolLabel + 8#64) 4 q → InRange (addrOf poolLabel) 16 q := fun q hq ↦ by
    rw [inRange_iff (by rw [h8]; omega), h8] at hq; rw [inRange_iff hnw]; omega
  have hw8 : ∀ i < 4, InRange (addrOf poolLabel + 8#64) 4 (addrOf poolLabel + 8#64 + BitVec.ofNat 64 i) :=
    fun i hi ↦ by unfold InRange; rw [toNat_add_ofNat_sub _ (by omega)]; exact hi
  -- The setup's walk, to its call of `Once::call`.
  have hst48 : StackOk (poolState m₀) 48 := stackOk_down hrt.1 (by omega)
  have hB : (stackBelow (poolState m₀) 48).toNat = (rspOf m₀).toNat - 48 := stackBelow_toNat (by show 48 ≤ (rspOf m₀).toNat; omega)
  have hstk1 : ∀ q, InRange (stackBelow (poolState m₀) 48) 56 q → scratchRet m₀ S q := fun q hq ↦ by
    rw [inRange_iff (by rw [hB]; omega), hB] at hq; rw [scratchRet_iff hR htop]; omega
  let env1 := Env.ofMachine (poolState m₀) [(stackBelow (poolState m₀) 48, 56), (addrOf poolLabel, 16)]
    (fun _ ↦ 0) (Host.addrOf (k1 + 17)).toBitVec
  have hwf1 : env1.WF := by
    refine Env.wf_of ⟨⟨hst48.2.2, frame_noWrap hst48⟩, ⟨hpre.2.2.2.2.1, hnw⟩, trivial⟩
      (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
    rw [List.mem_singleton] at he; subst he
    show Apart (stackBelow (poolState m₀) 48) 56 (addrOf poolLabel) 16
    exact apart_of_no_byte (by decide) (by rw [hB]; omega) fun i hi hin ↦
      hpoolOff _ (by unfold InRange; rw [toNat_add_ofNat_sub _ (by omega)]; exact hi) (hstk1 _ hin)
  have hm10 : Match env1 (init [56, 16] [(.rsp, .ptr 0 48)] [(poolLabel, 1)]) (poolState m₀) := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    show rspOf (poolState m₀) = stackBelow (poolState m₀) 48 + BitVec.ofInt 64 48
    rw [show BitVec.ofInt 64 48 = 48#64 by decide]
    exact (BitVec.sub_add_cancel _ _).symm
  have hm1 : Match env1 sInit (poolState m₀) := hm10.withKnownBytes fun i hi ↦ by
    show (poolState m₀).dmem.get? (addrOf poolLabel + BitVec.ofNat 64 (8 + i)) =
      some (UInt8.ofNat ((1#64).toNat / 2 ^ (8 * i)))
    rw [← add_ofNat_add]
    exact pool_word_byte h0 hpo (by omega)
  rw [show poolInitLabel = ParallelPoolClosure0.entryLabel from rfl,
    hp1.label ParallelPoolClosure0.entry_at, pool_entry_zero]
  refine walk_cases (env := env1) (st := ⟨poolState m₀, Host.addrOf (k1 + 0)⟩) hp1 initW_eq hwf1.toWFRo
    (fun lf hlf ↦ by rw [List.mem_singleton] at hlf; subst hlf; rfl) rfl hm1 fun lf hlf st h ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm1', -, hpc1⟩ := h
  -- At `Once::call`'s entry.
  have hrspd : rspOf st.data = rspOf m₀ - 48#64 := by
    show st.data.regs.get64 .rsp = _
    rw [hm1'.regs .rsp _ initW_rsp]
    show stackBelow (poolState m₀) 48 + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]; rfl
  have hrdid : reg st.data .rdi = addrOf poolLabel + 8#64 := by
    show st.data.regs.get64 .rdi = _
    rw [hm1'.regs .rdi _ initW_rdi, eval_mkAdd64]; rfl
  have hout : ∀ q, ¬ InRange (stackBelow (poolState m₀) 48) 56 q →
      st.data.dmem.get? q = (poolState m₀).dmem.get? q := fun q hq ↦
    hm1'.get?_mem0 hwf1 fun ⟨w, hw, b, sz, hb, hb1, hb2⟩ ↦ by
      obtain ⟨hr0, hn⟩ := initW_mem w hw
      rw [hr0] at hb; cases hb
      exact hq (by rw [inRange_iff (by rw [hB]; omega)]; omega)
  have hkd : Kept (poolState m₀).dmem st.data.dmem := hm1'.kept hwf1
  have hd48 : (rspOf st.data).toNat = (rspOf m₀).toNat - 48 := by rw [hrspd]; exact ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega)
  have hd112 : (rspOf st.data - 112#64).toNat = (rspOf m₀).toNat - 160 := by
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [hd48]; omega), hd48]; omega
  have hin0 : ∀ q, InRange (rspOf st.data - 112#64) 120 q → scratchRet m₀ S q := fun q hq ↦ by
    rw [inRange_iff (by rw [hd112]; omega), hd112] at hq; rw [scratchRet_iff hR htop]; omega
  have hst160 : StackOk (poolState m₀) 160 := stackOk_down hrt.1 hS
  have hmap0 : Mapped st.data.dmem (rspOf st.data - 112#64) 120 := fun i hi ↦ by
    have heq : rspOf st.data - 112#64 + BitVec.ofNat 64 i = rspOf m₀ - BitVec.ofNat 64 160 + BitVec.ofNat 64 i := by
      rw [hrspd]; bv_omega
    rw [heq]; exact hkd _ (hst160.2.2 i (by omega))
  have hmap1 : Mapped st.data.dmem (reg st.data .rdi) 4 := fun i hi ↦ by
    rw [hrdid, add_ofNat_add]; exact hkd _ (hpre.2.2.2.2.1 _ (by omega))
  have a01 : Apart (rspOf st.data - 112#64) 120 (reg st.data .rdi) 4 :=
    apart_of_no_byte (by decide) (by rw [hd112]; omega) fun i hi hin ↦
      hpoolOff _ (hsub1 _ (by rw [← hrdid]; unfold InRange; rw [toNat_add_ofNat_sub _ (by omega)]; exact hi))
        (hin0 _ hin)
  have a0s : Apart (rspOf st.data - 112#64) 120 (gotAddr "syscall") 8 :=
    apart_of_no_byte (by decide) (by rw [hd112]; omega) fun i hi hin ↦ hgo _ hsys i hi (hin0 _ hin)
  have a0e : Apart (rspOf st.data - 112#64) 120 (gotAddr "__errno_location") 8 :=
    apart_of_no_byte (by decide) (by rw [hd112]; omega) fun i hi hin ↦ hen.2.2 i hi (hin0 _ hin)
  have a1s : Apart (reg st.data .rdi) 4 (gotAddr "syscall") 8 :=
    apart_of_no_byte (by decide) (by rw [hrdid, h8]; omega) fun i hi hin ↦
      hpo.2.2.2.1 _ hsys i hi (hsub1 _ (by rwa [← hrdid]))
  have a1e : Apart (reg st.data .rdi) 4 (gotAddr "__errno_location") 8 :=
    apart_of_no_byte (by decide) (by rw [hrdid, h8]; omega) fun i hi hin ↦
      hpo.2.2.2.2.1 i hi (hsub1 _ (by rwa [← hrdid]))
  let env2 := envG st.data (Host.addrOf (k2 + 63)).toBitVec
  have hwf2 : env2.WFRo := by
    refine Env.wf_of_ro ⟨⟨hmap0, by show _ + 120 ≤ 2 ^ 64; rw [hd112]; omega⟩,
      ⟨hmap1, by show _ + 4 ≤ 2 ^ 64; rw [hrdid, h8]; omega⟩,
      ⟨fun i hi ↦ hkd _ (hgs.1.1 i hi), hgs.2.1⟩,
      ⟨fun i hi ↦ hkd _ (pool_kept _ (hen.1 i hi)), hen.2.1⟩, trivial⟩ ?_
    intro r r' b b' n n' hro hne hb hb'
    match r, r', hb, hb' with
    | 0, 0, _, _ => exact absurd rfl hne
    | 0, 1, hb, hb' => cases hb; cases hb'; exact a01
    | 0, 2, hb, hb' => cases hb; cases hb'; exact a0s
    | 0, 3, hb, hb' => cases hb; cases hb'; exact a0e
    | 1, 0, hb, hb' => cases hb; cases hb'; exact Or.symm a01
    | 1, 1, _, _ => exact absurd rfl hne
    | 1, 2, hb, hb' => cases hb; cases hb'; exact a1s
    | 1, 3, hb, hb' => cases hb; cases hb'; exact a1e
    | 0, _ + 4, _, hb' => nomatch hb'
    | 1, _ + 4, _, hb' => nomatch hb'
    | 2, _, _, _ => exact (hro (show 2 ∈ [2, 3] by decide)).elim
    | 3, _, _, _ => exact (hro (show 3 ∈ [2, 3] by decide)).elim
    | _ + 4, _, hb, _ => nomatch hb
  have hm20 : Match env2 { init [120, 4, 8, 8] [(.rsp, .ptr 0 112), (.rdi, .ptr 1 0)]
      [("syscall@GOTPCREL", 2), ("__errno_location@GOTPCREL", 3)] with roRegions := [2, 3] } st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨?_, ?_, trivial⟩ trivial
      trivial
    · show rspOf st.data = (rspOf st.data - 112#64) + BitVec.ofInt 64 112
      rw [show BitVec.ofInt 64 112 = 112#64 by decide, BitVec.sub_add_cancel]
    · show reg st.data .rdi = reg st.data .rdi + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
    · show gotAddr "syscall" = _
      rw [gotAddr, show gotLabel "syscall" = "syscall@GOTPCREL" by decide]
    · show gotAddr "__errno_location" = _
      rw [gotAddr, show gotLabel "__errno_location" = "__errno_location@GOTPCREL" by decide]
  have hm2 : Match env2 sOnce st.data := hm20.withKnownBytes fun i hi ↦ by
    show st.data.dmem.get? (reg st.data .rdi + BitVec.ofNat 64 (0 + i)) =
      some (UInt8.ofNat ((1#64).toNat / 2 ^ (8 * i)))
    rw [Nat.zero_add, hrdid, hout _ fun hin ↦ hpoolOff _ (hsub1 _ (hw8 i hi)) (hstk1 _ hin)]
    exact pool_word_byte h0 hpo (by omega)
  have hpcO : st.pc = Host.addrOf (k2 + 0) := by
    rw [hpc1.1, show onceCallLabel = OnceCall.entryLabel from rfl, hp2.label OnceCall.entry_at, entry_zero]
  refine walk_cases (env := env2) (st := st) hp2 waitW_eq hwf2
    (fun lf hlf ↦ by rw [List.mem_singleton] at hlf; subst hlf; rfl) hpcO hm2 fun lf hlf st2 h2 ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm2', -, hpc2⟩ := h2
  refine .done _ ⟨?_, ?_⟩
  · rw [hpc2.1]
    show Int64.ofBitVec (env2.load 2 0 8) = _
    have hw : WordAt env2.mem0 (env2.base 2 + BitVec.ofNat 64 0) 8 (Kraken.label! "syscall").toBitVec.toNat := by
      show WordAt st.data.dmem (gotAddr "syscall" + 0#64) 8 _
      rw [BitVec.add_zero]
      exact hgs.1.of_agree fun i hi ↦ hout _ fun hin ↦ hgo _ hsys i hi (hstk1 _ hin)
    rw [load_wordAt hw, BitVec.ofNat_toNat, BitVec.setWidth_eq, Int64.ofBitVec_toBitVec]
  · show st2.data.regs.get64 .rsp = _
    rw [hm2'.regs .rsp _ waitW_rsp]
    show (rspOf st.data - 112#64) + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero, hrspd]
    bv_omega

/-- **The old contract fails for the pinned setup**, on a host as the named hypotheses say: from
`POOL`'s word `1` the setup waits in `syscall` for good, and reaches neither its return nor an
environmental stop. -/
theorem not_poolInitSpecOld {off : Nat} (hp1 : Placed ParallelPoolClosure0.code k1)
    (hp2 : Placed OnceCall.code k2)
    (hna : Host.exe.directivesAtAddress (Kraken.label! "syscall") = [])
    (hstops : ∀ st, ProverAsm.Statement.AtEnvStop st →
      Host.exe.directivesAtAddress st.pc = [] ∧ st.pc ≠ Kraken.label! "syscall")
    (h0 : RtPre rt S σ m₀) (hS : 160 ≤ S) (hpo : PoolOk S σ T m₀) (hen : ErrnoSlot S m₀) :
    ¬ PoolInitSpecOld rt S off := by
  intro hspec
  have hP := hspec σ T (poolState m₀) (pool_pre h0 hpo)
  have hQ := pool_run hp1 hp2 h0 hS hpo hen
  have hne : rspOf m₀ + 8#64 ≠ rspOf m₀ - 160#64 := by bv_omega
  refine never (eventually_weaken _ _ (fun _ ↦ False) _ (fun t h ↦ ?_) (meet hP hQ))
  rcases h with ⟨hp', hq'⟩ | ⟨hq', hp'⟩
  · rcases hp' with ⟨h1, h2, -⟩ | hst
    · have hq := eventually_stuck (by rw [h1, pool_retOf]; exact hna) hq'
      exact hne (h2.symm.trans hq.2)
    · obtain ⟨hdead, hne'⟩ := hstops t hst
      exact hne' (eventually_stuck hdead hq').1
  · rcases eventually_stuck (by rw [hq'.1]; exact hna) hp' with ⟨-, h2, -⟩ | hst
    · exact hne (h2.symm.trans hq'.2)
    · exact (hstops t hst).2 hq'.1

end Run

/-! ## The fresh words at the callers

`StaticsOk` (the end statements' state at an entry and between calls) gives `POOL` either fresh
(`PoolUninit ∧ Fresh d poolLabel`) or between two dispatches (`PoolReady`, its word `0`: the
dispatch's fast path then does not call the setup). A `Fresh` `POOL` is the image's bytes, whose word
is `3` (`poolWord_of_fresh`): the value `PoolFresh` asks, not merely "not `0`". Likewise a `Fresh`
`TOPOLOGY` holds the word `3` that `TopoReady`'s fresh branch asks (`topoWord_of_fresh`). The vtables'
`call_mut` words (`RelroAt` of `proverRelro`) and the separations are not derived here. -/

/-- A `Fresh` `POOL` holds the `Once` word `3` (`Rodata.lean`'s `proverData`). -/
theorem poolWord_of_fresh [Kraken.Labels] {d : DataMem} (h : ProverAsm.Statement.X64.Fresh d poolLabel) :
    WordAt d (addrOf poolLabel + 8#64) 4 3 := by
  have hr := h (poolLabel, [NativeRustcX64.BinaryBridge.RelroItem.bytes [0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0]])
    (List.mem_of_getElem? (i := 4) rfl) rfl 0 (by decide)
  refine wordAt_of_digits (by decide) fun i hi ↦ ?_
  have hb := hr (8 + i) (by simp; omega)
  rw [show addrOf poolLabel + 8#64 + BitVec.ofNat 64 i =
      (Kraken.label! poolLabel).toBitVec + BitVec.ofNat 64 0 + BitVec.ofNat 64 (8 + i) by
    rw [add_ofNat_add, add_ofNat_add, Nat.zero_add]; rfl]
  refine hb.trans ?_
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

/-- A `Fresh` `TOPOLOGY` holds the `Once` word `3`. -/
theorem topoWord_of_fresh [Kraken.Labels] {d : DataMem} (h : ProverAsm.Statement.X64.Fresh d topologyLabel) :
    WordAt d (addrOf topologyLabel + 16#64) 4 3 := by
  have hr := h (topologyLabel, [NativeRustcX64.BinaryBridge.RelroItem.bytes
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0]])
    (List.mem_of_getElem? (i := 1) rfl) rfl 0 (by decide)
  refine wordAt_of_digits (by decide) fun i hi ↦ ?_
  have hb := hr (16 + i) (by simp; omega)
  rw [show addrOf topologyLabel + 16#64 + BitVec.ofNat 64 i =
      (Kraken.label! topologyLabel).toBitVec + BitVec.ofNat 64 0 + BitVec.ofNat 64 (16 + i) by
    rw [add_ofNat_add, add_ofNat_add, Nat.zero_add]; rfl]
  refine hb.trans ?_
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

/-- The new contract asks more of its entry: the old one implies it. -/
theorem poolInitSpec_of_old [Host] {rt : Runtime} {S off : Nat} (h : PoolInitSpecOld rt S off) :
    PoolInitSpec rt S off := by
  intro σ T m hm
  obtain ⟨a, t, ⟨hw, -⟩, np, mp, nw, ns, ga, -⟩ := hm
  exact h σ T m ⟨a, t, ⟨3, hw, by decide⟩, np, mp, nw, ns, ga⟩

end

end ProverAsm.Runtime.PoolGap
