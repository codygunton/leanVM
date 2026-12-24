module

public import Bridge.ProverAsm.Statement.Runtime.Pool
public import ProverAsm.Runtime.GapRun
public import ProverAsm.Runtime.LibcWitness.Common
public import ProverAsm.Runtime.TlsAccess
public import ProverX64V3Clmul.Calib.Run
public import ProverX64V3Clmul.KeccakGkr.Frame
public import Elf.X64.Sym
public import Elf.X64.Sym.LoadBytes
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyTopologyClosure0
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyTopologyClosure0

/-!
# Check: the old `TopologyInitSpec` admits an entry the pinned `OnceLock<Topology>::initialize` never meets its post from

Untrusted. `TopologyInitSpecOld` is `TopologyInitSpec` (`Statement/Runtime/Pool.lean`) as it was at
f48870b882: its precondition states of `TOPOLOGY` only that it is mapped, does not wrap, is off the
scratch stack and apart from the GOT slots.

`not_topologyInitSpecOld`: on a host where the pinned `initialize` is placed (`Placed`) and some
address `a` starts no directive, from any `m₀` meeting the runtime's precondition at `S` with
`TOPOLOGY`'s 24 bytes mapped, not wrapping, not the runtime's, off the stack and apart from the GOT
slots (`TopoOk`), `TopologyInitSpecOld rt S` is false. The countermodel (`topoState`): `m₀` with
`TOPOLOGY`'s 24 bytes `0` (the `Once` word `0`, "complete", over the counts `0` and `0`) and the
return address `a`. It meets the old precondition (`topo_pre`). The code tests the word, finds `0`
and returns at once (`topo_run`, one walk), to `a`, where the machine stays with memory unchanged; so
`TopologyAt` (which needs `1 ≤ perf + eff`) never holds there (`topo_not_at`), and the post is never
reached. Not a claim about every host, nor about the end statements.

The image's `TOPOLOGY` is not this state: its word is `3` (`Rodata.lean`'s `proverData`), so the
fix asks for that fresh word, with the vtable's `call_mut` word, or a completed valid `TopologyAt`
(`TopoReady`); `topo_blocked` shows it excludes the countermodel.
-/

namespace ProverAsm.Runtime.TopologyGap

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Pool
open ProverX64V3Clmul.KeccakGkr (scratchRet_iff toNat_add_of_lt)
open ProverX64V3Clmul.Calib (frameEnv frame_noWrap load_ret stackBelow_toNat)
open ProverAsm.Runtime.Gap

@[expose] public section

/-- `TopologyInitSpec` at f48870b882. -/
def TopologyInitSpecOld [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! topologyInitLabel)
    (fun m ↦ RtPre rt S σ m ∧ Mapped m.dmem (addrOf topologyLabel) 24 ∧
      NoWrap (addrOf topologyLabel) 24 ∧
      (∀ p, InRange (addrOf topologyLabel) 24 p → ¬ scratchRet m S p) ∧
      GotApart (addrOf topologyLabel) 24)
    (fun m m' ↦ ∃ σ' T, RtPost rt S σ σ' (InRange (addrOf topologyLabel) 24) m m' ∧
      NoGift σ σ' m ∧ KeepsLive σ σ' ∧ TopologyAt T m'.dmem ∧ HoleKept m m')

/-- **The host properties the countermodel needs** of `TOPOLOGY` at `m₀`: its 24 bytes are data
memory that does not wrap around, not the runtime's, off the stack, apart from the GOT slots. (The end
statements' `ImageSafe` and `ImageApart` give such facts for the image's statics; here they are
hypotheses.) -/
def TopoOk [Kraken.Labels] (S : Nat) (σ : RtState) (m₀ : MachineData) : Prop :=
  Mapped m₀.dmem (addrOf topologyLabel) 24 ∧ NoWrap (addrOf topologyLabel) 24 ∧
    (∀ p, InRange (addrOf topologyLabel) 24 p → ¬ σ.own p ∧ ¬ scratchRet m₀ S p) ∧
    GotApart (addrOf topologyLabel) 24

/-- `TOPOLOGY`'s first 8 bytes `0`. -/
def tmem1 [Kraken.Labels] (m₀ : MachineData) : DataMem :=
  Mem.storeInt m₀.dmem (addrOf topologyLabel) 8 (0#64).toInt

/-- Then the next 8. -/
def tmem2 [Kraken.Labels] (m₀ : MachineData) : DataMem :=
  Mem.storeInt (tmem1 m₀) (addrOf topologyLabel + 8#64) 8 (0#64).toInt

/-- Then the last 8 (the `Once` word and its padding). -/
def tmem3 [Kraken.Labels] (m₀ : MachineData) : DataMem :=
  Mem.storeInt (tmem2 m₀) (addrOf topologyLabel + 16#64) 8 (0#64).toInt

/-- **The countermodel's entry**: `m₀` with `TOPOLOGY`'s 24 bytes `0` and the return address `a`. -/
def topoState [Kraken.Labels] (m₀ : MachineData) (a : Int64) : MachineData :=
  { m₀ with dmem := Mem.storeInt (tmem3 m₀) (rspOf m₀) 8 a.toBitVec.toInt }

/-- The walk's entry state: region 0 the return address, region 1 `TOPOLOGY`, its word known `0`. -/
def sTopo : SState :=
  (init [8, 24] [(.rsp, .ptr 0 0)] [(topologyLabel, 1)]).withKnownBytes 1 16 4 (.lit 0)

end

set_option Elab.async false

sym_walk topoW := run TopologyTopologyClosure0.code TopologyTopologyClosure0.jumpTargets [] 0 sTopo

public section

theorem topoW_eq : run TopologyTopologyClosure0.code TopologyTopologyClosure0.jumpTargets [] 0 sTopo =
    some [⟨[], topoW.S0, .ret (.load 0 0 8)⟩] := topoW

theorem topoW_mem : topoW.S0.mem = [] := by decide

theorem topo_entry_zero : TopologyTopologyClosure0.entryOffset = 0 := by decide +kernel

section State

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {m₀ : MachineData} {a : Int64}

theorem topo_rsp : rspOf (topoState m₀ a) = rspOf m₀ := rfl

theorem topo_retOf : retOf (topoState m₀ a) = a :=
  (retOf_of_loadInt (loadInt_storeInt_self _ _ _)).trans (Int64.ofBitVec_toBitVec _)

theorem topo_kept : Kept m₀.dmem (topoState m₀ a).dmem := fun p h ↦
  kept_storeInt _ _ _ p (kept_storeInt _ _ _ p (kept_storeInt _ _ _ p (kept_storeInt _ _ _ p h)))

variable (h0 : RtPre rt S σ m₀) (ht : TopoOk S σ m₀)
include h0 ht

/-- The return address's bytes and `TOPOLOGY`'s, as numbers: apart. -/
theorem topo_nums :
    (rspOf m₀).toNat + 8 ≤ 2 ^ 64 ∧ (addrOf topologyLabel).toNat + 24 ≤ 2 ^ 64 ∧
      ((addrOf topologyLabel).toNat + 24 ≤ (rspOf m₀).toNat ∨
        (rspOf m₀).toNat + 8 ≤ (addrOf topologyLabel).toNat) := by
  obtain ⟨hR, htop, -⟩ := h0.1
  obtain ⟨-, hnw, hoff, -⟩ := ht
  refine ⟨htop, hnw, ?_⟩
  refine Classical.byContradiction fun hc ↦ ?_
  by_cases hle : (addrOf topologyLabel).toNat ≤ (rspOf m₀).toNat
  · refine (hoff (rspOf m₀) ((inRange_iff hnw).2 (by omega))).2 ((scratchRet_iff hR htop).2 (by omega))
  · refine (hoff (addrOf topologyLabel) ((inRange_iff hnw).2 (by omega))).2
      ((scratchRet_iff hR htop).2 (by omega))

/-- The countermodel changes only `TOPOLOGY` and the return address. -/
theorem topo_same : SameOutside m₀.dmem (topoState m₀ a).dmem
    (fun p ↦ InRange (addrOf topologyLabel) 24 p ∨ InRange (rspOf m₀) 8 p) := by
  obtain ⟨hr, ht24, hap⟩ := topo_nums h0 ht
  have e8 : (addrOf topologyLabel + 8#64).toNat = (addrOf topologyLabel).toNat + 8 := toNat_add_of_lt (by omega)
  have e16 : (addrOf topologyLabel + 16#64).toNat = (addrOf topologyLabel).toNat + 16 :=
    toNat_add_of_lt (by omega)
  intro p hp
  rw [not_or, inRange_iff ht24, inRange_iff hr] at hp
  show (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt m₀.dmem _ 8 _) _ 8 _) _ 8 _) _ 8 _).get? p = _
  rw [get?_storeInt_out (by rw [inRange_iff hr]; omega),
    get?_storeInt_out (by rw [inRange_iff (by omega), e16]; omega),
    get?_storeInt_out (by rw [inRange_iff (by omega), e8]; omega),
    get?_storeInt_out (by rw [inRange_iff (by omega)]; omega)]

/-- `TOPOLOGY`'s bytes are `0`. -/
theorem topo_byte {j : Nat} (hj : j < 24) :
    (topoState m₀ a).dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 j) = some 0 := by
  obtain ⟨hr, ht24, hap⟩ := topo_nums h0 ht
  have hq : (addrOf topologyLabel + BitVec.ofNat 64 j).toNat = (addrOf topologyLabel).toNat + j :=
    toNat_add_of_lt (by omega)
  have e8 : (addrOf topologyLabel + 8#64).toNat = (addrOf topologyLabel).toNat + 8 := toNat_add_of_lt (by omega)
  have e16 : (addrOf topologyLabel + 16#64).toNat = (addrOf topologyLabel).toNat + 16 :=
    toNat_add_of_lt (by omega)
  have hzero : ∀ i, UInt8.ofNat ((0#64).toNat / 2 ^ (8 * i)) = 0 := fun i ↦ by simp
  show (Mem.storeInt (tmem3 m₀) _ 8 _).get? _ = _
  rw [get?_storeInt_out (by rw [inRange_iff hr, hq]; omega)]
  by_cases h16 : 16 ≤ j
  · rw [show addrOf topologyLabel + BitVec.ofNat 64 j = addrOf topologyLabel + 16#64 + BitVec.ofNat 64 (j - 16) by
      rw [add_ofNat_add]; congr 2; omega]
    rw [← hzero (j - 16)]
    exact get?_of_loadInt (loadInt_storeInt_self _ _ _) (by omega)
  show (Mem.storeInt (tmem2 m₀) _ 8 _).get? _ = _
  rw [get?_storeInt_out (by rw [inRange_iff (by omega), hq, e16]; omega)]
  by_cases h8 : 8 ≤ j
  · rw [show addrOf topologyLabel + BitVec.ofNat 64 j = addrOf topologyLabel + 8#64 + BitVec.ofNat 64 (j - 8) by
      rw [add_ofNat_add]; congr 2; omega]
    rw [← hzero (j - 8)]
    exact get?_of_loadInt (loadInt_storeInt_self _ _ _) (by omega)
  show (Mem.storeInt (tmem1 m₀) _ 8 _).get? _ = _
  rw [get?_storeInt_out (by rw [inRange_iff (by omega), hq, e8]; omega), ← hzero j]
  exact get?_of_loadInt (loadInt_storeInt_self _ _ _) (by omega)

/-- **`TopologyAt` fails at the countermodel's memory**: its counts are `0` and `0`. -/
theorem topo_not_at (T : Nat) : ¬ TopologyAt T (topoState m₀ a).dmem := by
  rintro ⟨perf, eff, hp, he, -, hT, h1, -⟩
  have z0 : WordAt (topoState m₀ a).dmem (addrOf topologyLabel) 8 0 :=
    wordAt_of_digits (by decide) fun i hi ↦ by rw [topo_byte h0 ht (by omega)]; simp
  have z8 : WordAt (topoState m₀ a).dmem (addrOf topologyLabel + 8#64) 8 0 :=
    wordAt_of_digits (by decide) fun i hi ↦ by
      rw [add_ofNat_add, topo_byte h0 ht (by omega)]; simp
  have := hp.2.symm.trans z0.2
  have := he.2.symm.trans z8.2
  omega

/-- **The new clause excludes the countermodel**: the word is `0`, not `3`, and the counts are not
valid. -/
theorem topo_blocked : ¬ TopoReady S σ (topoState m₀ a) := by
  rintro (⟨hw, -⟩ | ⟨T, hT⟩)
  · have z : WordAt (topoState m₀ a).dmem (addrOf topologyLabel + 16#64) 4 0 :=
      wordAt_of_digits (by decide) fun i hi ↦ by rw [add_ofNat_add, topo_byte h0 ht (by omega)]; simp
    exact absurd (hw.2.symm.trans z.2) (by decide)
  · exact topo_not_at h0 ht T hT

/-- **The countermodel meets the old precondition.** -/
theorem topo_pre :
    RtPre rt S σ (topoState m₀ a) ∧ Mapped (topoState m₀ a).dmem (addrOf topologyLabel) 24 ∧
      NoWrap (addrOf topologyLabel) 24 ∧
      (∀ p, InRange (addrOf topologyLabel) 24 p → ¬ scratchRet (topoState m₀ a) S p) ∧
      GotApart (addrOf topologyLabel) 24 := by
  obtain ⟨hR, htop, -⟩ := h0.1
  obtain ⟨hmap, hnw, hoff, hga⟩ := ht
  have hret : ∀ q, InRange (rspOf m₀) 8 q → scratchRet m₀ S q := fun q hq ↦ by
    rw [inRange_iff htop] at hq; rw [scratchRet_iff hR htop]; omega
  refine ⟨rtPre_of_writes h0 rfl topo_kept (topo_same h0 ⟨hmap, hnw, hoff, hga⟩) (fun p hp ↦ ?_)
      fun l hl i hi hw ↦ ?_, fun i hi ↦ topo_kept _ (hmap i hi), hnw, fun p hp ↦ (hoff p hp).2, hga⟩
  · rcases hp with hp | hp
    · exact (hoff p hp).1
    · exact h0.2.2.2.1 p (hret p hp)
  · rcases hw with hw | hw
    · exact hga l hl i hi hw
    · exact h0.2.2.2.2.2 l hl i hi (hret _ hw)

end State

/-- The stack `OnceLock<Topology>::initialize`'s path to the closure takes below its entry's RSP:
its own 40 bytes, the return address of its call of `Once::call`, and `Once::call`'s frame. -/
def topoCallFrame : Nat := 48 + onceFrame

/-- **The frame `Once::call` needs, from the setup's budget**: with `S ≥ topoCallFrame + Sc` bytes of
stack at the setup's entry `m`, `Once::call`'s entry `m'` (RSP 48 lower) has its scratch stack and
return address for a closure budget `Sc` (`scratchRet m' (Sc + onceFrame)`) inside the setup's
(`scratchRet m S`). So what `TopoReady S` keeps off the setup's stack (the vtable's slot) is off
`Once::call`'s, as `OncePre` asks; the realization for a concrete `S` is the closure's measured
budget `Sc` (open). -/
theorem topo_once_frame {S Sc : Nat} {m m' : MachineData} (hS : topoCallFrame + Sc ≤ S)
    (hR : S ≤ (rspOf m).toNat) (htop : (rspOf m).toNat + 8 ≤ 2 ^ 64)
    (hr : rspOf m' = rspOf m - 48#64) {p : BitVec 64} (hp : scratchRet m' (Sc + onceFrame) p) :
    scratchRet m S p := by
  have hof : onceFrame = 112 := rfl
  have hcf : topoCallFrame = 160 := rfl
  have h48 : (rspOf m').toNat = (rspOf m).toNat - 48 := by
    rw [hr]; exact ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega)
  rw [scratchRet_iff (by rw [h48]; omega) (by rw [h48]; omega), h48] at hp
  rw [scratchRet_iff hR htop]
  omega

/-- The new contract asks more of its entry: its precondition implies the old one's. -/
theorem topoPre_old_of_new [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {tb : BitVec 64}
    {m : MachineData}
    (hm : RtPre rt S σ m ∧ Mapped m.dmem (addrOf topologyLabel) 24 ∧ NoWrap (addrOf topologyLabel) 24 ∧
      (∀ p, InRange (addrOf topologyLabel) 24 p → ¬ scratchRet m S p ∧ ∀ r ∈ hrkRegions, ¬ InRange r.1 r.2 p) ∧
      GotApart (addrOf topologyLabel) 24 ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧ TopoReady S σ m ∧
      ((∃ T, TopologyAt T m.dmem) ∨ TopoKeys S σ tb m)) :
    RtPre rt S σ m ∧ Mapped m.dmem (addrOf topologyLabel) 24 ∧ NoWrap (addrOf topologyLabel) 24 ∧
      (∀ p, InRange (addrOf topologyLabel) 24 p → ¬ scratchRet m S p) ∧ GotApart (addrOf topologyLabel) 24 :=
  ⟨hm.1, hm.2.1, hm.2.2.1, fun p hp ↦ (hm.2.2.2.1 p hp).1, hm.2.2.2.2.1⟩

section Run

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {m₀ : MachineData} {a : Int64}

/-- **From the countermodel's entry the pinned `initialize` returns at once to `a`**, memory
unchanged: the word is `0`. -/
theorem topo_run (hp : Placed TopologyTopologyClosure0.code k) (h0 : RtPre rt S σ m₀) (ht : TopoOk S σ m₀) :
    Eventually (step1 Host.exe) (fun t ↦ t.pc = a ∧ t.data.dmem = (topoState m₀ a).dmem)
      ⟨topoState m₀ a, Kraken.label! topologyInitLabel⟩ := by
  obtain ⟨hr, ht24, hap⟩ := topo_nums h0 ht
  have hpre := topo_pre (a := a) h0 ht
  have hst : StackOk (topoState m₀ a) 0 := LibcWitness.stackOk_zero hpre.1.1
  have hB : (stackBelow (topoState m₀ a) 0).toNat = (rspOf m₀).toNat := stackBelow_toNat (Nat.zero_le _)
  let env := frameEnv (topoState m₀ a) (topoState m₀ a) 0 [(addrOf topologyLabel, 24)]
  have hwf : env.WF := by
    refine Env.wf_of ⟨⟨hst.2.2, frame_noWrap hst⟩, ⟨hpre.2.1, ht24⟩, trivial⟩
      (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
    rw [List.mem_singleton] at he; subst he
    show (stackBelow (topoState m₀ a) 0).toNat + (0 + 8) ≤ (addrOf topologyLabel).toNat ∨
      (addrOf topologyLabel).toNat + 24 ≤ (stackBelow (topoState m₀ a) 0).toNat
    rw [hB]; omega
  have hm0 : Match env (init [8, 24] [(.rsp, .ptr 0 0)] [(topologyLabel, 1)]) (topoState m₀ a) := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    show rspOf (topoState m₀ a) = (rspOf (topoState m₀ a) - BitVec.ofNat 64 0) + BitVec.ofInt 64 0
    rw [show BitVec.ofInt 64 0 = 0#64 by decide, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      BitVec.sub_zero]
  have hm : Match env sTopo (topoState m₀ a) := hm0.withKnownBytes fun i hi ↦ by
    show (topoState m₀ a).dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 (16 + i)) =
      some (UInt8.ofNat ((0#64).toNat / 2 ^ (8 * i)))
    rw [topo_byte h0 ht (by omega)]; simp
  rw [show topologyInitLabel = TopologyTopologyClosure0.entryLabel from rfl,
    hp.label TopologyTopologyClosure0.entry_at, topo_entry_zero]
  refine walk_cases (env := env) (st := ⟨topoState m₀ a, Host.addrOf (k + 0)⟩) hp topoW_eq hwf.toWFRo
    (fun lf hlf ↦ by rw [List.mem_singleton] at hlf; subst hlf; trivial) rfl hm fun lf hlf st h ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm', -, hpc⟩ := h
  exact .done _ ⟨hpc.trans ((load_ret hst fun _ _ ↦ rfl).trans topo_retOf), hm'.dmem_eq hwf topoW_mem⟩

/-- **The old contract fails for the pinned `initialize`**: on a host where it is placed and an
address `a` starts no directive, from any `m₀` meeting the runtime's precondition at `S` with
`TopoOk`, `TopologyInitSpecOld rt S` is false. -/
theorem not_topologyInitSpecOld (hp : Placed TopologyTopologyClosure0.code k)
    (hna : Host.exe.directivesAtAddress a = []) (h0 : RtPre rt S σ m₀) (ht : TopoOk S σ m₀) :
    ¬ TopologyInitSpecOld rt S := by
  intro hspec
  have hP := hspec σ (topoState m₀ a) (topo_pre h0 ht)
  have hQ := topo_run (a := a) hp h0 ht
  refine never (eventually_weaken _ _ (fun _ ↦ False) _ (fun t h ↦ ?_) (meet hP hQ))
  rcases h with ⟨⟨h1, -, σ', T, -, -, -, hT, -⟩, hq⟩ | ⟨hq, hp'⟩
  · have := eventually_stuck (by rw [h1, topo_retOf]; exact hna) hq
    rw [this.2] at hT
    exact topo_not_at h0 ht T hT
  · obtain ⟨-, -, σ', T, -, -, -, hT, -⟩ := eventually_stuck (by rw [hq.1]; exact hna) hp'
    rw [hq.2] at hT
    exact topo_not_at h0 ht T hT

end Run

end

end ProverAsm.Runtime.TopologyGap
