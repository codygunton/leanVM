module

public import ProverAsm.Runtime.X64.Topology.Body
public import ProverAsm.Runtime.X64.Topology.Value
public import ProverAsm.Runtime.X64.Topology.Top.Keys
public import ProverAsm.Runtime.X64.Topology.InitDf
public import ProverAsm.Runtime.OnceSlot
public import ProverAsm.Heavy
public import Bridge.ProverAsm.Statement.Runtime.Once
public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyTopologyClosure0
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyTopologyClosure0
public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyTopologyClosure02
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyTopologyClosure02
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `TOPOLOGY`'s setup meets its contract, from `perf_cores`'

`OnceLock<Topology>::initialize` returns at once if `TOPOLOGY` is complete. Otherwise it builds the closure's captures
in its 48 bytes of frame and calls `Once::call`, whose closure calls `perf_cores`, stores the count and `0` in
`TOPOLOGY`.

`topologyInit_in`: `TopologyInitIn Stp`, the trusted contract `TopologyInitSpec` with its stops in `Stp`, holds of the pinned code, from `Once::call`'s contract, `perf_cores`' with
the same stops and the placement of the two functions. `TopologyInitIn.spec`: it gives the trusted one. `topologyInit_df`: the same
with the direction flag clear at the return.

1. `Entry`: the contract's precondition with `TOPOLOGY` fresh, named; `W`: what the setup writes.
2. `to_once`: from the entry to `Once::call` (`AtOnce`).
3. `closure`: the closure, from `Once::call`'s callback, through `perf_cores` (`ClosPost`).
4. `back`: from `Once::call`'s return to the setup's.
-/

namespace ProverAsm.Runtime.Topo.Init

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped inRange_num
  not_isNone_of_isSome)

@[expose] public section

/-- The setup's code, and its closure's. -/
abbrev codeI : List Directive := ProverX64V3Clmul.Pool.TopologyTopologyClosure0.code
abbrev codeC : List Directive := ProverX64V3Clmul.Pool.TopologyTopologyClosure02.code

/-- The base of the setup's frame, entered at `m0`. -/
abbrev ib (m0 : MachineData) : BitVec 64 := rspOf m0 - 48#64

/-- **The entry with `TOPOLOGY` fresh**: the contract's clauses, named. -/
structure Entry [Kraken.Labels] (rt : Runtime) (Sc : Nat) (σ : RtState) (tb : BitVec 64) (m0 : MachineData) : Prop where
  pre : RtPre rt (Sc + 176) σ m0
  map : Mapped m0.dmem (addrOf topologyLabel) 24
  nw : NoWrap (addrOf topologyLabel) 24
  off : ∀ p, InRange (addrOf topologyLabel) 24 p → ¬ scratchRet m0 (Sc + 176) p ∧ ¬ StdStatic tb p ∧
    ∀ r ∈ hrkRegions, ¬ InRange r.1 r.2 p
  std : StaticsReady (Sc + 176) σ (topoKeptStatics tb)
    (fun p ↦ InRange (addrOf topologyLabel) 24 p ∨ InStatics (topoStatics tb) p) m0
  got : GotApart (addrOf topologyLabel) 24
  err : OnceErrnoSlot (Sc + 176) m0
  errOff : Apart (addrOf topologyLabel) 24 (gotAddr "__errno_location") 8
  df : m0.df = false
  al : (rspOf m0).toNat % 16 = 8
  word : WordAt m0.dmem (addrOf topologyLabel + 16#64) 4 3
  own : ∀ p, InRange (addrOf topologyLabel) 24 p → ¬ σ.own p
  vt : WordAt m0.dmem (addrOf topoOnceVtableLabel + 32#64) 8 (Kraken.label! topoOnceClosureLabel).toBitVec.toNat
  vnw : NoWrap (addrOf topoOnceVtableLabel + 32#64) 8
  voff : ∀ p, InRange (addrOf topoOnceVtableLabel + 32#64) 8 p →
    ¬ scratchRet m0 (Sc + 176) p ∧ ¬ InRange (addrOf topologyLabel + 16#64) 4 p
  keys : TopoKeys (Sc + 176) σ tb m0

/-- What the setup writes. -/
def W [Kraken.Labels] (Sc : Nat) (tb : BitVec 64) (m0 : MachineData) (p : BitVec 64) : Prop :=
  scratch m0 (Sc + 176) p ∨ InRange (addrOf topologyLabel) 24 p ∨ CoreWrites tb m0 p

/-- **At `Once::call`'s entry** `m`: RDI the `Once` word, RSI the closure's data word, `24` above the frame's base,
which points to the captures `8` above it, whose word is `TOPOLOGY`'s address; RDX the vtable. -/
structure AtOnce [Kraken.Labels] (m0 m : MachineData) : Prop where
  rsp : rspOf m = ib m0
  rdi : reg m .rdi = addrOf topologyLabel + 16#64
  rsi : reg m .rsi = ib m0 + BitVec.ofNat 64 24
  rdx : reg m .rdx = addrOf topoOnceVtableLabel
  kept : Kept m0.dmem m.dmem
  same : SameOutside m0.dmem m.dmem fun p ↦ (rspOf m0).toNat - 48 ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat
  data : WordAt m.dmem (ib m0 + BitVec.ofNat 64 24) 8 (ib m0 + BitVec.ofNat 64 32).toNat
  cap : WordAt m.dmem (ib m0 + BitVec.ofNat 64 32) 8 (addrOf topologyLabel).toNat
  saved : ∀ r, calleeSaved r = true → m.regs.get64 r = m0.regs.get64 r
  df : m.df = false

/-- **After the closure**: the setup's state, the counts in `TOPOLOGY`, the statics of `hashmap_random_keys` valid. -/
def ClosPost [Kraken.Labels] (rt : Runtime) (Sc : Nat) (σ : RtState) (tb : BitVec 64) (m0 m2 : MachineData) : Prop :=
  ∃ σ' T, Body rt σ [] (W Sc tb m0) σ.live m0 σ' [] m2 ∧ WordAt m2.dmem (addrOf topologyLabel) 8 T ∧
    WordAt m2.dmem (addrOf topologyLabel + 8#64) 8 0 ∧ 1 ≤ T ∧ T < 2 ^ 64 ∧ RandomStatics m2.dmem

/-- The setup's entry: region `0` its 48 bytes of frame and the return address, `1` `TOPOLOGY`, its `Once` word `v`. -/
def iS (v : Nat) : SState :=
  { init [56, 24] [(.rsp, .ptr 0 48)] [(topologyLabel, 1)] with known := [⟨1, 16, 4, .lit v⟩] }

/-- After `Once::call`. -/
def bS : SState := init [56] [(.rsp, .ptr 0 8)]

/-- The closure's entry: region `0` the saved RBX, a call's return address and its own; `1` `TOPOLOGY`'s counts; `2` the
captures' word; read only, `3` the word that points to it. -/
def cS : SState :=
  { init [24, 16, 8, 8] [(.rsp, .ptr 0 16), (.rdi, .ptr 3 0)] with
    known := [⟨2, 0, 8, .ptr 1 0⟩, ⟨3, 0, 8, .ptr 2 0⟩], roRegions := [3] }

/-- The closure after `perf_cores`. -/
def dS : SState := init [24, 16] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]

end

set_option Elab.async false

sym_walk wI := run codeI ProverX64V3Clmul.Pool.TopologyTopologyClosure0.jumpTargets [] 0 (iS 3)
sym_walk wZ := run codeI ProverX64V3Clmul.Pool.TopologyTopologyClosure0.jumpTargets [] 0 (iS 0)
sym_walk wB := run codeI ProverX64V3Clmul.Pool.TopologyTopologyClosure0.jumpTargets [] 17 bS
sym_walk wC := run codeC ProverX64V3Clmul.Pool.TopologyTopologyClosure02.jumpTargets [12] 0 cS
sym_walk wD := run codeC ProverX64V3Clmul.Pool.TopologyTopologyClosure02.jumpTargets [] 8 dS

public section

/-! ## The entry's facts -/

section Nums
variable [Kraken.Labels] {rt : Runtime} {Sc : Nat} {σ : RtState} {tb : BitVec 64} {m0 m m' : MachineData}
  {p : BitVec 64}

omit [Kraken.Labels] in
theorem no_take {S : Nat} (p : BitVec 64) : InBlks [] p → ¬ scratchRet m0 S p := fun h ↦ absurd h not_inBlks_nil

theorem Entry.r0 (h : Entry rt Sc σ tb m0) : Sc + 176 ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨h.pre.1.1, h.pre.1.2.1⟩

theorem Entry.ib_toNat (h : Entry rt Sc σ tb m0) : (ib m0).toNat = (rspOf m0).toNat - 48 :=
  toNat_sub_of_le (S := 48) (by have := h.r0; omega)

theorem Entry.ib_add (h : Entry rt Sc σ tb m0) {o : Nat} (ho : o < 56) :
    (ib m0 + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - 48 + o := by
  have := h.r0
  rw [toNat_add_of_lt (by rw [h.ib_toNat]; omega), h.ib_toNat]

theorem Entry.srt (h : Entry rt Sc σ tb m0) : scratchRet m0 (Sc + 176) p ↔
    (rspOf m0).toNat - (Sc + 176) ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat + 8 := scratchRet_iff h.r0.1 h.r0.2

theorem Entry.scr (h : Entry rt Sc σ tb m0) : scratch m0 (Sc + 176) p ↔
    (rspOf m0).toNat - (Sc + 176) ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat := scratch_iff h.r0.1

/-- The setup's stack is data memory, none of it what a callee may find. -/
theorem Entry.stack (h : Entry rt Sc σ tb m0) (hp : scratchRet m0 (Sc + 176) p) :
    (m0.dmem.get? p).isSome ∧ ¬ Zone σ [] m0 p :=
  ⟨stackOk_mapped h.pre.1 hp, zone_off_stack h.pre no_take hp⟩

/-- So is `TOPOLOGY`. -/
theorem Entry.topo (h : Entry rt Sc σ tb m0) (hp : InRange (addrOf topologyLabel) 24 p) :
    (m0.dmem.get? p).isSome ∧ ¬ Zone σ [] m0 p := by
  have ho := h.own p hp
  obtain ⟨i, hi, rfl⟩ := inRange_off hp
  exact ⟨h.map i hi, fun hz ↦ hz.elim ho fun hz ↦ hz.elim (not_isNone_of_isSome (h.map i hi)) not_inBlks_nil⟩

omit [Kraken.Labels] in
/-- A part of `TOPOLOGY`. -/
theorem part {b : BitVec 64} (hb : NoWrap b 24) {o n : Nat} (ho : o + n ≤ 24)
    (hp : InRange (b + BitVec.ofNat 64 o) n p) : InRange b 24 p ∧ b.toNat + o ≤ p.toNat ∧
      p.toNat < b.toNat + o + n := by
  obtain ⟨i, hi, rfl⟩ := inRange_off hp
  unfold NoWrap at hb
  rw [addr_add]
  refine ⟨inRange_at hb (by omega), ?_⟩
  rw [toNat_add_of_lt (by omega)]
  omega

theorem osf_mem : ((Kraken.label! hrkOsFunctions).toBitVec, 8) ∈ hrkWrites := by simp [hrkWrites]

theorem statx_mem : (addrOf statxStateLabel, 1) ∈ stdStatics tb := by simp [stdStatics]

/-- **What `perf_cores` writes** is data memory, not a callee's to find, off the stack and `TOPOLOGY`, in no GOT slot of
the runtime's. -/
theorem Entry.core (h : Entry rt Sc σ tb m0) (hp : CoreWrites tb m0 p) :
    (m0.dmem.get? p).isSome ∧ ¬ Zone σ [] m0 p ∧ ¬ scratchRet m0 (Sc + 176) p ∧ ¬ InRange (addrOf topologyLabel) 24 p ∧
      ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i := by
  obtain ⟨k1, -, k3, k4, hst, ⟨-, -, -, -, -, -, ns, -, ga, -⟩, std, -⟩ := h.keys
  have hz : ∀ {q : BitVec 64}, (m0.dmem.get? q).isSome → ¬ σ.own q → ¬ Zone σ [] m0 q := fun h1 h2 hz ↦
    hz.elim h2 fun hz ↦ hz.elim (not_isNone_of_isSome h1) not_inBlks_nil
  have hw : ∀ r ∈ hrkWrites, InRange r.1 r.2 p → (m0.dmem.get? p).isSome ∧ ¬ Zone σ [] m0 p ∧
      ¬ scratchRet m0 (Sc + 176) p ∧ ¬ InRange (addrOf topologyLabel) 24 p ∧
        ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i := fun r hr hp ↦ by
    have ht : ¬ InRange (addrOf topologyLabel) 24 p := fun hq ↦ (h.off p hq).2.2 r (hrkRegions_write hr) hp
    have hg : ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i := fun l hl i hi he ↦
      ga r hr l hl i hi (he ▸ hp)
    obtain ⟨i, hi, rfl⟩ := inRange_off hp
    have h1 := hst r hr
    exact ⟨h1.1 i hi, hz (h1.1 i hi) (h1.2.2 i hi).2, (h1.2.2 i hi).1, ht, hg⟩
  have hk : InRange (hashKeysCell tb) keysBytes p → (m0.dmem.get? p).isSome ∧ ¬ Zone σ [] m0 p ∧
      ¬ scratchRet m0 (Sc + 176) p ∧ ¬ InRange (addrOf topologyLabel) 24 p ∧
        ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i := fun hp ↦ by
    have hg : ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i := fun l hl i hi he ↦
      k3 l hl i hi (he ▸ hp)
    obtain ⟨h1, h2, h3, -⟩ := k4 p hp
    obtain ⟨i, hi, rfl⟩ := inRange_off hp
    exact ⟨k1 i hi, hz (k1 i hi) h2, h1, h3, hg⟩
  rcases hp with hp | hp | hp | ⟨-, hp | ⟨r, hr, hp⟩⟩
  · exact hw _ osf_mem hp
  · exact hk (Nat.lt_of_lt_of_le hp (by decide))
  · have h1 := std.1 _ (statx_mem (tb := tb))
    have h2 := std.2.2 p ⟨_, statx_mem, hp⟩
    have ht : ¬ InRange (addrOf topologyLabel) 24 p := fun hq ↦ (h.off p hq).2.1 ⟨_, statx_mem, hp⟩
    have hg : ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i := fun l hl i hi he ↦
      h1.2.2 l hl i hi (he ▸ hp)
    obtain ⟨i, hi, rfl⟩ := inRange_off hp
    exact ⟨h1.1 i hi, hz (h1.1 i hi) h2.2.1, h2.1, ht, hg⟩
  · exact hk hp
  · exact hw r hr hp

theorem Entry.scr_ret (h : Entry rt Sc σ tb m0) (hp : scratch m0 (Sc + 176) p) : scratchRet m0 (Sc + 176) p :=
  h.srt.2 (by have := h.scr.1 hp; omega)

/-- **The setup's writes** are its own. -/
theorem Entry.wr (h : Entry rt Sc σ tb m0) : WrOk σ [] m0 (W Sc tb m0) := by
  refine ⟨fun p hp ↦ ?_, fun l hl i hi hp ↦ ?_⟩
  · rcases hp with hp | hp | hp
    · exact h.stack (h.scr_ret hp)
    · exact h.topo hp
    · exact ⟨(h.core hp).1, (h.core hp).2.1⟩
  · rcases hp with hp | hp | hp
    · exact h.pre.2.2.2.2.2 l hl i hi (h.scr_ret hp)
    · exact h.got l hl i hi hp
    · exact (h.core hp).2.2.2.2 l hl i hi rfl

/-- A byte of the stack above RSP is not written. -/
theorem Entry.ret_off (h : Entry rt Sc σ tb m0) {i : Nat} (hi : i < 8) :
    ¬ Zone σ [] m0 (rspOf m0 + BitVec.ofNat 64 i) ∧ ¬ W Sc tb m0 (rspOf m0 + BitVec.ofNat 64 i) := by
  have hr := h.r0
  have hn : (rspOf m0 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat + i := toNat_add_of_lt (by omega)
  have hs : scratchRet m0 (Sc + 176) (rspOf m0 + BitVec.ofNat 64 i) := h.srt.2 (by omega)
  refine ⟨(h.stack hs).2, fun hw ↦ ?_⟩
  rcases hw with hw | hw | hw
  · have := h.scr.1 hw
    omega
  · exact (h.off _ hw).1 hs
  · exact (h.core hw).2.2.1 hs

/-- What `perf_cores` writes is one of the setup's statics. -/
theorem core_statics (hp : CoreWrites tb m0 p) : InStatics (topoStatics tb) p := by
  rcases hp with hp | hp | hp | ⟨-, hp | ⟨r, hr, hp⟩⟩
  · exact ⟨_, mem_hrk osf_mem, hp⟩
  · exact ⟨_, mem_keys, Nat.lt_of_lt_of_le hp (show 8 ≤ keysBytes by decide)⟩
  · exact ⟨_, mem_std statx_mem, hp⟩
  · exact ⟨_, mem_keys, hp⟩
  · exact ⟨r, mem_hrk hr, hp⟩

/-- **std's private statics stay usable**: the setup leaves the environment's lock and `topoKeptStatics` alone. -/
theorem Entry.usable (h : Entry rt Sc σ tb m0) {R L : List Blk} {σ' : RtState}
    (hB : Body rt σ [] (W Sc tb m0) R m0 σ' L m) (hu : StdUsable tb m0.dmem) : StdUsable tb m.dmem := by
  obtain ⟨h1, -, h3⟩ := h.std
  have go : ∀ r ∈ topoKeptStatics tb, ∀ i < r.2,
      m.dmem.get? (r.1 + BitVec.ofNat 64 i) = m0.dmem.get? (r.1 + BitVec.ofNat 64 i) := fun r hr i hi ↦ by
    obtain ⟨a, b, c⟩ := h3 r hr _ (inRange_at (h1 r hr).2.1 hi)
    refine hB.get_eq (fun hz ↦ hz.elim b fun hz ↦ hz.elim (not_isNone_of_isSome ((h1 r hr).1 i hi)) not_inBlks_nil)
      fun hw ↦ ?_
    rcases hw with hw | hw | hw
    · exact a (h.scr_ret hw)
    · exact c (.inl hw)
    · exact c (.inr (core_statics hw))
  obtain ⟨-, -, -, -, -, -, ⟨s1, s2, s3⟩, -⟩ := h.keys
  have hE : (addrOf envLockLabel, 12) ∈ stdStatics tb := by simp [stdStatics]
  have hx : (addrOf statxStateLabel, 1) ∈ stdStatics tb := statx_mem
  have aE : Apart (addrOf envLockLabel) 12 (addrOf statxStateLabel) 1 :=
    (List.pairwise_cons.mp s2).1 _ (List.mem_singleton_self _)
  refine stdUsable_of_agree hu (fun i hi ↦ ?_) (go (addrOf minStackDlsymLabel, 8) (by simp [topoKeptStatics]))
    (go (spawnHooksCell tb, 16) (by simp [topoKeptStatics])) (go (addrOf spawnMinLabel, 8) (by simp [topoKeptStatics]))
  have hin := inRange_at (s1 _ hE).2.1 hi
  obtain ⟨a, b, c⟩ := s3 _ ⟨_, hE, hin⟩
  refine hB.get_eq (fun hz ↦ hz.elim b fun hz ↦ hz.elim (not_isNone_of_isSome ((s1 _ hE).1 i hi)) not_inBlks_nil)
    fun hw ↦ ?_
  rcases hw with hw | hw | hw | hw | hw | ⟨-, hw | ⟨r, hr, hw⟩⟩
  · exact a (h.scr_ret hw)
  · exact (h.off _ hw).2.1 ⟨_, hE, hin⟩
  · exact c (.inr ⟨_, hrkRegions_write osf_mem, hw⟩)
  · exact c (.inl (Nat.lt_of_lt_of_le hw (show 8 ≤ keysBytes by decide)))
  · exact apart_not (s1 _ hE).2.1 (s1 _ hx).2.1 aE hin hw
  · exact c (.inl hw)
  · exact c (.inr ⟨r, hrkRegions_write hr, hw⟩)

/-- `hashmap_random_keys`' statics keep their values through a change on the stack and in `TOPOLOGY`. -/
theorem Entry.random (h : Entry rt Sc σ tb m0) (hr : RandomStatics m.dmem)
    (hs : SameOutside m.dmem m'.dmem fun p ↦ scratchRet m0 (Sc + 176) p ∨ InRange (addrOf topologyLabel) 24 p) :
    RandomStatics m'.dmem :=
  randomStatics_of_agree hr fun r hm i hi ↦ hs _ fun hq ↦ by
    have h1 := h.keys.2.2.2.2.1 r hm
    exact hq.elim (h1.2.2 i hi).1 fun hq ↦ (h.off _ hq).2.2 r (hrkRegions_write hm) (inRange_at h1.2.1 hi)

/-- **The state of a walk of the setup** from `m`, with `TOPOLOGY`'s `Once` word `v`. -/
theorem init_match (hr : (rspOf m).toNat = (rspOf m0).toNat) {ret : BitVec 64} {v : Nat} (hv : v < 2 ^ 64)
    (hw : WordAt m.dmem (addrOf topologyLabel + 16#64) 4 v) :
    Match (Env.ofMachine m [(ib m0, 56), (addrOf topologyLabel, 24)] (fun _ ↦ 0) ret) (iS v) m := by
  have hrsp : rspOf m = ib m0 + BitVec.ofInt 64 48 := by
    rw [show rspOf m = rspOf m0 from BitVec.eq_of_toNat_eq hr]
    exact (BitVec.sub_add_cancel _ _).symm
  exact { match_ofMachine (m := m) (sregions := [56, 24]) (regions := [(ib m0, 56), (addrOf topologyLabel, 24)])
      (vars := fun _ ↦ 0) (ret := ret) (known := [(.rsp, .ptr 0 48)]) (labels := [(topologyLabel, 1)]) (bounds := [])
      (aliases := []) ⟨rfl, rfl, trivial⟩ ⟨hrsp, trivial⟩ ⟨rfl, trivial⟩ trivial trivial with
    known := fun w hm ↦ by
      have hm : w ∈ [(⟨1, 16, 4, .lit v⟩ : Write)] := hm
      rw [List.mem_singleton] at hm
      subst hm
      exact WordAt.bytes (b := addrOf topologyLabel) (o := 16) (x := BitVec.ofNat 64 v)
        (by rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]) }

/-- Its environment is well formed. -/
theorem init_wf (hs : ∀ i < 56, (m.dmem.get? (ib m0 + BitVec.ofNat 64 i)).isSome) (hib : NoWrap (ib m0) 56)
    (hm : Mapped m.dmem (addrOf topologyLabel) 24) (hn : NoWrap (addrOf topologyLabel) 24)
    (ho : ∀ i < 56, ¬ InRange (addrOf topologyLabel) 24 (ib m0 + BitVec.ofNat 64 i)) {ret : BitVec 64} :
    (Env.ofMachine m [(ib m0, 56), (addrOf topologyLabel, 24)] (fun _ ↦ 0) ret).WFRo :=
  wfRo_split [(ib m0, 56), (addrOf topologyLabel, 24)] [] rfl rfl
    (fun r hr ↦ by
      rw [List.append_nil] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨hs, hib⟩
      · exact ⟨hm, hn⟩)
    (.cons (fun q hq ↦ by
      rw [List.mem_singleton] at hq
      subst hq
      exact apart_of_off (show 0 < 56 by decide) (show 0 < 24 by decide) hib hn ho) (List.pairwise_singleton _ _))
    fun _ _ _ hr ↦ nomatch hr

theorem Entry.frame (h : Entry rt Sc σ tb m0) {i : Nat} (hi : i < 56) :
    scratchRet m0 (Sc + 176) (ib m0 + BitVec.ofNat 64 i) := h.srt.2 (by have := h.r0; rw [h.ib_add hi]; omega)

theorem Entry.ib_nw (h : Entry rt Sc σ tb m0) : NoWrap (ib m0) 56 := by
  have := h.r0
  unfold NoWrap
  rw [h.ib_toNat]
  omega

/-- The setup's state at `Once::call`. -/
theorem Entry.body1 (h : Entry rt Sc σ tb m0) (a : AtOnce m0 m) :
    Body rt σ [] (W Sc tb m0) σ.live m0 σ [] m :=
  (Body.start h.pre (List.Perm.refl _)).write h.wr a.kept a.same fun p hp ↦ .inl (.inl (h.scr.2 (by omega)))

/-- `Once::call`'s stack is the setup's. -/
theorem Entry.once_scr (h : Entry rt Sc σ tb m0) (a : AtOnce m0 m) (hp : scratch m (Sc + 16 + onceFrame) p) :
    scratch m0 (Sc + 176) p := by
  have hr := h.r0
  have hm : (rspOf m).toNat = (rspOf m0).toNat - 48 := by rw [a.rsp, h.ib_toNat]
  unfold onceFrame at hp
  rw [scratch_iff (by rw [hm]; omega), hm] at hp
  exact h.scr.2 (by omega)

theorem Entry.once_ret (h : Entry rt Sc σ tb m0) (a : AtOnce m0 m) (hp : scratchRet m (Sc + 16 + onceFrame) p) :
    scratchRet m0 (Sc + 176) p := by
  have hr := h.r0
  have hm : (rspOf m).toNat = (rspOf m0).toNat - 48 := by rw [a.rsp, h.ib_toNat]
  unfold onceFrame at hp
  rw [scratchRet_iff (by rw [hm]; omega) (by rw [hm]; omega), hm] at hp
  exact h.srt.2 (by omega)

theorem word_part (h : Entry rt Sc σ tb m0) (hp : InRange (addrOf topologyLabel + 16#64) 4 p) :
    InRange (addrOf topologyLabel) 24 p ∧ (addrOf topologyLabel).toNat + 16 ≤ p.toNat := by
  have := part h.nw (o := 16) (n := 4) (by decide) hp
  exact ⟨this.1, this.2.1⟩

end Nums

/-! ## The run -/

section Run
variable [Host] {k k' : Nat} {rt : Runtime} {Sc : Nat} {σ : RtState} {tb : BitVec 64} {m0 m m1 : MachineData}
  {Stp : MachineState → Prop}

/-- A run from `st`, given from its data at the address `st` is at. -/
theorem run_at {R : MachineState → Prop} {st : MachineState} {pc : Int64} (hpc : st.pc = pc)
    (h : Eventually (step1 Host.exe) R ⟨st.data, pc⟩) : Eventually (step1 Host.exe) R st := by
  obtain ⟨d, q⟩ := st
  subst hpc
  exact h

/-- **From the entry to `Once::call`.** -/
theorem to_once (hp : NativeRustcX64.Placed codeI k) (h : Entry rt Sc σ tb m0) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Kraken.label! onceCallLabel ∧
      retOf st.data = Host.addrOf (k + 17) ∧ AtOnce m0 st.data) ⟨m0, Host.addrOf (k + 0)⟩ := by
  have hr := h.r0
  have hb := h.ib_toNat
  refine walk_run hp wI (init_wf (ret := (Host.addrOf (k + 17)).toBitVec)
      (fun i hi ↦ (h.stack (h.frame hi)).1) h.ib_nw h.map h.nw fun i hi hq ↦ (h.off _ hq).1 (h.frame hi))
    (fun lf hlf ↦ ?_) rfl (init_match rfl (by decide) h.word) [(0, 0, 48)] (fun lf hlf ↦ ?_)
    fun lf hlf st hl hk hs ↦ ?_ <;> rw [List.mem_singleton] at hlf <;> subst hlf
  · exact rfl
  · decide +kernel
  obtain ⟨hm, -, hpc⟩ := hl
  have wd := fun (o : Nat) (v : Sym) (ho : o + 8 ≤ 56) (hw : ∀ i < 8, findWrite 0 (o + i) wI.S0.mem = some (v, i)) ↦
    word_written hm (r := 0) (n := 8) (b := ib m0) (sz := 56) rfl ho hw
      (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  have w24 := wd 24 (.ptr 0 32) (by decide) (by decide +kernel)
  have w32 := wd 32 (.label topologyLabel) (by decide) (by decide +kernel)
  refine .done _ ⟨hpc.1, hpc.2, (hm.regs .rsp (.ptr 0 0) rfl).trans (BitVec.add_zero _),
    (hm.regs .rdi (.bin .add .W64 (.label topologyLabel) (.lit 16)) rfl).trans add64, hm.regs .rsi (.ptr 0 24) rfl,
    hm.regs .rdx (.label topoOnceVtableLabel) rfl, hk, fun p hp ↦ hs p fun ⟨q, hq, b, sz, hbs, h3, h4⟩ ↦ hp ?_, w24,
    w32,
    fun r hc ↦ ?_, hm.df.trans h.df⟩
  · rw [List.mem_singleton] at hq
    subst hq
    cases hbs
    simp only at h3 h4
    omega
  · have sv : wI.S0.reg r = some (.reg r) := by cases r <;> first | (cases hc; done) | rfl
    exact hm.regs r _ sv

/-- **The closure**, from where `Once::call` calls it. -/
theorem closure (hp : NativeRustcX64.Placed codeC k') (hcore : PerfCoresIn Stp rt Sc tb) (h : Entry rt Sc σ tb m0) (a : AtOnce m0 m)
    (hcb : OnceCallback rt (Sc + 16) σ m m1) (ht0 : addrOf topologyLabel ≠ 0) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m1 ∧ rspOf st.data = rspOf m1 + 8#64 ∧
      OnceReturn σ m m1 st.data ∧ ClosPost rt Sc σ tb m0 st.data) ∨ AtStop st ∧ Stp st) ⟨m1, Host.addrOf (k' + 0)⟩ := by
  obtain ⟨⟨j, hj, hrj⟩, hal, hdi, hdf, hk1, hs1, hrt1⟩ := hcb
  have hr := h.r0
  have hj' : j ≤ 112 := hj
  clear hj
  have hnw := h.nw
  have hnw' : (addrOf topologyLabel).toNat + 24 ≤ 2 ^ 64 := hnw
  have hm : (rspOf m).toNat = (rspOf m0).toNat - 48 := by rw [a.rsp, h.ib_toNat]
  have hr1 : (rspOf m1).toNat = (rspOf m0).toNat - 48 - j := by rw [hrj, toNat_sub_of_le (by omega), hm]
  have h24 := h.ib_add (o := 24) (by decide)
  have h32 := h.ib_add (o := 32) (by decide)
  -- what `Once::call` wrote
  have hV1 : ∀ p, onceFrameAt m p ∨ InRange (reg m .rdi) 4 p →
      ((rspOf m0).toNat - 160 ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - 48) ∨
        InRange (addrOf topologyLabel + 16#64) 4 p := fun p hp ↦ by
    rcases hp with hp | hp
    · left
      unfold onceFrameAt at hp
      rw [show onceFrame = 112 from rfl, inRange_num (A := (rspOf m0).toNat - 160)
        (by rw [toNat_sub_of_le (by omega), hm]; omega) (by omega)] at hp
      omega
    · right
      rwa [a.rdi] at hp
  have hB2 : Body rt σ [] (W Sc tb m0) σ.live m0 σ [] m1 := (h.body1 a).write h.wr hk1 hs1 fun p hp ↦ .inl (by
    rcases hV1 p hp with hp | hp
    · exact .inl (h.scr.2 (by omega))
    · exact .inr (.inl (word_part h hp).1))
  -- the captures' words
  have cw : ∀ o v, 24 ≤ o → o + 8 ≤ 48 → WordAt m.dmem (ib m0 + BitVec.ofNat 64 o) 8 v →
      WordAt m1.dmem (ib m0 + BitVec.ofNat 64 o) 8 v := fun o v h1 h2 hw ↦ hw.of_agree fun i hi ↦ hs1 _ fun hq ↦ by
    rw [addr_add] at hq
    rcases hV1 _ hq with hq | hq
    · rw [h.ib_add (by omega)] at hq
      omega
    · exact (h.off _ (word_part h hq).1).1 (h.frame (by omega))
  have cdata := cw 24 _ (by decide) (by decide) a.data
  have ccap := cw 32 _ (by decide) (by decide) a.cap
  -- the closure's frame
  have hcb : (rspOf m1 - 16#64).toNat = (rspOf m0).toNat - 64 - j := by
    rw [toNat_sub_of_le (S := 16) (by omega), hr1]
    omega
  have hfr : ∀ i < 24, scratchRet m0 (Sc + 176) (rspOf m1 - 16#64 + BitVec.ofNat 64 i) := fun i hi ↦
    h.srt.2 (by rw [toNat_add_of_lt (by omega), hcb]; omega)
  have hfn : NoWrap (rspOf m1 - 16#64) 24 := by unfold NoWrap; omega
  have hcn : NoWrap (addrOf topologyLabel) 16 := by unfold NoWrap; omega
  have h24n : NoWrap (ib m0 + BitVec.ofNat 64 24) 8 := by unfold NoWrap; omega
  have h32n : NoWrap (ib m0 + BitVec.ofNat 64 32) 8 := by unfold NoWrap; omega
  have cin : ∀ {q : BitVec 64}, InRange (addrOf topologyLabel) 16 q → InRange (addrOf topologyLabel) 24 q := fun hq ↦
    Nat.lt_of_lt_of_le hq (by decide)
  have hcf : ∀ o, o + 8 ≤ 56 → Apart (addrOf topologyLabel) 16 (ib m0 + BitVec.ofNat 64 o) 8 := fun o ho ↦
    Or.symm (apart_of_off (by decide) (by decide) (by unfold NoWrap; rw [h.ib_add (by omega)]; omega) hcn
      fun i hi hq ↦ (h.off _ (cin hq)).1 (by rw [addr_add]; exact h.frame (by omega)))
  have hfm : ∀ i < 24, (m1.dmem.get? (rspOf m1 - 16#64 + BitVec.ofNat 64 i)).isSome := fun i hi ↦
    hB2.stack h.pre no_take _ (hfr i hi)
  have hcm : Mapped m1.dmem (addrOf topologyLabel) 16 := fun i hi ↦ hk1 _ (a.kept _ (h.map i (by omega)))
  have hfc : Apart (rspOf m1 - 16#64) 24 (addrOf topologyLabel) 16 :=
    apart_of_off (by decide) (by decide) hfn hcn fun i hi hq ↦ (h.off _ (cin hq)).1 (hfr i hi)
  let Ws : List (BitVec 64 × Nat) :=
    [(rspOf m1 - 16#64, 24), (addrOf topologyLabel, 16), (ib m0 + BitVec.ofNat 64 32, 8)]
  let Rs : List (BitVec 64 × Nat) := [(ib m0 + BitVec.ofNat 64 24, 8)]
  let env : Env := { Env.ofMachine m1 (Ws ++ Rs) (fun _ ↦ 0) (Host.addrOf (k' + 8)).toBitVec with roRegions := [3] }
  have hwf : env.WFRo := by
    refine wfRo_split Ws Rs rfl rfl (fun r hr ↦ ?_) (.cons (fun q hq ↦ ?_) (.cons (fun q hq ↦ ?_)
      (List.pairwise_singleton _ _))) fun w hw r hr ↦ ?_
    · simp only [Ws, Rs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact ⟨hfm, hfn⟩
      · exact ⟨hcm, hcn⟩
      · exact ⟨ccap.1, h32n⟩
      · exact ⟨cdata.1, h24n⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact hfc
      · exact .inl (show (rspOf m1 - 16#64).toNat + 24 ≤ (ib m0 + BitVec.ofNat 64 32).toNat by omega)
    · rw [List.mem_singleton] at hq
      subst hq
      exact hcf 32 (by decide)
    · simp only [Ws, Rs, List.mem_cons, List.not_mem_nil, or_false] at hw hr
      subst hr
      rcases hw with rfl | rfl | rfl
      · exact .inl (show (rspOf m1 - 16#64).toNat + 24 ≤ (ib m0 + BitVec.ofNat 64 24).toNat by omega)
      · exact hcf 24 (by decide)
      · exact .inr (show (ib m0 + BitVec.ofNat 64 24).toNat + 8 ≤ (ib m0 + BitVec.ofNat 64 32).toNat by omega)
  have hmt : Match env cS m1 := by
    have e1 : (Sym.ptr 1 0).eval env = addrOf topologyLabel := BitVec.add_zero _
    have e2 : (Sym.ptr 2 0).eval env = ib m0 + BitVec.ofNat 64 32 := BitVec.add_zero _
    have e3 : (Sym.ptr 3 0).eval env = ib m0 + BitVec.ofNat 64 24 := BitVec.add_zero _
    have hrs : m1.regs.get64 .rsp = (Sym.ptr 0 16).eval env := (BitVec.sub_add_cancel (rspOf m1) 16#64).symm
    exact { match_ofMachine_ro (m := m1) (ro := [3]) (sregions := [24, 16, 8, 8]) (regions := Ws ++ Rs)
        (vars := fun _ ↦ 0) (ret := (Host.addrOf (k' + 8)).toBitVec) (labels := [])
        (known := [(.rsp, .ptr 0 16), (.rdi, .ptr 3 0)]) ⟨rfl, rfl, rfl, rfl, trivial⟩
        ⟨hrs, (hdi.trans a.rsi).trans e3.symm, trivial⟩ trivial (bounds := []) trivial (aliases := []) trivial with
      known := fun w hw ↦ by
        have hw : w ∈ [(⟨2, 0, 8, .ptr 1 0⟩ : Write), ⟨3, 0, 8, .ptr 2 0⟩] := hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · have := WordAt.bytes (b := ib m0 + BitVec.ofNat 64 32) (o := 0) (n := 8) (x := addrOf topologyLabel)
            (d := m1.dmem) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact ccap)
          exact fun i hi ↦ (this i hi).trans (by rw [e1])
        · have := WordAt.bytes (b := ib m0 + BitVec.ofNat 64 24) (o := 0) (n := 8) (x := ib m0 + BitVec.ofNat 64 32)
            (d := m1.dmem) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact cdata)
          exact fun i hi ↦ (this i hi).trans (by rw [e2]) }
  refine walk_run hp wC hwf (fun lf hlf ↦ ?_) rfl hmt [(0, 0, 16), (2, 0, 8)] (fun lf hlf ↦ ?_)
    fun lf hlf st hl hk hs ↦ ?_
  · rcases List.mem_cons.mp hlf with rfl | hlf
    · exact trivial
    · rw [List.mem_singleton] at hlf
      subst hlf
      exact rfl
  · rcases List.mem_cons.mp hlf with rfl | hlf
    · decide +kernel
    · rw [List.mem_singleton] at hlf
      subst hlf
      decide +kernel
  -- what the closure wrote so far
  have hV3 : ∀ p, InLim env [(0, 0, 16), (2, 0, 8)] p →
      ((rspOf m0).toNat - 64 - j ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - 48 - j) ∨
        ((rspOf m0).toNat - 16 ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - 8) := fun p ⟨q, hq, b, sz, hb, h3, h4⟩ ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> cases hb <;> simp only at h3 h4
    · left; omega
    · right; omega
  have hB3 := hB2.write h.wr hk hs fun p hp ↦ .inl (.inl (h.scr.2 (by have := hV3 p hp; omega)))
  rcases List.mem_cons.mp hlf with rfl | hlf
  · -- the captures taken before: their word is `TOPOLOGY`'s address, not `0`
    obtain ⟨-, hcond, -⟩ := hl
    have h0 := hcond.1
    have e1 : (Sym.ptr 1 0).eval env = addrOf topologyLabel := BitVec.add_zero _
    simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h0
    exact absurd (e1.symm.trans h0) ht0
  -- `perf_cores`
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm3, -, hpc⟩ := hl
  have hrsp3 : rspOf st.data = rspOf m1 - 16#64 := (hm3.regs .rsp (.ptr 0 0) rfl).trans (BitVec.add_zero _)
  have hrbx3 : reg st.data .rbx = addrOf topologyLabel := (hm3.regs .rbx (.ptr 1 0) rfl).trans (BitVec.add_zero _)
  have hrj3 : rspOf st.data = rspOf m0 - BitVec.ofNat 64 (48 + (j + 16)) := by
    apply BitVec.eq_of_toNat_eq
    rw [hrsp3, hcb, toNat_sub_of_le (by omega)]
    omega
  have hsv3 : ∀ r, calleeSaved r = true → r ≠ .rbx → reg st.data r = reg m1 r := fun r hc hx ↦ by
    have sv : wC.S1.reg r = some (.reg r) := by
      cases r <;> first | (cases hc; done) | exact absurd rfl hx | rfl
    exact hm3.regs r _ sv
  -- memory since the entry
  have hs03 : SameOutside m0.dmem st.data.dmem fun p ↦
      scratchRet m0 (Sc + 176) p ∨ InRange (addrOf topologyLabel) 24 p := fun p hp ↦ by
    have hn : ¬ ((rspOf m0).toNat - (Sc + 176) ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat + 8) := fun hc ↦
      hp (.inl (h.srt.2 hc))
    refine (hs p fun hq ↦ hn (by have := hV3 p hq; omega)).trans ((hs1 p fun hq ↦ ?_).trans
      (a.same p fun hq ↦ hn (by omega)))
    rcases hV1 p hq with hq | hq
    · exact hn (by omega)
    · exact hp (.inr (word_part h hq).1)
  have hal3 : (rspOf st.data).toNat % 16 = 8 := by
    rw [hrsp3, hcb]
    rw [hr1] at hal
    omega
  have hkeys := h.keys.frame (fun p hp ↦ hk p (hk1 p (a.kept p hp))) hs03 (fun p hp ↦ (h.off p hp).2.2)
    (fun p hp ↦ scratchRet_down h.pre.1 hrj3 (S' := Sc) (by omega) hp) hal3
  have hpre : CallPre rt Sc σ st.data := ⟨hB3.rtPre h.pre no_take hrj3 (by omega), hm3.df.trans hdf, hal3⟩
  refine Eventually.bind (run_at hpc.1 (hcore σ st.data ⟨hpre, hkeys⟩)) fun st2 h2 ↦ ?_
  refine h2.elim ?_ fun hstop ↦ .done _ (.inr hstop)
  rintro ⟨hpc2, hrsp2, σ', e, hT1, hT2, hrand⟩
  -- `perf_cores` writes the same bytes from the setup's entry
  have hcw : ∀ p, CoreWrites tb st.data p → CoreWrites tb m0 p := fun p hp ↦
    hp.imp id fun hp ↦ hp.imp id fun hp ↦ hp.imp id fun ⟨hn, hp⟩ ↦
      ⟨fun hw ↦ hn (hw.of_agree fun i hi ↦ hs03 _ fun hq ↦ by
      have hin : InRange (hashKeysCell tb) keysBytes (hashKeysCell tb + 16#64 + BitVec.ofNat 64 i) := by
        rw [addr_add]
        exact inRange_at h.keys.2.1 (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi 16) (by decide))
      have := h.keys.2.2.2.1 _ hin
      exact hq.elim this.1 this.2.2.1), hp⟩
  have hsc3 : ∀ {p : BitVec 64}, scratch st.data Sc p → p.toNat < (rspOf m0).toNat - 64 - j ∧
      scratch m0 (Sc + 176) p := fun {p} hp ↦ by
    have hn : (rspOf st.data).toNat = (rspOf m0).toNat - 64 - j := by rw [hrsp3, hcb]
    rw [scratch_iff (by omega), hn] at hp
    exact ⟨hp.2, h.scr.2 (by omega)⟩
  have hB4 : Body rt σ [] (W Sc tb m0) σ.live m0 σ' [] st2.data := by
    have := hB3.call e (L' := []) (List.Perm.refl _) fun p hp ↦ .inl (hp.elim (fun hp ↦ .inr (.inr (hcw p hp)))
      fun hp ↦ .inl (hsc3 hp).2)
    rwa [List.append_nil] at this
  -- a byte of the setup's that `perf_cores` leaves alone
  have still : ∀ p, (scratchRet m0 (Sc + 176) p ∧ (rspOf m0).toNat - 64 - j ≤ p.toNat) ∨
      InRange (addrOf topologyLabel) 24 p → st2.data.dmem.get? p = st.data.dmem.get? p := fun p hp ↦ by
    have hz : ¬ Zone σ [] m0 p := hp.elim (fun hp ↦ (h.stack hp.1).2) fun hp ↦ (h.topo hp).2
    have hmp : (st.data.dmem.get? p).isSome := hB3.kept p hz
      (hp.elim (fun hp ↦ (h.stack hp.1).1) fun hp ↦ (h.topo hp).1)
    refine e.post.2.2.2.1 p fun hq ↦ ?_
    rcases hq with hq | hq | (hq | hq) | hq
    · exact hz (.inl hq)
    · have := hsc3 hq
      rcases hp with hp | hp
      · omega
      · exact (h.off p hp).1 (h.scr_ret this.2)
    · have := h.core (hcw p hq)
      exact hp.elim (fun hp ↦ this.2.2.1 hp.1) this.2.2.2.1
    · exact not_inBlks_nil hq
    · exact not_isNone_of_isSome hmp hq
  -- the closure's end
  have hrsp2' : rspOf st2.data = rspOf m1 - 16#64 + BitVec.ofInt 64 8 := by rw [hrsp2, hrsp3]; rfl
  have hrbx2 : reg st2.data .rbx = addrOf topologyLabel := (e.post.1.1 .rbx rfl).trans hrbx3
  let env2 : Env := Env.ofMachine st2.data [(rspOf m1 - 16#64, 24), (addrOf topologyLabel, 16)] (fun _ ↦ 0) 0
  have hwf2 : env2.WFRo := wfRo_split [(rspOf m1 - 16#64, 24), (addrOf topologyLabel, 16)] [] rfl rfl
    (fun r hr ↦ by
      rw [List.append_nil] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨fun i hi ↦ hB4.stack h.pre no_take _ (hfr i hi), hfn⟩
      · exact ⟨fun i hi ↦ have hq := inRange_at h.nw (show i < 24 by have : i < 16 := hi; omega)
        hB4.kept _ (h.topo hq).2 (h.topo hq).1, hcn⟩)
    (.cons (fun q hq ↦ by rw [List.mem_singleton] at hq; subst hq; exact hfc) (List.pairwise_singleton _ _))
    fun _ _ _ hr ↦ nomatch hr
  have hmt2 : Match env2 dS st2.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hrsp2', hrbx2.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  -- the frame's words
  have fw : ∀ (o : Nat) (x : BitVec 64), o + 8 ≤ 24 →
      WordAt st.data.dmem (rspOf m1 - 16#64 + BitVec.ofNat 64 o) 8 x.toNat →
      (Sym.load 0 o 8).eval env2 = x := fun o x ho hw ↦ by
    refine (load_word (env := env2) (r := 0) (off := o) (n := 8) (v := x.toNat) rfl
      (hw.of_agree fun i hi ↦ still _ (.inl ?_))).trans
      (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    rw [addr_add]
    exact ⟨hfr _ (by omega), by rw [toNat_add_of_lt (by omega), hcb]; omega⟩
  have wrbx : WordAt st.data.dmem (rspOf m1 - 16#64 + BitVec.ofNat 64 8) 8 (reg m1 .rbx).toNat :=
    word_written hm3 (r := 0) (n := 8) (b := rspOf m1 - 16#64) (sz := 24) rfl (by decide) (v := .reg .rbx)
      (by decide +kernel) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  have h16 : rspOf m1 - 16#64 + BitVec.ofNat 64 16 = rspOf m1 := BitVec.sub_add_cancel _ _
  have wret : WordAt st.data.dmem (rspOf m1 - 16#64 + BitVec.ofNat 64 16) 8 (retOf m1).toBitVec.toNat := by
    have hw := wordAt_ret (m := m1) fun i hi ↦ by
      have := hfm (16 + i) (by omega)
      rwa [← addr_add, h16] at this
    rw [h16]
    refine hw.of_agree fun i hi ↦ hs _ fun hq ↦ ?_
    have hq := hV3 _ hq
    rw [toNat_add_of_lt (by omega)] at hq
    omega
  refine walk_run hp wD hwf2 (fun lf hlf ↦ ?_) (hpc2.trans hpc.2) hmt2 [(1, 0, 16)] (fun lf hlf ↦ ?_)
    fun lf hlf st3 hl3 hk3 hs3 ↦ ?_ <;> rw [List.mem_singleton] at hlf <;> subst hlf
  · exact trivial
  · decide +kernel
  obtain ⟨hm5, -, hpc5⟩ := hl3
  have hV5 : ∀ p, InLim env2 [(1, 0, 16)] p → InRange (addrOf topologyLabel) 24 p ∧
      p.toNat < (addrOf topologyLabel).toNat + 16 := fun p ⟨q, hq, b, sz, hb, h3, h4⟩ ↦ by
    rw [List.mem_singleton] at hq
    subst hq
    cases hb
    simp only at h3 h4
    exact ⟨by rw [Sym.inRange_iff hnw]; omega, by omega⟩
  have hB5 := hB4.write h.wr hk3 hs3 fun p hp ↦ .inl (.inr (.inl (hV5 p hp).1))
  have wT := word_written hm5 (r := 1) (o := 0) (n := 8) (b := addrOf topologyLabel) (sz := 16) rfl (by decide)
    (v := .reg .rax) (by decide +kernel) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  have w0 := word_written hm5 (r := 1) (o := 8) (n := 8) (b := addrOf topologyLabel) (sz := 16) rfl (by decide)
    (v := .lit 0) (by decide +kernel) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at wT
  refine .done _ (.inl ⟨?_, ?_, ⟨⟨fun r hc ↦ ?_, ?_⟩, (hm5.df.trans e.df), fun p hp ↦ ?_, ?_⟩, σ',
    (reg st2.data .rax).toNat, hB5, wT, w0, hT1, hT2, ?_⟩)
  · refine (show st3.pc = Int64.ofBitVec _ from hpc5).trans ?_
    rw [fw 16 (retOf m1).toBitVec (by decide) wret]
    exact Int64.ofBitVec_toBitVec _
  · refine (hm5.regs .rsp (.ptr 0 24) rfl).trans ?_
    show rspOf m1 - 16#64 + BitVec.ofInt 64 24 = rspOf m1 + 8#64
    rw [show BitVec.ofInt 64 24 = BitVec.ofNat 64 (16 + 8) by decide, ← addr_add, BitVec.sub_add_cancel]
  · by_cases hx : r = .rbx
    · subst hx
      exact (hm5.regs .rbx (.load 0 8 8) rfl).trans (fw 8 _ (by decide) wrbx)
    · have sv : wD.S0.reg r = some (.reg r) := by
        cases r <;> first | (cases hc; done) | exact absurd rfl hx | rfl
      exact (hm5.regs r _ sv).trans ((e.post.1.1 r hc).trans (hsv3 r hc hx))
  · exact fun p ho hp ↦ hk3 p (e.post.1.2 p (fun h ↦ h.elim ho not_inBlks_nil) (hk p hp))
  · -- `Once::call`'s stack and its word
    have hq : (scratchRet m0 (Sc + 176) p ∧ (rspOf m0).toNat - 48 - j ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - 40) ∨
        InRange (addrOf topologyLabel + 16#64) 4 p := by
      rcases hp with hp | hp
      · left
        have hd : (rspOf m - rspOf m1).toNat = j := by rw [BitVec.toNat_sub, hr1, hm]; omega
        rw [hd, inRange_num hr1 (by omega)] at hp
        exact ⟨h.srt.2 (by omega), by omega, by omega⟩
      · right
        rwa [a.rdi] at hp
    have h5 : ¬ InLim env2 [(1, 0, 16)] p := fun hc ↦ hq.elim (fun hq ↦ (h.off p (hV5 p hc).1).1 hq.1) fun hq ↦ by
      have h6 := (word_part h hq).2
      have h7 := (hV5 p hc).2
      omega
    have h3 : ¬ InLim env [(0, 0, 16), (2, 0, 8)] p := fun hc ↦ by
      have hc := hV3 p hc
      rcases hq with hq | hq
      · omega
      · exact (h.off p (word_part h hq).1).1 (h.srt.2 (by omega))
    exact (hs3 p h5).trans ((still p (hq.imp (fun hq ↦ ⟨hq.1, by omega⟩) fun hq ↦ (word_part h hq).1)).trans (hs p h3))
  · refine (HoleKept.of_sameOutside hs fun p hp ↦ ?_).trans (e.hole.trans (HoleKept.of_sameOutside hs3 fun p hp ↦ ?_))
    · exact hB2.stack h.pre no_take p (h.srt.2 (by have := hV3 p hp; omega))
    · exact hB4.kept p (h.topo (hV5 p hp).1).2 (h.topo (hV5 p hp).1).1
  · exact h.random (hrand hkeys.2.2.2.2.2.1.1) (SameOutside.mono hs3 fun p hp ↦ .inr (hV5 p hp).1)

/-- What the setup's run reaches. -/
def Goal (rt : Runtime) (Sc : Nat) (σ : RtState) (tb : BitVec 64) (m0 : MachineData) (Stp : MachineState → Prop) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ∃ σ' T,
    RtPost rt (Sc + 176) σ σ' (fun p ↦ InRange (addrOf topologyLabel) 24 p ∨ InStatics (topoStatics tb) p) m0 st.data ∧
    NoGift σ σ' m0 ∧ KeepsLive σ σ' ∧ TopologyAt T st.data.dmem ∧ T < 2 ^ 64 ∧ HoleKept m0 st.data ∧ NewFromRt σ σ' m0 ∧
    (StdUsable tb m0.dmem → StdUsable tb st.data.dmem) ∧ (RandomStatics m0.dmem → RandomStatics st.data.dmem) ∧ st.data.df = false) ∨
    AtStop st ∧ Stp st

/-- **From `Once::call`'s return** to the setup's. -/
theorem back (hp : NativeRustcX64.Placed codeI k) (h : Entry rt Sc σ tb m0) (a : AtOnce m0 m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 17)) (hrs : rspOf st.data = rspOf m + 8#64) (hsv : SavedOff σ.own m st.data)
    (hdf : st.data.df = false) {m2 : MachineData} (hc : ClosPost rt Sc σ tb m0 m2) (hk2 : Kept m2.dmem st.data.dmem)
    (hw0 : WordAt st.data.dmem (reg m .rdi) 4 0)
    (hs2 : SameOutside m2.dmem st.data.dmem
      (fun p ↦ InRange (reg m .rdi) 4 p ∨ scratch m (Sc + 16 + onceFrame) p)) :
    Eventually (step1 Host.exe) (Goal rt Sc σ tb m0 Stp) st := by
  obtain ⟨σ', T, hB, w1, w2, hT1, hT2, hrand⟩ := hc
  have hr := h.r0
  rw [a.rdi] at hw0 hs2
  have hB6 := hB.write h.wr hk2 hs2 fun p hp ↦ .inl (hp.elim (fun hp ↦ .inr (.inl (word_part h hp).1))
    fun hp ↦ .inl (h.once_scr a hp))
  let env : Env := Env.ofMachine st.data [(ib m0, 56)] (fun _ ↦ 0) 0
  refine walk_run hp wB (env := env) (wfRo_split [(ib m0, 56)] [] rfl rfl (fun r hr ↦ ?_) (List.pairwise_singleton _ _)
      fun _ _ _ hr ↦ nomatch hr) (fun lf hlf ↦ ?_) hpc
    (match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial) [] (fun lf hlf ↦ ?_)
    fun lf hlf st' hl hk hs ↦ ?_
  · rw [List.append_nil, List.mem_singleton] at hr
    subst hr
    exact ⟨fun i hi ↦ hB6.stack h.pre no_take _ (h.frame hi), h.ib_nw⟩
  · rw [List.mem_singleton] at hlf
    subst hlf
    exact trivial
  · show rspOf st.data = ib m0 + BitVec.ofInt 64 8
    rw [hrs, a.rsp]
    rfl
  · rw [List.mem_singleton] at hlf
    subst hlf
    decide +kernel
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm, -, hpc'⟩ := hl
  have hsm : SameOutside st.data.dmem st'.data.dmem fun _ ↦ False := fun p _ ↦ hs p fun ⟨q, hq, _⟩ ↦ nomatch hq
  have hB7 := hB6.write h.wr hk hsm fun p hp ↦ hp.elim
  have hret : (Sym.load 0 48 8).eval env = (retOf m0).toBitVec := by
    have hw := wordAt_ret (m := m0) fun i hi ↦ (h.stack (h.srt.2 (by rw [toNat_add_of_lt (by omega)]; omega))).1
    refine (load_word (a := rspOf m0) (v := (retOf m0).toBitVec.toNat) (BitVec.sub_add_cancel _ _)
      (hB6.word hw (fun i hi ↦ (h.ret_off hi).1) fun i hi ↦ (h.ret_off hi).2)).trans
      (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have e := hB7.eff (S := Sc + 176) (G := fun p ↦ InRange (addrOf topologyLabel) 24 p ∨ CoreWrites tb m0 p) (give := [])
    (List.Perm.refl _) (List.Perm.refl _) (fun _ hp ↦ hp)
    (fun r hc ↦ by
      have sv : wB.S0.reg r = some (.reg r) := by cases r <;> first | (cases hc; done) | rfl
      exact (hm.regs r _ sv).trans ((hsv.1 r hc).trans (a.saved r hc))) (hm.df.trans hdf)
  -- `TOPOLOGY`'s counts, which `Once::call` left alone
  have cnt : ∀ (o v : Nat), o + 8 ≤ 16 → WordAt m2.dmem (addrOf topologyLabel + BitVec.ofNat 64 o) 8 v →
      WordAt st'.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 o) 8 v := fun o v ho hw ↦
    hw.of_agree fun i hi ↦ (hsm _ id).trans (hs2 _ fun hq ↦ by
      rw [addr_add] at hq
      have hnw : (addrOf topologyLabel).toNat + 24 ≤ 2 ^ 64 := h.nw
      rcases hq with hq | hq
      · have := (word_part h hq).2
        rw [toNat_add_of_lt (by omega)] at this
        omega
      · exact (h.off _ (inRange_at h.nw (by omega))).1 (h.scr_ret (h.once_scr a hq)))
  have c0 := cnt 0 T (by decide) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact w1)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at c0
  refine .done _ (.inl ⟨?_, ?_, σ', T, rtPost_mono e.post (fun p hp ↦ ?_) fun _ h ↦ absurd h not_inBlks_nil, e.noGift, e.keepsLive,
    ⟨T, 0, c0, cnt 8 0 (by decide) w2, hw0.of_agree fun i hi ↦ hsm _ id, rfl, hT1⟩, hT2, e.hole, e.newFromRt,
    h.usable hB7, fun _ ↦ ?_, e.df⟩)
  · refine (show st'.pc = Int64.ofBitVec _ from hpc').trans ?_
    rw [hret]
    exact Int64.ofBitVec_toBitVec _
  · refine (hm.regs .rsp (.ptr 0 56) rfl).trans ?_
    show rspOf m0 - 48#64 + BitVec.ofInt 64 56 = rspOf m0 + 8#64
    rw [show BitVec.ofInt 64 56 = BitVec.ofNat 64 (48 + 8) by decide, ← addr_add, BitVec.sub_add_cancel]
  · rcases hp with (hp | hp) | hp
    · exact .inl hp
    · exact .inr (core_statics hp)
    · exact absurd hp not_inBlks_nil
  · refine h.random (h.random hrand (SameOutside.mono hs2 fun p hp ↦ ?_)) (SameOutside.mono hsm fun _ hp ↦ hp.elim)
    exact hp.elim (fun hp ↦ .inr (word_part h hp).1) fun hp ↦ .inl (h.scr_ret (h.once_scr a hp))

/-- **The setup with `TOPOLOGY` fresh.** -/
theorem init_fresh (hp : NativeRustcX64.Placed codeI k) (hp' : NativeRustcX64.Placed codeC k') (honce : OnceCallSpec rt (Sc + 16))
    (hcore : PerfCoresIn Stp rt Sc tb) (ht0 : addrOf topologyLabel ≠ 0) (h : Entry rt Sc σ tb m0) :
    Eventually (step1 Host.exe) (Goal rt Sc σ tb m0 Stp) ⟨m0, Host.addrOf (k + 0)⟩ := by
  refine Eventually.bind (to_once hp h) fun st1 ⟨hpc1, hret1, a⟩ ↦ ?_
  have hr := h.r0
  have hm : (rspOf st1.data).toNat = (rspOf m0).toNat - 48 := by rw [a.rsp, h.ib_toNat]
  have hclos : ∀ m, m = st1.data → SpecOrStopIn Stp (Kraken.label! topoOnceClosureLabel) (OnceCallback rt (Sc + 16) σ m)
      (fun m1 m2 ↦ OnceReturn σ m m1 m2 ∧ ClosPost rt Sc σ tb m0 m2) := by
    rintro m rfl m1 hcb
    rw [show Kraken.label! topoOnceClosureLabel = Host.addrOf (k' + 0) from hp'.label (j := 0) rfl]
    exact closure hp' hcore h a hcb ht0
  -- what the frame's writes leave alone
  have keep : ∀ p, ¬ scratchRet m0 (Sc + 176) p → st1.data.dmem.get? p = m0.dmem.get? p := fun p hn ↦
    a.same p fun hq ↦ hn (h.srt.2 (by omega))
  have hw3 : WordAt st1.data.dmem (reg st1.data .rdi) 4 3 := by
    rw [a.rdi]
    exact h.word.of_agree fun i hi ↦ keep _ (h.off _ (by
      rw [show addrOf topologyLabel + 16#64 + BitVec.ofNat 64 i = addrOf topologyLabel + BitVec.ofNat 64 (16 + i) from
        addr_add _ _ _]
      exact inRange_at h.nw (by omega))).1
  have hvt : WordAt st1.data.dmem (reg st1.data .rdx + 32#64) 8
      (Kraken.label! topoOnceClosureLabel).toBitVec.toNat := by
    rw [a.rdx]
    exact h.vt.of_agree fun i hi ↦ keep _ (h.voff _ (inRange_at h.vnw hi)).1
  have h16 : (addrOf topologyLabel + 16#64).toNat = (addrOf topologyLabel).toNat + 16 := by
    have hnw : (addrOf topologyLabel).toNat + 24 ≤ 2 ^ 64 := h.nw
    exact toNat_add_of_lt (by omega)
  have hrt1 : RtPre rt (Sc + 16 + onceFrame) σ st1.data := (h.body1 a).rtPre h.pre no_take (j := 48) a.rsp
    (by unfold onceFrame; omega)
  refine run_at hpc1 (Eventually.bind (honce Stp σ (Kraken.label! topoOnceClosureLabel) (fun m ↦ m = st1.data)
    (fun _ _ m2 ↦ ClosPost rt Sc σ tb m0 m2)
    hclos st1.data ⟨rfl, hrt1, a.df, ?_, .inl hw3, ?_, fun p hp ↦ ?_,
      fun l hl i hi hq ↦ ?_, hvt, by rw [a.rdx]; exact h.vnw, fun p hp ↦ ?_,
      h.err.frame a.kept fun p hp ↦ h.once_ret a hp, ?_⟩) fun st2 hst2 ↦ ?_)
  · have := h.al
    rw [hm]
    omega
  · rw [a.rdi]
    have hnw := h.nw
    unfold NoWrap at hnw ⊢
    omega
  · rw [a.rdi] at hp
    exact ⟨h.own p (word_part h hp).1, fun hq ↦ (h.off p (word_part h hp).1).1 (h.once_ret a hq)⟩
  · rw [a.rdi] at hq
    exact h.got l hl i hi (word_part h hq).1
  · rw [a.rdx] at hp
    exact ⟨fun hq ↦ (h.voff p hp).1 (h.once_ret a hq), by rw [a.rdi]; exact (h.voff p hp).2⟩
  · have ho := h.errOff
    rw [a.rdi]
    unfold Apart at ho ⊢
    omega
  · rcases hst2 with ⟨hpc2, hr2, hsv, hdf2, hpost, -, -⟩ | hs
    · obtain ⟨m1, m2, -, -, hq, hk2, hw0, hs2⟩ := hpost hw3
      exact back hp h a (hpc2.trans hret1) hr2 hsv hdf2 hq hk2 hw0 hs2
    · exact .done _ (.inr hs)

/-- **The setup with `TOPOLOGY` complete** returns at once. -/
theorem init_done {S T : Nat} (hp : NativeRustcX64.Placed codeI k) (h0 : RtPre rt (Sc + 176) σ m0)
    (hmp : Mapped m0.dmem (addrOf topologyLabel) 24) (hnw : NoWrap (addrOf topologyLabel) 24)
    (hoff : ∀ p, InRange (addrOf topologyLabel) 24 p → ¬ scratchRet m0 (Sc + 176) p) (hdf : m0.df = false)
    (ht : TopologyAt T m0.dmem) (hT : T < 2 ^ 64) (hS : S = Sc) :
    Eventually (step1 Host.exe) (Goal rt S σ tb m0 Stp) ⟨m0, Host.addrOf (k + 0)⟩ := by
  subst hS
  have h1 := h0.1.1
  have h2 := h0.1.2.1
  have hb : (ib m0).toNat = (rspOf m0).toNat - 48 := toNat_sub_of_le (S := 48) (by omega)
  have hfr : ∀ i < 56, scratchRet m0 (S + 176) (ib m0 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [scratchRet_iff h1 h2, toNat_add_of_lt (by omega)]
    omega
  obtain ⟨pf, ef, t1, t2, t3, t4⟩ := id ht
  refine walk_run hp wZ (init_wf (ret := 0) (fun i hi ↦ stackOk_mapped h0.1 (hfr i hi)) (by unfold NoWrap; omega)
      hmp hnw
      fun i hi hq ↦ hoff _ hq (hfr i hi)) (fun lf hlf ↦ ?_) rfl (init_match rfl (by decide) t3) [] (fun lf hlf ↦ ?_)
    fun lf hlf st hl hk hs ↦ ?_ <;> rw [List.mem_singleton] at hlf <;> subst hlf
  · exact trivial
  · decide +kernel
  obtain ⟨hm, -, hpc⟩ := hl
  have hsm : SameOutside m0.dmem st.data.dmem fun _ ↦ False := fun p _ ↦ hs p fun ⟨q, hq, _⟩ ↦ nomatch hq
  have hB : Body rt σ [] (fun _ ↦ False) σ.live m0 σ [] st.data :=
    (Body.start h0 (List.Perm.refl _)).write ⟨fun _ h ↦ h.elim, fun _ _ _ _ h ↦ h⟩ hk hsm fun _ h ↦ h.elim
  have e := hB.eff (S := S + 176) (G := NoG) (give := []) (List.Perm.refl _) (List.Perm.refl _) (fun _ h ↦ h.elim)
    (fun r hc ↦ by
      have sv : wZ.S0.reg r = some (.reg r) := by cases r <;> first | (cases hc; done) | rfl
      exact hm.regs r _ sv) (hm.df.trans hdf)
  have hret : (Sym.load 0 48 8).eval (Env.ofMachine m0 [(ib m0, 56), (addrOf topologyLabel, 24)] (fun _ ↦ 0) 0) =
      (retOf m0).toBitVec := by
    refine (load_word (a := rspOf m0) (v := (retOf m0).toBitVec.toNat) (BitVec.sub_add_cancel _ _)
      (wordAt_ret fun i hi ↦ stackOk_mapped h0.1 ?_)).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    rw [scratchRet_iff h1 h2, toNat_add_of_lt (by omega)]
    omega
  refine .done _ (.inl ⟨?_, ?_, σ, T, rtPost_mono e.post (fun p hp ↦ ?_) fun _ h ↦ absurd h not_inBlks_nil, e.noGift, e.keepsLive,
    ⟨pf, ef, t1.of_agree fun i _ ↦ hsm _ id, t2.of_agree fun i _ ↦ hsm _ id, t3.of_agree fun i _ ↦ hsm _ id, t4⟩, hT,
    e.hole, e.newFromRt, fun h ↦ stdUsable_of_agree h (fun _ _ ↦ hsm _ id) (fun _ _ ↦ hsm _ id)
      (fun _ _ ↦ hsm _ id) fun _ _ ↦ hsm _ id, fun h ↦ randomStatics_of_agree h fun _ _ _ _ ↦ hsm _ id, e.df⟩)
  · refine (show st.pc = Int64.ofBitVec _ from hpc).trans ?_
    rw [hret]
    exact Int64.ofBitVec_toBitVec _
  · refine (hm.regs .rsp (.ptr 0 56) rfl).trans ?_
    show rspOf m0 - 48#64 + BitVec.ofInt 64 56 = rspOf m0 + 8#64
    rw [show BitVec.ofInt 64 56 = BitVec.ofNat 64 (48 + 8) by decide, ← addr_add, BitVec.sub_add_cancel]
  · exact hp.elim (fun h ↦ h.elim) fun h ↦ absurd h not_inBlks_nil

/-- **`TOPOLOGY`'s setup meets its contract with each stop set `Stp`, and returns with the direction flag clear** that `perf_cores` keeps to, with 176 bytes of stack besides its `Sc`, from `Once::call`'s contract. The
setup's own stop, its captures taken twice, is not reached. `ht0`: the linker does not place `TOPOLOGY` at `0`, which the code takes for "taken". -/
theorem topologyInit_df (hp : NativeRustcX64.Placed codeI k) (hp' : NativeRustcX64.Placed codeC k') (honce : OnceCallSpec rt (Sc + 16))
    (hcore : PerfCoresIn Stp rt Sc tb) (ht0 : addrOf topologyLabel ≠ 0) : TopologyInitDfIn Stp rt (Sc + 176) tb := by
  rintro σ m0 ⟨pre, rfl, map, nw, off, got, rdy, srdy, kept, us, ⟨vt, vnw, voff⟩, rnd, im, err, errOff, df, al⟩
  rw [show Kraken.label! topologyInitLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  have fin : Eventually (step1 Host.exe) (Goal rt Sc σ (σ.tls 0) m0 Stp) ⟨m0, Host.addrOf (k + 0)⟩ := by
    rcases rdy with word | ⟨T, hT, ht⟩
    · refine init_fresh hp hp' honce hcore ht0 ⟨pre, map, nw, fun p hp ↦ ⟨(off p hp).1, fun ⟨r, hr, h⟩ ↦ ?_, fun r hr h ↦ ?_⟩,
        kept, got, err, errOff, df, al, word, fun p hp ↦ (off p hp).2.1, vt, vnw,
        fun p hp ↦ ⟨(voff p hp).1, (voff p hp).2.2⟩, .of_ready srdy rnd im⟩
      · exact (srdy.2.2 r (mem_std hr) p h).2.2 (.inl hp)
      · rcases List.mem_append.mp hr with hr | hr
        · exact (srdy.2.2 r (mem_hrk hr) p h).2.2 (.inl hp)
        · exact (off p hp).2.2 r hr h
    · exact init_done hp pre map nw (fun p hp ↦ (off p hp).1) df ht hT rfl
  exact fin.mono fun _ h ↦ Or.imp (fun ⟨h1, h2, σ', T, a, b, c, d, e, f, g, u, v, w⟩ ↦
    ⟨h1, h2, σ', T, a, b, c, d, e, f, g, u us, v rnd.1, w⟩) id h

/-- `topologyInit_df` without the flag. -/
theorem topologyInit_in (hp : NativeRustcX64.Placed codeI k) (hp' : NativeRustcX64.Placed codeC k')
    (honce : OnceCallSpec rt (Sc + 16)) (hcore : PerfCoresIn Stp rt Sc tb) (ht0 : addrOf topologyLabel ≠ 0) :
    TopologyInitIn Stp rt (Sc + 176) tb :=
  (topologyInit_df hp hp' honce hcore ht0).init

end Run

end

#guard_axioms topologyInit_df
#guard_axioms topologyInit_in

end ProverAsm.Runtime.Topo.Init
