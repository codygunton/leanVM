module

public import ProverAsm.Runtime.LibcWitness.Pinned.TopoCore
public import ProverAsm.Runtime.LibcWitness.Pinned.Host
public import ProverAsm.Runtime.OnceSlot
public import ProverAsm.Runtime.X64.Topology.InitDf
public import ProverAsm.Commit.X64.Keep.DmemExt
public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyTopologyClosure0
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyTopologyClosure0
public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyTopologyClosure02
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyTopologyClosure02

/-!
# `TOPOLOGY`'s setup on a host whose files cannot be opened

`topologyInit_stops`: the pinned setup meets `TopologyInitSpec` on a host where `open64` stops for a path whose byte
`12` is not `0` (`OpenStops`) and `sched_getaffinity` stops:

- `TOPOLOGY` complete: the setup returns at once, with the contract's whole postcondition;
- `TOPOLOGY` fresh: `Once::call`, the closure, `perf_cores`, and a stop (`perfCores_stops`). **It never returns.**

`topologyInit_witness` is that on the witness's host: its C library, the pinned `Once::call`, an `open64` as above, and
`stopAt` at the label `sched_getaffinity`.

**What it shows: the contracts are satisfiable with a cold stop.** The setup's contract holds of the pinned code
together with the other contracts, on a host whose cold start always stops.

**What it does not show: one successful cold or warm start of a process.** With `TOPOLOGY` fresh no run on this host
returns. An example of a run that returns needs an `open64` and a `sched_getaffinity` that return, and the contracts of
the C library's file functions. Do not use this theorem to discharge the setup's contract for a real process.
-/

namespace ProverAsm.Runtime.LibcWitness.TopoStop

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Topo
open ProverAsm.Runtime.Topo.HashSet (wst wstep wenv_wf Win)
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped inRange_num
  not_isNone_of_isSome)

@[expose] public section

/-- The setup's code, and its closure's. -/
abbrev codeI : List Directive := ProverX64V3Clmul.Pool.TopologyTopologyClosure0.code
abbrev codeC : List Directive := ProverX64V3Clmul.Pool.TopologyTopologyClosure02.code

/-- The base of the setup's frame, entered at `m0`. -/
abbrev ib (m0 : MachineData) : BitVec 64 := HashSet.fr 48 m0

/-- What the stopping `perf_cores` reads of the image: the path and the slots of `sched_getaffinity` and `open64`. -/
def coreReads [Kraken.Labels] : List Blk :=
  [((Kraken.label! pathL).toBitVec, 17), (gotAddr "sched_getaffinity", 8), (gotAddr "open64", 8)]

/-- **The entry with `TOPOLOGY` fresh**: the contract's clauses that the stopping run needs, named. -/
structure Entry [Kraken.Labels] (rt : Runtime) (Sc : Nat) (σ : RtState) (m0 : MachineData) : Prop where
  pre : RtPre rt (Sc + 176) σ m0
  map : Mapped m0.dmem (addrOf topologyLabel) 24
  nw : NoWrap (addrOf topologyLabel) 24
  off : ∀ p, InRange (addrOf topologyLabel) 24 p → ¬ scratchRet m0 (Sc + 176) p
  own : ∀ p, InRange (addrOf topologyLabel) 24 p → ¬ σ.own p
  got : GotApart (addrOf topologyLabel) 24
  err : OnceErrnoSlot (Sc + 176) m0
  errOff : Apart (addrOf topologyLabel) 24 (gotAddr "__errno_location") 8
  df : m0.df = false
  al : (rspOf m0).toNat % 16 = 8
  word : WordAt m0.dmem (addrOf topologyLabel + 16#64) 4 3
  vt : WordAt m0.dmem (addrOf topoOnceVtableLabel + 32#64) 8 (Kraken.label! topoOnceClosureLabel).toBitVec.toNat
  vnw : NoWrap (addrOf topoOnceVtableLabel + 32#64) 8
  voff : ∀ p, InRange (addrOf topoOnceVtableLabel + 32#64) 8 p →
    ¬ scratchRet m0 (Sc + 176) p ∧ ¬ InRange (addrOf topologyLabel + 16#64) 4 p
  reads : ∀ r ∈ coreReads, CallerBytes σ (Sc + 176) m0 r.1 r.2 ∧
    ∀ i < r.2, ¬ InRange (addrOf topologyLabel) 24 (r.1 + BitVec.ofNat 64 i)
  nul : (Kraken.label! nulL).toBitVec.toNat % 4 = 0
  affB : SlotBound m0 "sched_getaffinity"
  opnB : SlotBound m0 "open64"

/-- What the setup writes before it stops. -/
def WI [Kraken.Labels] (Sc : Nat) (m0 : MachineData) (p : BitVec 64) : Prop :=
  scratch m0 (Sc + 176) p ∨ InRange (addrOf topologyLabel) 24 p

/-- **At `Once::call`'s entry** `m`: RDI the `Once` word, RSI the closure's data word, `24` above the frame's base,
which points to the captures `8` above it, whose word is `TOPOLOGY`'s address; RDX the vtable. -/
structure AtOnce [Host] (m0 m : MachineData) : Prop where
  rsp : rspOf m = ib m0
  rdi : reg m .rdi = addrOf topologyLabel + 16#64
  rsi : reg m .rsi = ib m0 + BitVec.ofNat 64 24
  rdx : reg m .rdx = addrOf topoOnceVtableLabel
  kept : Kept m0.dmem m.dmem
  same : SameOutside m0.dmem m.dmem fun p ↦ (rspOf m0).toNat - 48 ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat
  data : WordAt m.dmem (ib m0 + BitVec.ofNat 64 24) 8 (ib m0 + BitVec.ofNat 64 32).toNat
  cap : WordAt m.dmem (ib m0 + BitVec.ofNat 64 32) 8 (addrOf topologyLabel).toNat
  df : m.df = false

/-- The setup's entry: region `0` its 48 bytes of frame and the return address, `1` `TOPOLOGY`, its `Once` word `v`. -/
def iS (v : Nat) : SState := wst [56, 24] [] [(.rsp, .ptr 0 48)] [(topologyLabel, 1)] [⟨1, 16, 4, .lit v⟩]

/-- The closure's entry: region `0` the saved RBX, a call's return address and its own; `1` `TOPOLOGY`'s counts; `2` the
captures' word; read only, `3` the word that points to it. -/
def cS : SState :=
  wst [24, 16, 8, 8] [3] [(.rsp, .ptr 0 16), (.rdi, .ptr 3 0)] [] [⟨2, 0, 8, .ptr 1 0⟩, ⟨3, 0, 8, .ptr 2 0⟩]

end

set_option Elab.async false

sym_walk wI := run codeI ProverX64V3Clmul.Pool.TopologyTopologyClosure0.jumpTargets [] 0 (iS 3)
sym_walk wZ := run codeI ProverX64V3Clmul.Pool.TopologyTopologyClosure0.jumpTargets [] 0 (iS 0)
sym_walk wC := run codeC ProverX64V3Clmul.Pool.TopologyTopologyClosure02.jumpTargets [12] 0 cS
sym_walk wU := run codeC ProverX64V3Clmul.Pool.TopologyTopologyClosure02.jumpTargets [] 12
  (wst [24] [] [(.rsp, .ptr 0 8)])

public section

/-! ## The entry's facts -/

section Nums
variable [Host] {rt : Runtime} {Sc : Nat} {σ : RtState} {m0 m : MachineData} {p : BitVec 64}

theorem Entry.r0 (h : Entry rt Sc σ m0) : Sc + 176 ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨h.pre.1.1, h.pre.1.2.1⟩

theorem Entry.ib_toNat (h : Entry rt Sc σ m0) : (ib m0).toNat = (rspOf m0).toNat - 48 :=
  toNat_sub_of_le (S := 48) (by have := h.r0; omega)

theorem Entry.ib_add (h : Entry rt Sc σ m0) {o : Nat} (ho : o < 56) :
    (ib m0 + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - 48 + o := by
  have := h.r0
  rw [toNat_add_of_lt (by rw [h.ib_toNat]; omega), h.ib_toNat]

theorem Entry.srt (h : Entry rt Sc σ m0) : scratchRet m0 (Sc + 176) p ↔
    (rspOf m0).toNat - (Sc + 176) ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat + 8 := scratchRet_iff h.r0.1 h.r0.2

theorem Entry.scr (h : Entry rt Sc σ m0) : scratch m0 (Sc + 176) p ↔
    (rspOf m0).toNat - (Sc + 176) ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat := scratch_iff h.r0.1

/-- **The setup's writes** are its own. -/
theorem Entry.wr (h : Entry rt Sc σ m0) : WrOk σ [] m0 (WI Sc m0) := by
  refine ⟨fun p hp ↦ ?_, fun l hl i hi hp ↦ ?_⟩
  · rcases hp with hp | hp
    · have hs := scr_ret h.pre.1 hp
      exact ⟨stackOk_mapped h.pre.1 hs, zone_off_stack h.pre no_blk hs⟩
    · have ho := h.own p hp
      obtain ⟨i, hi, rfl⟩ := inRange_off hp
      exact ⟨h.map i hi, fun hz ↦ hz.elim ho fun hz ↦ hz.elim (not_isNone_of_isSome (h.map i hi)) not_inBlks_nil⟩
  · rcases hp with hp | hp
    · exact h.pre.2.2.2.2.2 l hl i hi (scr_ret h.pre.1 hp)
    · exact h.got l hl i hi hp

omit [Host] in
/-- A range off the stack is a walk's. -/
theorem win_of {S n : Nat} {a : BitVec 64} (hn : 0 < n) (hm : Mapped m.dmem a n) (hw : NoWrap a n)
    (ho : ∀ p, InRange a n p → ¬ scratchRet m0 S p) : Win S m0 m (a, n) :=
  ⟨hn, hm, hw, fun _ hi ↦ ho _ (inRange_at hw hi)⟩

theorem Entry.frame (h : Entry rt Sc σ m0) {i : Nat} (hi : i < 56) :
    scratchRet m0 (Sc + 176) (ib m0 + BitVec.ofNat 64 i) := h.srt.2 (by have := h.r0; rw [h.ib_add hi]; omega)

/-- The setup's state at `Once::call`. -/
theorem Entry.body1 (h : Entry rt Sc σ m0) (a : AtOnce m0 m) :
    Body rt σ [] (WI Sc m0) σ.live m0 σ [] m :=
  (Body.start h.pre (List.Perm.refl _)).write h.wr a.kept a.same fun p hp ↦ .inl (.inl (h.scr.2 (by omega)))

/-- `Once::call`'s stack is the setup's. -/
theorem Entry.once_ret (h : Entry rt Sc σ m0) (a : AtOnce m0 m) (hp : scratchRet m (Sc + 16 + onceFrame) p) :
    scratchRet m0 (Sc + 176) p :=
  scratchRet_down (j := 48) h.pre.1 a.rsp (by unfold onceFrame; omega) hp

/-- The `Once` word is the last of `TOPOLOGY`'s three words. -/
theorem word_part (h : Entry rt Sc σ m0) (hp : InRange (addrOf topologyLabel + 16#64) 4 p) :
    InRange (addrOf topologyLabel) 24 p := by
  obtain ⟨i, hi, rfl⟩ := inRange_off hp
  rw [show addrOf topologyLabel + 16#64 + BitVec.ofNat 64 i = addrOf topologyLabel + BitVec.ofNat 64 (16 + i) from
    addr_add _ _ _]
  exact inRange_at h.nw (by omega)

end Nums

/-! ## The run -/

section Run
variable [Host] {k k' : Nat} {rt : Runtime} {Sc : Nat} {σ : RtState} {tb : BitVec 64} {m0 m m1 : MachineData}

/-- **A walk of the setup** from its entry, with `TOPOLOGY`'s `Once` word `v`. -/
theorem setup_walk {S v j : Nat} {lv : List Leaf} (hp : NativeRustcX64.Placed codeI k)
    (hw : run codeI ProverX64V3Clmul.Pool.TopologyTopologyClosure0.jumpTargets [] 0 (iS v) = some lv)
    (h0 : StackOk m0 S) (hS : 48 ≤ S) (ht : Win S m0 m0 (addrOf topologyLabel, 24)) (hv : v < 2 ^ 64)
    (hv' : WordAt m0.dmem (addrOf topologyLabel + 16#64) 4 v) (hj : HashSet.retsTo j lv = true)
    (lim : List (Nat × Nat × Nat)) (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true) {R : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ st', lf.Holds (HashSet.wenv 48 m0 [(addrOf topologyLabel, 24)] [] m0
      (Host.addrOf (k + j)).toBitVec) k st' → Kept m0.dmem st'.data.dmem → SameOutside m0.dmem st'.data.dmem
        (InLim (HashSet.wenv 48 m0 [(addrOf topologyLabel, 24)] [] m0 (Host.addrOf (k + j)).toBitVec) lim) →
          Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R ⟨m0, Host.addrOf (k + 0)⟩ := by
  refine wstep (F := 48) (m0 := m0) (Ws := [(addrOf topologyLabel, 24)]) (Rs := []) (j := j) hp hw
    ?_ rfl hj rfl ?_ ?_ ?_ (fun w hm ↦ ?_) trivial trivial lim hlim cont
  · refine wenv_wf h0 hS (fun _ hp ↦ stackOk_mapped h0 hp) (fun r hr ↦ ?_) (List.pairwise_singleton _ _)
      fun _ _ _ hr ↦ nomatch hr
    rw [List.append_nil, List.mem_singleton] at hr
    exact hr ▸ ht
  · exact ⟨rfl, rfl, trivial⟩
  · exact ⟨rsp_top rfl, trivial⟩
  · exact ⟨rfl, trivial⟩
  · rw [List.mem_singleton] at hm
    subst hm
    exact WordAt.bytes (o := 16) (x := BitVec.ofNat 64 v) (by rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv])

/-- A run from `st`, given from its data at the address `st` is at. -/
theorem run_at {R : MachineState → Prop} {st : MachineState} {pc : Int64} (hpc : st.pc = pc)
    (h : Eventually (step1 Host.exe) R ⟨st.data, pc⟩) : Eventually (step1 Host.exe) R st := by
  obtain ⟨d, q⟩ := st
  subst hpc
  exact h

/-- **From the entry to `Once::call`.** -/
theorem to_once (hp : NativeRustcX64.Placed codeI k) (h : Entry rt Sc σ m0) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Kraken.label! onceCallLabel ∧ AtOnce m0 st.data)
      ⟨m0, Host.addrOf (k + 0)⟩ := by
  have hr := h.r0
  have hb : (HashSet.fr 48 m0).toNat = (rspOf m0).toNat - 48 := h.ib_toNat
  refine setup_walk hp wI h.pre.1 (by omega) (win_of (by decide) h.map h.nw h.off) (by decide) h.word (j := 17)
    (by decide +kernel) [(0, 0, 48)] (by decide +kernel) fun lf hlf st hl hk hs ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm, -, hpc⟩ := hl
  have wd := fun (o : Nat) (v : Sym) (ho : o + 8 ≤ 56) (hw : ∀ i < 8, findWrite 0 (o + i) wI.S0.mem = some (v, i)) ↦
    word_written hm (r := 0) (n := 8) (b := ib m0) (sz := 56) rfl ho hw
      (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  have w24 := wd 24 (.ptr 0 32) (by decide) (by decide +kernel)
  have w32 := wd 32 (.label topologyLabel) (by decide) (by decide +kernel)
  refine .done _ ⟨hpc.1, (hm.regs .rsp (.ptr 0 0) rfl).trans (BitVec.add_zero _),
    (hm.regs .rdi (.bin .add .W64 (.label topologyLabel) (.lit 16)) rfl).trans Topo.add64, hm.regs .rsi (.ptr 0 24) rfl,
    hm.regs .rdx (.label topoOnceVtableLabel) rfl, hk, fun p hp ↦ hs p fun ⟨q, hq, b, sz, hbs, h3, h4⟩ ↦ hp ?_, w24,
    w32, hm.df.trans h.df⟩
  rw [List.mem_singleton] at hq
  subst hq
  cases hbs
  simp only at h3 h4
  omega

/-- **The closure stops**, from where `Once::call` calls it, if `perf_cores` stops. -/
theorem closure_stops (hp : NativeRustcX64.Placed codeC k')
    (hcore : ∀ m, CorePre rt Sc σ m →
      Eventually (step1 Host.exe) AtStop ⟨m, Kraken.label! ProverX64V3Clmul.Pool.TopologyPerfCores.entryLabel⟩)
    (h : Entry rt Sc σ m0) (a : AtOnce m0 m) (hcb : OnceCallback rt (Sc + 16) σ m m1) :
    Eventually (step1 Host.exe) AtStop ⟨m1, Host.addrOf (k' + 0)⟩ := by
  obtain ⟨⟨j, hj, hrj⟩, hal, hdi, hdf, hk1, hs1, -⟩ := hcb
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
  have hB2 : Body rt σ [] (WI Sc m0) σ.live m0 σ [] m1 := (h.body1 a).write h.wr hk1 hs1 fun p hp ↦ .inl (by
    rcases hV1 p hp with hp | hp
    · exact .inl (h.scr.2 (by omega))
    · exact .inr (word_part h hp))
  -- the captures' words
  have cw : ∀ o v, 24 ≤ o → o + 8 ≤ 48 → WordAt m.dmem (ib m0 + BitVec.ofNat 64 o) 8 v →
      WordAt m1.dmem (ib m0 + BitVec.ofNat 64 o) 8 v := fun o v h1 h2 hw ↦ hw.of_agree fun i hi ↦ hs1 _ fun hq ↦ by
    rw [addr_add] at hq
    rcases hV1 _ hq with hq | hq
    · rw [h.ib_add (by omega)] at hq
      omega
    · exact h.off _ (word_part h hq) (h.frame (by omega))
  have cdata := cw 24 _ (by decide) (by decide) a.data
  have ccap := cw 32 _ (by decide) (by decide) a.cap
  -- the closure's frame
  have hcb : (HashSet.fr 16 m1).toNat = (rspOf m0).toNat - 64 - j := by
    rw [toNat_sub_of_le (S := 16) (by omega), hr1]
    omega
  have hrj1 : rspOf m1 = rspOf m0 - BitVec.ofNat 64 (48 + j) := by
    apply BitVec.eq_of_toNat_eq
    rw [hr1, toNat_sub_of_le (by omega)]
    omega
  have hst2 := hB2.stack h.pre no_blk
  have h1 : StackOk m1 16 := HashSet.stackOk_down h.pre.1 hst2 hrj1 (by omega)
  have hk0 : HashSet.StackAt 16 m1 m1 := fun _ hp ↦ stackOk_mapped h1 hp
  have tn : NoWrap (addrOf topologyLabel) 16 := by unfold NoWrap; omega
  have tw : Win 16 m1 m1 (addrOf topologyLabel, 16) := win_of (Nat.succ_pos 15)
    (fun i hi ↦ hk1 _ (a.kept _ (h.map i (Nat.lt_of_lt_of_le hi (show 16 ≤ 24 by decide))))) tn fun p hp hs ↦
      h.off p (Nat.lt_of_lt_of_le hp (show 16 ≤ 24 by decide)) (scratchRet_down h.pre.1 hrj1 (by omega) hs)
  have iw : ∀ {o v}, 24 ≤ o → o + 8 ≤ 48 → WordAt m1.dmem (ib m0 + BitVec.ofNat 64 o) 8 v →
      Win 16 m1 m1 (ib m0 + BitVec.ofNat 64 o, 8) := fun {o v} h3 h4 hw ↦ by
    have h5 := h.ib_add (o := o) (by omega)
    have h6 : NoWrap (ib m0 + BitVec.ofNat 64 o) 8 := by unfold NoWrap; omega
    refine win_of (by decide) hw.1 h6 fun p hp hs ↦ ?_
    rw [Sym.inRange_iff h6] at hp
    rw [scratchRet_iff h1.1 h1.2.1] at hs
    omega
  have tf : ∀ o, o + 8 ≤ 56 → Apart (addrOf topologyLabel) 16 (ib m0 + BitVec.ofNat 64 o) 8 := fun o ho ↦
    (apart_of_off (k := 16) (by decide) (by decide) (by unfold NoWrap; rw [h.ib_add (by omega)]; omega) tn
      fun i hi hq ↦ h.off _ (Nat.lt_of_lt_of_le hq (show 16 ≤ 24 by decide))
        (by rw [addr_add]; exact h.frame (by omega))).symm
  refine wstep (F := 16) (m0 := m1) (Ws := [(addrOf topologyLabel, 16), (ib m0 + BitVec.ofNat 64 32, 8)])
    (Rs := [(ib m0 + BitVec.ofNat 64 24, 8)]) (j := 8) hp wC ?_ rfl ?_ rfl ?_ ?_ trivial (fun w hw ↦ ?_) trivial trivial
    [(0, 0, 16), (2, 0, 8)] ?_ fun lf hlf st hl hk hs ↦ ?_
  · refine wenv_wf h1 (Nat.le_refl _) hk0 (fun r hr ↦ ?_) (.cons (fun q hq ↦ ?_) (List.pairwise_singleton _ _))
      fun w hw r hr ↦ ?_
    · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact tw
      · exact iw (by decide) (by decide) ccap
      · exact iw (by decide) (by decide) cdata
    · rw [List.mem_singleton] at hq
      exact hq ▸ tf 32 (by decide)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw hr
      subst hr
      rcases hw with rfl | rfl
      · exact tf 24 (by decide)
      · exact .inr (show (ib m0 + BitVec.ofNat 64 24).toNat + 8 ≤ (ib m0 + BitVec.ofNat 64 32).toNat by omega)
  · decide +kernel
  · exact ⟨rfl, rfl, rfl, rfl, trivial⟩
  · exact ⟨rsp_top rfl, (hdi.trans a.rsi).trans (ptr0 (sz := 8) rfl), trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact fun i hi ↦ (bytes0 ccap i hi).trans (congrArg (some <| byteOf · i) (BitVec.add_zero _).symm)
    · exact fun i hi ↦ (bytes0 cdata i hi).trans (congrArg (some <| byteOf · i) (BitVec.add_zero _).symm)
  · decide +kernel
  rcases List.mem_cons.mp hlf with rfl | hlf
  · -- the captures taken before: a stop
    obtain ⟨hm3, -, hpc⟩ := hl
    refine wstep (F := 16) (m0 := m1) (Ws := []) (Rs := []) (j := 15) hp wU
      ?_ hpc ?_ rfl ?_ ?_ trivial (fun _ hw ↦ nomatch hw) trivial trivial [(0, 0, 8)] ?_ fun lf hlf st' hl' _ _ ↦ ?_
    · exact wenv_wf h1 (Nat.le_refl _) (fun p hp ↦ hk p (hk0 p hp)) (fun _ hr ↦ nomatch hr) .nil fun _ hw ↦ nomatch hw
    · decide +kernel
    · exact ⟨rfl, trivial⟩
    · exact ⟨(hm3.regs .rsp (.ptr 0 8) rfl).trans ((eval_ptr (sz := 24) rfl 8).trans (eval_ptr (sz := 24) rfl 8).symm),
        trivial⟩
    · decide +kernel
    rw [List.mem_singleton] at hlf
    subst hlf
    exact .done _ ⟨"_RNvNtCskADBYZwJmSU_4core6option13unwrap_failed", by simp [stopEntries], hl'.2.2.1⟩
  -- `perf_cores`
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm3, -, hpc⟩ := hl
  have hB3 := hB2.write h.wr hk hs fun p hp ↦ .inl (.inl (h.scr.2 (by
    obtain ⟨q, hq, b, sz, hb, h3, h4⟩ := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> cases hb <;> simp only at h3 h4 <;> omega)))
  have hrsp3 : rspOf st.data = HashSet.fr 16 m1 := (hm3.regs .rsp (.ptr 0 0) rfl).trans (BitVec.add_zero _)
  have hrj3 : rspOf st.data = rspOf m0 - BitVec.ofNat 64 (48 + (j + 16)) := by
    apply BitVec.eq_of_toNat_eq
    rw [hrsp3, hcb, toNat_sub_of_le (by omega)]
    omega
  have hal3 : (rspOf st.data).toNat % 16 = 8 := by
    rw [hrsp3, hcb]
    rw [hr1] at hal
    omega
  have rd : ∀ {a : BitVec 64} {n : Nat}, (a, n) ∈ coreReads → CallerBytes σ Sc st.data a n ∧
      ∀ v, WordAt m0.dmem a n v → WordAt st.data.dmem a n v := fun {a n} hr ↦ by
    obtain ⟨hc, ht⟩ := h.reads _ hr
    have hb : ∀ i < n, ¬ InBlks [] (a + BitVec.ofNat 64 i) := fun _ _ ↦ not_inBlks_nil
    exact ⟨hB3.callerBytes h.pre hrj3 (by omega) hc hb, fun v hv ↦ hB3.word hv (not_zone hc hb) fun i hi hw ↦
      hw.elim (fun hw ↦ (hc.2.2 i hi).2 (scr_ret h.pre.1 hw)) (ht i hi)⟩
  have ra := rd (a := gotAddr "sched_getaffinity") (n := 8) (by simp [coreReads])
  have ro := rd (a := gotAddr "open64") (n := 8) (by simp [coreReads])
  exact run_at hpc.1 (hcore st.data ⟨⟨hB3.rtPre h.pre no_blk hrj3 (by omega), hm3.df.trans hdf, hal3⟩,
    (rd (by simp [coreReads])).1, h.nul, ra.1, ra.2 _ h.affB, ro.1, ro.2 _ h.opnB⟩)

/-- **The setup with `TOPOLOGY` fresh stops.** -/
theorem init_fresh (hp : NativeRustcX64.Placed codeI k) (hp' : NativeRustcX64.Placed codeC k')
    (honce : OnceCallSpec rt (Sc + 16))
    (hcore : ∀ m, CorePre rt Sc σ m →
      Eventually (step1 Host.exe) AtStop ⟨m, Kraken.label! ProverX64V3Clmul.Pool.TopologyPerfCores.entryLabel⟩)
    (h : Entry rt Sc σ m0) : Eventually (step1 Host.exe) AtStop ⟨m0, Host.addrOf (k + 0)⟩ := by
  refine Eventually.bind (to_once hp h) fun st1 ⟨hpc1, a⟩ ↦ ?_
  have hr := h.r0
  have hm : (rspOf st1.data).toNat = (rspOf m0).toNat - 48 := by rw [a.rsp, h.ib_toNat]
  -- what the frame's writes leave alone
  have keep : ∀ p, ¬ scratchRet m0 (Sc + 176) p → st1.data.dmem.get? p = m0.dmem.get? p := fun p hn ↦
    a.same p fun hq ↦ hn (h.srt.2 (by omega))
  have h16 : NoWrap (addrOf topologyLabel + 16#64) 4 := by
    have hnw : (addrOf topologyLabel).toNat + 24 ≤ 2 ^ 64 := h.nw
    unfold NoWrap
    rw [show (addrOf topologyLabel + 16#64).toNat = (addrOf topologyLabel).toNat + 16 from toNat_add_of_lt (by omega)]
    omega
  have hw3 : WordAt st1.data.dmem (reg st1.data .rdi) 4 3 := by
    rw [a.rdi]
    exact h.word.of_agree fun i hi ↦ keep _ (h.off _ (word_part h (inRange_at h16 hi)))
  have hvt : WordAt st1.data.dmem (reg st1.data .rdx + 32#64) 8
      (Kraken.label! topoOnceClosureLabel).toBitVec.toNat := by
    rw [a.rdx]
    exact h.vt.of_agree fun i hi ↦ keep _ (h.voff _ (inRange_at h.vnw hi)).1
  have hrt1 : RtPre rt (Sc + 16 + onceFrame) σ st1.data := (h.body1 a).rtPre h.pre no_blk (j := 48) a.rsp
    (by unfold onceFrame; omega)
  refine run_at hpc1 (Eventually.bind (honce (fun _ ↦ True) σ (Kraken.label! topoOnceClosureLabel)
    (fun m ↦ m = st1.data) (fun _ _ _ ↦ False) (fun m hm m1 h1 ↦ ?_) st1.data
    ⟨rfl, hrt1, a.df, ?_, .inl hw3, by rw [a.rdi]; exact h16, fun p hp ↦ ?_, fun l hl i hi hq ↦ ?_, hvt,
      by rw [a.rdx]; exact h.vnw, fun p hp ↦ ?_, h.err.frame a.kept fun p hp ↦ h.once_ret a hp, ?_⟩) fun st2 hst2 ↦ ?_)
  · subst hm
    rw [show Kraken.label! topoOnceClosureLabel = Host.addrOf (k' + 0) from hp'.label (j := 0) rfl]
    exact (closure_stops hp' hcore h a h1).mono fun _ h ↦ .inr ⟨h, trivial⟩
  · have := h.al
    rw [hm]
    omega
  · rw [a.rdi] at hp
    exact ⟨h.own p (word_part h hp), fun hq ↦ h.off p (word_part h hp) (h.once_ret a hq)⟩
  · rw [a.rdi] at hq
    exact h.got l hl i hi (word_part h hq)
  · rw [a.rdx] at hp
    exact ⟨fun hq ↦ (h.voff p hp).1 (h.once_ret a hq), by rw [a.rdi]; exact (h.voff p hp).2⟩
  · have ho := h.errOff
    have hnw : (addrOf topologyLabel).toNat + 24 ≤ 2 ^ 64 := h.nw
    have h17 : (addrOf topologyLabel + 16#64).toNat = (addrOf topologyLabel).toNat + 16 := toNat_add_of_lt (by omega)
    rw [a.rdi]
    unfold Apart at ho ⊢
    omega
  · rcases hst2 with ⟨-, -, -, -, hpost, -, -⟩ | hs
    · obtain ⟨_, _, -, -, hq, -⟩ := hpost hw3
      exact hq.elim
    · exact .done _ hs.1

/-- **The setup with `TOPOLOGY` complete** returns at once: RSP and the callee-saved registers as at the entry, no
memory changed. -/
theorem init_done {S T : Nat} (hp : NativeRustcX64.Placed codeI k) (h0 : RtPre rt S σ m0) (hS : 48 ≤ S)
    (hmp : Mapped m0.dmem (addrOf topologyLabel) 24) (hnw : NoWrap (addrOf topologyLabel) 24)
    (hoff : ∀ p, InRange (addrOf topologyLabel) 24 p → ¬ scratchRet m0 S p) (hdf : m0.df = false)
    (ht : TopologyAt T m0.dmem) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      st.data.dmem = m0.dmem ∧ Eff rt S σ σ NoG [] [] m0 st.data) ⟨m0, Host.addrOf (k + 0)⟩ := by
  have h1 := h0.1.1
  have h2 := h0.1.2.1
  obtain ⟨_, _, -, -, t3, -⟩ := ht
  refine setup_walk hp wZ h0.1 (by omega) (win_of (by decide) hmp hnw hoff) (by decide) t3 (j := 0)
    (by decide +kernel) [] (by decide +kernel) fun lf hlf st hl _ hs ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm, -, hpc⟩ := hl
  have hd : st.data.dmem = m0.dmem := Commit.X64.Keep.dmem_ext fun p ↦ hs p fun ⟨q, hq, _⟩ ↦ nomatch hq
  have hB : Body rt σ [] (fun _ ↦ False) σ.live m0 σ [] st.data := (Body.start h0 (List.Perm.refl _)).congr hd
  have e := hB.eff (S := S) (G := NoG) (give := []) (List.Perm.refl _) (List.Perm.refl _) (fun _ h ↦ h.elim)
    (fun r hc ↦ by
      have sv : wZ.S0.reg r = some (.reg r) := by cases r <;> first | (cases hc; done) | rfl
      exact hm.regs r _ sv) (hm.df.trans hdf)
  have hret : (Sym.load 0 48 8).eval (HashSet.wenv 48 m0 [(addrOf topologyLabel, 24)] [] m0
      (Host.addrOf (k + 0)).toBitVec) = (retOf m0).toBitVec :=
    load_reg (a := rspOf m0) (BitVec.sub_add_cancel _ _) (wordAt_ret fun i hi ↦ stackOk_mapped h0.1 (by
      rw [scratchRet_iff h1 h2, toNat_add_of_lt (by omega)]
      omega))
  refine .done _ ⟨?_, ?_, hd, e⟩
  · refine (show st.pc = Int64.ofBitVec _ from hpc).trans ?_
    rw [hret]
    exact Int64.ofBitVec_toBitVec _
  · refine (hm.regs .rsp (.ptr 0 56) rfl).trans ?_
    show rspOf m0 - 48#64 + BitVec.ofInt 64 56 = rspOf m0 + 8#64
    rw [show BitVec.ofInt 64 56 = BitVec.ofNat 64 (48 + 8) by decide, ← addr_add, BitVec.sub_add_cancel]

/-- **`TOPOLOGY`'s setup meets its contract on a host where `open64` (`OpenStops`) and `sched_getaffinity` stop**, with
1088 bytes of stack besides the allocator's `Sa`. With `TOPOLOGY` fresh every run stops: this is no example of a cold start that
succeeds. Where it returns the direction flag is clear. -/
theorem topologyInit_stops_df {kp kf Sa : Nat} (hp : NativeRustcX64.Placed codeI k) (hp' : NativeRustcX64.Placed codeC k')
    (hpp : NativeRustcX64.Placed codeP kp) (hpf : NativeRustcX64.Placed codeO kf)
    (honce : OnceCallSpec rt (832 + 80 + Sa + 16)) (hm : MallocSpec rt Sa) (hf : FreeSpec rt Sa)
    (ho : OpenStops) (ha : StopsAt "sched_getaffinity") :
    TopologyInitDfIn (TopologyInitEnd AtStop) rt (832 + 80 + Sa + 176) tb := by
  rintro σ m0 ⟨pre, -, map, nw, off, got, rdy, -, -, us, ⟨vt, vnw, voff⟩, rnd, im, err, errOff, df, al⟩
  rw [show Kraken.label! topologyInitLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  rcases rdy with word | ⟨T, hT, ht⟩
  · have img : ∀ {a : BitVec 64} {n : Nat}, (a, n) ∈ topoImageReads →
        CallerBytes σ (832 + 80 + Sa + 176) m0 a n ∧
          ∀ i < n, ¬ InRange (addrOf topologyLabel) 24 (a + BitVec.ofNat 64 i) := fun hr ↦
      have hi := im.1 _ hr
      ⟨⟨hi.1, hi.2.1, fun i h ↦ have h := hi.2.2 _ (inRange_at hi.2.1 h); ⟨h.2.1, h.1⟩⟩,
        fun i h ↦ (hi.2.2 _ (inRange_at hi.2.1 h)).2.2.1⟩
    have hor : (gotAddr "open64", 8) ∈ hrkReads := by simp [hrkReads, hrkImageReads]
    have hog := rnd.2.2.2.2.2.2.1 _ (List.mem_append_right hrkWrites hor)
    have hob : SlotBound m0 "open64" := rnd.2.2.2.2.2.2.2.2.2.1
    refine (init_fresh hp hp' honce (fun m hc ↦ ?_) ⟨pre, map, nw, fun p hp ↦ (off p hp).1, fun p hp ↦ (off p hp).2.1,
      got, err, errOff, df, al, word, vt, vnw, fun p hp ↦ ⟨(voff p hp).1, (voff p hp).2.2⟩, fun r hr ↦ ?_,
      im.2.2.2.2.2.2.1 _ (by simp [topoMessages, nulL]), im.2.1 _ (by simp [topoLibcSyms]), hob⟩).mono fun _ h ↦ .inr (.stop h)
    · rw [show Kraken.label! ProverX64V3Clmul.Pool.TopologyPerfCores.entryLabel = Host.addrOf (kp + 0) from
        hpp.label (j := 0) rfl]
      exact perfCores_stops hpp hpf hm hf ho ha hc (Nat.le_refl _)
    · simp only [coreReads, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact img (List.mem_append_right _ (List.mem_map.mpr ⟨(pathL, 17), by simp [topoImageOwn, pathL], rfl⟩))
      · exact img (by simp [topoImageReads, topoLibcSyms])
      · exact ⟨⟨hob.1, hog.1, fun i hi ↦ ⟨(hog.2 i hi).2, (hog.2 i hi).1⟩⟩, fun i hi hq ↦
          (off _ hq).2.2 _ hor (inRange_at hog.1 hi)⟩
  · refine (init_done hp pre (by omega) map nw (fun p hp ↦ (off p hp).1) df ht).mono fun st ⟨g1, g2, hd, e⟩ ↦
      .inl ⟨g1, g2, σ, T, rtPost_mono e.post (fun p hp ↦ hp.elim (fun h ↦ h.elim) fun h ↦ absurd h not_inBlks_nil)
        fun p hp ↦ not_inBlks_nil hp, e.noGift, e.keepsLive, hd ▸ ht, hT, e.hole, e.newFromRt, hd ▸ us, hd ▸ rnd.1, e.df⟩

/-- **The same as `TopologyInitSpec`**, which does not speak of the flag. -/
theorem topologyInit_stops {kp kf Sa : Nat} (hp : NativeRustcX64.Placed codeI k) (hp' : NativeRustcX64.Placed codeC k')
    (hpp : NativeRustcX64.Placed codeP kp) (hpf : NativeRustcX64.Placed codeO kf)
    (honce : OnceCallSpec rt (832 + 80 + Sa + 16)) (hm : MallocSpec rt Sa) (hf : FreeSpec rt Sa)
    (ho : OpenStops) (ha : StopsAt "sched_getaffinity") :
    TopologyInitSpec rt (832 + 80 + Sa + 176) tb :=
  (topologyInit_stops_df hp hp' hpp hpf honce hm hf ho ha).init.spec fun _ h ↦ h

/-- **`TOPOLOGY`'s contract on the witness's host**: the witness's C library, rustc's `memcpy` and `memset`, the pinned
setup with its three functions and `Once::call`, an `open64` that stops for a path whose byte `12` is not `0`, and
`stopAt` at `sched_getaffinity`. For the joint satisfiability of the contracts only: a cold start on this host stops,
always, and no successful run follows from it. -/
theorem topologyInit_witness {N : Names} {B kl kc ks ko kp kf kg S : Nat} (hl : NativeRustcX64.Placed (libcOf N) kl)
    (hno : (libcOf N).all noZmmsDf = true) (hc : NativeRustcX64.Placed Common.Memcpy.code kc)
    (hs : NativeRustcX64.Placed Common.Memset.code ks)
    (ho : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code ko) (hp : NativeRustcX64.Placed codeI k)
    (hp' : NativeRustcX64.Placed codeC k') (hpp : NativeRustcX64.Placed codeP kp)
    (hpf : NativeRustcX64.Placed codeO kf) (he : OpenStops)
    (hg : NativeRustcX64.Placed (stopAt "sched_getaffinity") kg) (hS : 1088 ≤ S) (hR : Host.refuses := by trivial) :
    TopologyInitSpec (wrt B) S (BitVec.ofNat 64 tlsBase) := by
  obtain ⟨Sa, rfl⟩ : ∃ Sa, S = 832 + 80 + Sa + 176 := ⟨S - 1088, by omega⟩
  have C : CContracts (wrt B) Sa (BitVec.ofNat 64 tlsBase) := cContracts hl hno hc hs
  have st : ∀ {l : Label} {n : Nat}, NativeRustcX64.Placed (stopAt l) n → StopsAt l := fun h m ↦
    (stopAt_spec h (P := fun _ ↦ True) (Q := fun _ _ ↦ False) m trivial).mono fun _ h ↦ h.elim (fun h ↦ h.2.2.elim) id
  exact topologyInit_stops hp hp' hpp hpf (OnceWalk.onceCall_spec ho) C.malloc C.free he (st hg)

end Run

end

#guard_axioms topologyInit_stops_df
#guard_axioms topologyInit_stops
#guard_axioms topologyInit_witness

end ProverAsm.Runtime.LibcWitness.TopoStop
