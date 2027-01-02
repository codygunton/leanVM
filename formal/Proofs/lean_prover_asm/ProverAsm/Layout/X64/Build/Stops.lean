module

public import ProverAsm.Layout.X64.Build.Cuts
public import ProverAsm.Contract.Layout.Build
public import ProverAsm.Contract.Layout.FillStops
public import ProverAsm.Runtime.X64.FailStop
public import Elf.X64.Sym.Cfg.Rt
public import ProverAsm.Runtime.Fragment
public import ProverAsm.Heavy
public import ProverAsm.Runtime.X64.PlacedBut
public meta import ProverAsm.Layout.X64.Build.Cuts
public meta import Elf.X64.Sym.Cfg.Rt
public meta import Bridge.ProverAsm.Statement.Runtime
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# The build fragment's calls of stop entries

The calls of stop entries (`stopSites`) are cuts of every segment's walks, since their return addresses are not the
cuts' `ret`. `stops_ok` checks once that each site's own walk from `stopSites`' 8 bytes below RSP (`stopS`) reaches
only calls of stop entries (`stopOk`). From a state at one of them whose 8 bytes below RSP are data memory the run
is at a stop (`stop_site`); from a walk's leaf there with RSP 8 into the frame region, so from any cut of the
fragment (`stop_leaf`).

A run that ends at any stop entry is not enough for the build's callers: of the stops only a failed allocation may be
left. The stops are a parameter `Stp` of the segments' runs. `StopOk Stp a` says what `Stp` must hold: a failed
allocation (`FailStop`: `raw_vec::handle_error` with `0` in RDI is a capacity overflow, a panic), and either every stop
entry, or the facts of the arguments that refute the panics (`StopFacts`).

- `StopOk` is a class, so that a step says only which stops it ends at.
- `failSites`: the calls of `handle_error` after a failed `malloc`; `failLf` checks that a leaf is at one with RDI not
`0`, and `fail_leaf` puts its run in `Stp`.
- `panic_leaf`: a leaf at another stop call is in `Stp`, or its conditions contradict `StopFacts`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

/-- Directive `d`'s walk from `stopS` ends, every leaf a call of a stop entry returning to `d + 1`. -/
def stopOk (d : Nat) : Bool :=
  match run code jt [] d stopS with
  | some lv => lv.all fun lf => match lf.stop with
    | .call l r => stopEntries.contains l && r == d + 1
    | _ => false
  | none => false

/-- Every stop site's walk reaches only calls of stop entries. -/
theorem stops_ok : stopSites.all stopOk = true := by
  decide +kernel

/-! ## The stops as a parameter -/

/-- **The facts of the arguments that refute the build's panics** and that `BuildPre` does not have: `g_powers`' span
and the stack's length are below the largest allocation; the memory's length is a power of two; the `Blocks` are the
trace's `KECCAK` rows; `taus[KECCAK]` is the rounded rows' log, and `q_keccak`'s window has `64` slots a row; the
memory's four columns are placed, each as long as the memory; every trace row's instruction is its
table's. -/
structure StopFacts (a : ProverAsm.Contract.Layout.BuildArgs) : Prop where
  span : a.run.span < 2 ^ 60
  memLen : ∃ k, a.mem.len = 2 ^ k
  rows : a.blocks.size = a.trace.keccak.size
  len : a.layout.shape.nLanes * 2 ^ (a.layout.shape.mu - 6) < 2 ^ 60
  height : a.layout.taus.toList.getD LeanVM.Protocol.Verifier.opKeccak 0 =
    ProverAsm.Model.Witness.Columns.nStepsLog a.blocks.size
  heightLt : a.layout.taus.toList.getD LeanVM.Protocol.Verifier.opKeccak 0 < 60
  window : ∃ p, a.layout.placements.getD LeanVM.Protocol.Verifier.qkeccak none = some p ∧
    p.variableCount = a.layout.taus.toList.getD LeanVM.Protocol.Verifier.opKeccak 0 + 6
  memory : ∀ c < 4, ∃ p, a.layout.placements.getD c none = some p ∧ 2 ^ p.variableCount = a.mem.len
  ops : ProverAsm.Contract.Layout.OpsFit a.trace a.prog

/-- **What the stops `Stp` of a run of the build hold**: a failed allocation, and every stop entry, unless the arguments
refute the panics. -/
class StopOk [Host] (Stp : MachineState → Prop) (a : ProverAsm.Contract.Layout.BuildArgs) : Prop where
  fail : ∀ st, FailStop st → Stp st
  panic : StopFacts a ∨ ∀ st, AtStop st → Stp st

/-- **What the stops `Stp` hold of the panics** alone: every stop entry, unless the arguments refute the panics.
`StopOk`'s second field; a run with no failed allocation asks only this. -/
class PanicOk [Host] (Stp : MachineState → Prop) (a : ProverAsm.Contract.Layout.BuildArgs) : Prop where
  panic : StopFacts a ∨ ∀ st, AtStop st → Stp st

instance StopOk.panicOk [Host] {Stp : MachineState → Prop} {a : ProverAsm.Contract.Layout.BuildArgs}
    [h : StopOk Stp a] : PanicOk Stp a := ⟨h.panic⟩

/-- Every stop entry is a stop. -/
instance StopOk.atStop [Host] (a : ProverAsm.Contract.Layout.BuildArgs) : StopOk AtStop a :=
  ⟨fun _ h => h.atStop, .inr fun _ h => h⟩

/-- With the arguments' facts, only a failed allocation is a stop. -/
theorem StopOk.failStop [Host] {a : ProverAsm.Contract.Layout.BuildArgs} (h : StopFacts a) :
    StopOk FailStop a := ⟨fun _ h => h, .inl h⟩

/-- The calls of `raw_vec::handle_error`. -/
def failSites : List Nat := [361, 595, 635, 7571, 7599, 7604, 7839, 7844]

/-- Directive `d`'s walk from `stopS` ends, every leaf a call of `handle_error`, RDI as at `d`. -/
def failOk (d : Nat) : Bool :=
  match run code jt [] d stopS with
  | some lv => lv.all fun lf => lf.stop == .call rawVecHandleErrorLabel (d + 1) && lf.S.reg .rdi == some (.reg .rdi)
  | none => false

theorem fails_ok : failSites.all failOk = true := by decide +kernel

/-- **The leaf is at a failed allocation's call**, the alignment `8` in RDI. -/
def failLf (lf : Leaf) : Bool :=
  match lf.stop with
  | .at i => failSites.contains i && lf.S.reg .rdi == some (.lit 8)
  | _ => false

theorem failSites_stop : ∀ i ∈ failSites, i ∈ stopSites := by decide

theorem failLf_at {lf : Leaf} (h : failLf lf = true) : ∃ i, lf.stop = .at i ∧ stopSites.contains i = true := by
  unfold failLf at h
  split at h
  · rename_i i hs
    simp only [Bool.and_eq_true, List.contains_iff_mem] at h
    exact ⟨i, hs, List.contains_iff_mem.mpr (failSites_stop i h.1)⟩
  · cases h

end

public section

variable [Host] {k : Nat}

/-- **The walk of a call from `stopS`**: what holds at every leaf holds where the run goes, for a state whose 8 bytes
below RSP are data memory. -/
theorem site_walkOf {d : Nat} (hp : WalkFrom code k jt [] d) {lv : List Leaf} (hw : run code jt [] d stopS = some lv)
    (hret : ∀ lf ∈ lv, ∃ l, lf.stop = .call l (d + 1)) {st : MachineState} (hpc : st.pc = Host.addrOf (k + d))
    (h8 : 8 ≤ (rspOf st.data).toNat) (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) {R : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ st', lf.Holds (Env.ofMachine st.data [(rspOf st.data - 8#64, 8)] (fun _ => 0)
      (Host.addrOf (k + (d + 1))).toBitVec) k st' → R st') : Eventually (step1 Host.exe) R st := by
  have hlo : (rspOf st.data - 8#64).toNat = (rspOf st.data).toNat - 8 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  refine hp hw ⟨fun r b n hr => ?_, fun r b n hr i hi => ?_, fun r r' b b' n n' _ hne hr hr' => ?_⟩
    (fun lf hlf => ?_) hpc ?_ fun lf hlf st' hh => .done _ (cont lf hlf st' hh)
  · match r, hr with
    | 0, hr =>
      simp only [Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      have := (rspOf st.data).isLt
      omega
  · match r, hr with
    | 0, hr =>
      simp only [Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact hmap i hi
  · match r, r', hr, hr' with
    | 0, 0, _, _ => exact absurd rfl hne
  · obtain ⟨l, hs⟩ := hret lf hlf
    rw [hs]
    rfl
  · refine match_ofMachine (hregions := ⟨rfl, trivial⟩) ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf st.data = (rspOf st.data - 8#64) + BitVec.ofInt 64 8
    rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]

/-- `site_walkOf` where the function is placed. -/
theorem site_walk (hp : Placed code k) {d : Nat} {lv : List Leaf} (hw : run code jt [] d stopS = some lv)
    (hret : ∀ lf ∈ lv, ∃ l, lf.stop = .call l (d + 1)) {st : MachineState} (hpc : st.pc = Host.addrOf (k + d))
    (h8 : 8 ≤ (rspOf st.data).toNat) (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) {R : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ st', lf.Holds (Env.ofMachine st.data [(rspOf st.data - 8#64, 8)] (fun _ => 0)
      (Host.addrOf (k + (d + 1))).toBitVec) k st' → R st') : Eventually (step1 Host.exe) R st :=
  site_walkOf (hp.walkFrom d) hw hret hpc h8 hmap cont

/-- **A stop call's cut**: from a state at one of `stopSites` whose 8 bytes below RSP are data memory, the run is
at a stop. -/
theorem stop_siteOf {d : Nat} (hp : WalkFrom code k jt [] d) (hd : d ∈ stopSites) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + d)) (h8 : 8 ≤ (rspOf st.data).toNat)
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) :
    Eventually (step1 Host.exe) AtStop st := by
  have hok := List.all_eq_true.mp stops_ok d hd
  unfold stopOk at hok
  split at hok
  · rename_i lv hw
    have hl : ∀ lf ∈ lv, ∃ l ∈ stopEntries, lf.stop = .call l (d + 1) := fun lf hlf => by
      have hl := List.all_eq_true.mp hok lf hlf
      cases hs : lf.stop with
      | call l r =>
        rw [hs] at hl
        simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hl
        exact ⟨l, hl.1, by rw [hl.2]⟩
      | _ => rw [hs] at hl; cases hl
    refine site_walkOf hp hw (fun lf hlf => (hl lf hlf).imp fun _ h => h.2) hpc h8 hmap fun lf hlf st' ⟨_, _, hs⟩ => ?_
    obtain ⟨l, h1, h2⟩ := hl lf hlf
    rw [h2] at hs
    exact ⟨l, h1, hs.1⟩
  · cases hok

/-- `stop_siteOf` where the function is placed. -/
theorem stop_site (hp : Placed code k) {d : Nat} (hd : d ∈ stopSites) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + d)) (h8 : 8 ≤ (rspOf st.data).toNat)
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) :
    Eventually (step1 Host.exe) AtStop st := stop_siteOf (hp.walkFrom d) hd hpc h8 hmap

/-- **A leaf at a stop call's cut**, RSP 8 into the frame region (a cut of the fragment entered with `fsz = 8`,
region 0 the frame): the run is at a stop. -/
theorem stop_leafOf (hp : ∀ d ∈ stopSites, WalkFrom code k jt [] d) {m0 : MachineData} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 Out H A P g st rel)
    (hrs : A.rs[0]? = some (17, 2896)) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) {d : Nat} (hd : d ∈ stopSites) (hpc : st'.pc = Host.addrOf (k + d)) :
    Eventually (step1 Host.exe) AtStop st' :=
  hA.stop_leaf (Fragment.region0 (size := 2888) hA hrs st.data) (by decide) hm hrsp (fun _ => stop_siteOf (hp _ hd) hd) hpc

/-- `stop_leafOf` where the function is placed. -/
theorem stop_leaf (hp : Placed code k) {m0 : MachineData} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 Out H A P g st rel)
    (hrs : A.rs[0]? = some (17, 2896)) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) {d : Nat} (hd : d ∈ stopSites) (hpc : st'.pc = Host.addrOf (k + d)) :
    Eventually (step1 Host.exe) AtStop st' :=
  stop_leafOf (fun d _ => hp.walkFrom d) hA hrs hm hrsp hd hpc

/-- **A failed allocation's call**: the run is at `handle_error` with RDI not `0`. -/
theorem fail_siteOf {d : Nat} (hp : WalkFrom code k jt [] d) (hd : d ∈ failSites) {st : MachineState} (hr : reg st.data .rdi ≠ 0)
    (hpc : st.pc = Host.addrOf (k + d))
    (h8 : 8 ≤ (rspOf st.data).toNat) (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) :
    Eventually (step1 Host.exe) (fun s => s.pc = Kraken.label! rawVecHandleErrorLabel ∧ reg s.data .rdi ≠ 0) st := by
  have hok := List.all_eq_true.mp fails_ok d hd
  unfold failOk at hok
  split at hok
  swap
  · cases hok
  rename_i lv hw
  have hl : ∀ lf ∈ lv, lf.stop = .call rawVecHandleErrorLabel (d + 1) ∧ lf.S.reg .rdi = some (.reg .rdi) := fun lf
      hlf => by
    simpa only [Bool.and_eq_true, beq_iff_eq] using List.all_eq_true.mp hok lf hlf
  refine site_walkOf hp hw (fun lf hlf => ⟨_, (hl lf hlf).1⟩) hpc h8 hmap fun lf hlf st' ⟨hm, _, hs⟩ => ?_
  rw [(hl lf hlf).1] at hs
  refine ⟨hs.1, ?_⟩
  rw [show reg st'.data .rdi = _ from hm.regs .rdi _ (hl lf hlf).2]
  exact hr

/-- `fail_siteOf` where the function is placed. -/
theorem fail_site (hp : Placed code k) {d : Nat} (hd : d ∈ failSites) {st : MachineState} (hr : reg st.data .rdi ≠ 0)
    (hpc : st.pc = Host.addrOf (k + d))
    (h8 : 8 ≤ (rspOf st.data).toNat) (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) :
    Eventually (step1 Host.exe) (fun s => s.pc = Kraken.label! rawVecHandleErrorLabel ∧ reg s.data .rdi ≠ 0) st :=
  fail_siteOf (hp.walkFrom d) hd hr hpc h8 hmap

section
variable {Stp : MachineState → Prop}

/-- **A leaf at a failed allocation's call** (`failLf`), RSP 8 into the frame region: the run comes to a failed
allocation (`FailStop`). -/
theorem fail_leaf_rawOf (hp : ∀ d ∈ stopSites, WalkFrom code k jt [] d)
    {m0 : MachineData} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 Out H A P g st rel)
    (hrs : A.rs[0]? = some (17, 2896)) {lf : Leaf} (hm : Match (A.envAt k g st.data) lf.S st'.data)
    (hrsp : lf.S.reg .rsp = some (.ptr 0 8)) (hf : failLf lf = true) {d : Nat} (hd : lf.stop = .at d)
    (hpc : st'.pc = Host.addrOf (k + d)) (href : Host.refuses) : Eventually (step1 Host.exe) FailStop st' := by
  have h0 := Fragment.region0 (size := 2888) hA hrs st.data
  have hnw := hA.wf.noWrap 0 _ _ h0
  have hr : rspOf st'.data = Fragment.fragBase m0 + 8#64 := by
    rw [show rspOf st'.data = _ from hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq h0]
    rfl
  have hb8 : (Fragment.fragBase m0 + 8#64).toNat = (Fragment.fragBase m0).toNat + 8 :=
    toNat_add_ofNat _ 8 (by omega)
  have h8 : 8 ≤ (rspOf st'.data).toNat := by rw [hr, hb8]; omega
  have hmap : Mapped st'.data.dmem (rspOf st'.data - 8#64) 8 := fun i hi => by
    rw [hr, BitVec.add_sub_cancel]
    exact hm.kept_ro hA.wf _ (hA.wf.mapped 0 _ _ h0 i (by omega))
  unfold failLf at hf
  rw [hd] at hf
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hf
  refine (fail_siteOf (hp _ (failSites_stop _ hf.1)) hf.1 ?_ hpc h8 hmap).mono fun _ h ↦ ⟨h.1, h.2, href⟩
  rw [show reg st'.data .rdi = _ from hm.regs .rdi _ hf.2]
  show BitVec.ofNat 64 8 ≠ 0
  decide

/-- `fail_leaf_rawOf` where the function is placed. -/
theorem fail_leaf_raw (hp : Placed code k)
    {m0 : MachineData} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 Out H A P g st rel)
    (hrs : A.rs[0]? = some (17, 2896)) {lf : Leaf} (hm : Match (A.envAt k g st.data) lf.S st'.data)
    (hrsp : lf.S.reg .rsp = some (.ptr 0 8)) (hf : failLf lf = true) {d : Nat} (hd : lf.stop = .at d)
    (hpc : st'.pc = Host.addrOf (k + d)) (href : Host.refuses) : Eventually (step1 Host.exe) FailStop st' :=
  fail_leaf_rawOf (fun d _ => hp.walkFrom d) hA hrs hm hrsp hf hd hpc href

/-- `fail_leaf_rawOf` where the function is placed but for the directive `c`, to which no stop site's walk comes. -/
theorem fail_leaf_rawB {c : Nat} [F : FenceAt c code jt []] (hp : PlacedBut c code k)
    {m0 : MachineData} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 Out H A P g st rel)
    (hrs : A.rs[0]? = some (17, 2896)) {lf : Leaf} (hm : Match (A.envAt k g st.data) lf.S st'.data)
    (hrsp : lf.S.reg .rsp = some (.ptr 0 8)) (hf : failLf lf = true) {d : Nat} (hd : lf.stop = .at d)
    (hpc : st'.pc = Host.addrOf (k + d)) (href : Host.refuses)
    (hi : ∀ d ∈ stopSites, d ∉ F.B := by decide +kernel) : Eventually (step1 Host.exe) FailStop st' :=
  fail_leaf_rawOf (fun d h => hp.walkFrom (hi d h)) hA hrs hm hrsp hf hd hpc href

/-- **A leaf at a failed allocation's call** (`failLf`), RSP 8 into the frame region: the run is in `Stp`. -/
theorem fail_leaf (a : ProverAsm.Contract.Layout.BuildArgs) [hs : StopOk Stp a] (hp : Placed code k)
    {m0 : MachineData} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 Out H A P g st rel)
    (hrs : A.rs[0]? = some (17, 2896)) {lf : Leaf} (hm : Match (A.envAt k g st.data) lf.S st'.data)
    (hrsp : lf.S.reg .rsp = some (.ptr 0 8)) (hf : failLf lf = true) {d : Nat} (hd : lf.stop = .at d)
    (hpc : st'.pc = Host.addrOf (k + d)) (href : Host.refuses) : Eventually (step1 Host.exe) Stp st' :=
  (fail_leaf_raw hp hA hrs hm hrsp hf hd hpc href).mono fun s h => hs.fail s h

/-- **A leaf at a panic's call**, its conditions refuted by the arguments' facts: the run is in `Stp`. -/
theorem panic_leafOf {a : ProverAsm.Contract.Layout.BuildArgs} [hs : PanicOk Stp a] (hp : ∀ d ∈ stopSites, WalkFrom code k jt [] d) {m0 : MachineData}
    {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 Out H A P g st rel)
    (hrs : A.rs[0]? = some (17, 2896)) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) {d : Nat} (hd : d ∈ stopSites) (hpc : st'.pc = Host.addrOf (k + d))
    (hx : StopFacts a → False) : Eventually (step1 Host.exe) Stp st' :=
  hs.panic.elim (fun h => (hx h).elim) fun h => (stop_leafOf hp hA hrs hm hrsp hd hpc).mono h

/-- `panic_leafOf` where the function is placed. -/
theorem panic_leaf {a : ProverAsm.Contract.Layout.BuildArgs} [hs : PanicOk Stp a] (hp : Placed code k) {m0 : MachineData}
    {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 Out H A P g st rel)
    (hrs : A.rs[0]? = some (17, 2896)) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) {d : Nat} (hd : d ∈ stopSites) (hpc : st'.pc = Host.addrOf (k + d))
    (hx : StopFacts a → False) : Eventually (step1 Host.exe) Stp st' :=
  panic_leafOf (fun d _ => hp.walkFrom d) hA hrs hm hrsp hd hpc hx

/-- `panic_leafOf` where the function is placed but for the directive `c`, to which no stop site's walk comes. -/
theorem panic_leafB {c : Nat} [F : FenceAt c code jt []] {a : ProverAsm.Contract.Layout.BuildArgs} [hs : PanicOk Stp a] (hp : PlacedBut c code k) {m0 : MachineData}
    {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 Out H A P g st rel)
    (hrs : A.rs[0]? = some (17, 2896)) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) {d : Nat} (hd : d ∈ stopSites) (hpc : st'.pc = Host.addrOf (k + d))
    (hx : StopFacts a → False)
    (hi : ∀ d ∈ stopSites, d ∉ F.B := by decide +kernel) : Eventually (step1 Host.exe) Stp st' :=
  panic_leafOf (fun d h => hp.walkFrom (hi d h)) hA hrs hm hrsp hd hpc hx

end

end

end ProverAsm.Layout.X64.Build
