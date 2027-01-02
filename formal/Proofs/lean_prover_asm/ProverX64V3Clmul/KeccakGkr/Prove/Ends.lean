module

public import ProverX64V3Clmul.KeccakGkr.Prove.Shape
public import ProverX64V3Clmul.KeccakGkr.OpenFolds2.FoldCalls
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenStepSumsClosure02
public import Bridge.ProverX64V3Clmul.Code.Field.BitFoldNew
public import ProverX64V3Clmul.Runtime.AllocAbortOf
public import ProverAsm.Contract.Prove.Cut
public import ProverAsm.Runtime.X64.NullFrom
public import ProverAsm.Runtime.X64.GrowOneKg
import ProverAsm.Heavy

/-!
# Where a run of `Witness::prove` ends besides its return (x86-64)

- `Refused k s st`: a run from `s` ends at `st` for want of memory: an allocation that the code calls by its name, or one in a function that it
  calls, was refused (`StageStop` of the code's stage), or one in a claim of the `BitFold`s' dispatch. No panic is among these ends;
- a step of the code states its ends from its own start: `Refused.up` carries them to an earlier state, `andThen` and `thenRun` join two steps;
- `CalledBack l s r`: at `r` a call of `l`, made on a run from `s`, has just returned. `alloc_then`: a step to the return of an allocation, then
  one that tests the answer: a null answer and the exit that the code goes to for it are a refused allocation;
- `sub_then`: a callee that ends at a refused allocation.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Contract.Prove.Cut (stageOf RefusedExit allocOf allocsOf sitesOf)
open ProverX64V3Clmul.Runtime (AllocAbort)

@[expose] public section

/-- The stage of the whole code: the allocations that it calls, and its callees with a refused allocation as their end. -/
abbrev proveStage [Host] (k : Nat) : Stage := stageOf WitnessProve.code k 0 WitnessProve.code.length

/-- **The ends of a run from `s`**: a refused allocation of the code or of a function that it calls, or of a claim of the `BitFold`s' dispatch, whose trampoline is at `kT` and
`BitFold::new` at `kn`. -/
def Refused [Host] (k : Nat) (s st : MachineState) : Prop :=
  StageStop (proveStage k) s st ∨
    ∃ kT kn, Placed OpenStepSumsClosure02.code kT ∧ Placed Field.BitFoldNew.code kn ∧ ClaimNull (OpenFolds2.foldCalls kT kn) st

/-- **What the code needs of a call besides its precondition**: a weight for each bit of the state, no challenge of a grind in the sponge, a short proof, fewer threads than a size can name. -/
structure Fit (c : Call) : Prop where
  weights : c.output.weights.length = 1600
  ground : c.sp.ground = none
  proof : c.pf.length < 2 ^ 31
  few : ProverAsm.Runtime.FewThreads c.X.T

/-- The calls of an allocation in the code that answer a pointer: the directive after each, the name that the code calls, the function. -/
def allocRets : List (Nat × Label × Label) :=
  [(94, "malloc"), (156, "malloc"), (199, "malloc"), (724, "malloc"), (903, "malloc"), (1215, "malloc"), (1735, "malloc"), (1748, "malloc")].map (fun (i, l) ↦ (i, "malloc@GOTPCREL", l)) ++
    [(1817, "_RNvCs5fGHjzWXRav_7___rustc12___rust_alloc"), (1965, "_RNvCs5fGHjzWXRav_7___rustc19___rust_alloc_zeroed")].map (fun (i, l) ↦ (i, l, l))

/-- The calls of `malloc` and `realloc` in the slot scans: each directive, the name that the code calls, the function. -/
def scanRets : List (Nat × Label × Label) := [(316, "malloc@GOTPCREL", "malloc"), (488, "malloc@GOTPCREL", "malloc"), (397, "realloc@GOTPCREL", "realloc"), (563, "realloc@GOTPCREL", "realloc")]

/-- The functions that the code calls and that end at a refused allocation: the directive after each call, and the name. -/
def subCalls : List (Nat × Label) :=
  [(64, "_RNvMNtCsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmul10transcriptNtB2_11ProverState10sample_vec"),
    (244, "_RNvNtCs7VU6Pm764Vb_21primitives_x86v3clmul11multilinear8eq_table"),
    (267, "_RNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4open12slot_weights"),
    (1664, "_RNvNtCs7VU6Pm764Vb_21primitives_x86v3clmul11multilinear8eq_table"),
    (2002, "_RNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul6prover11prove_layer"),
    (2046, "_RNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4open4open"),
    (2431, "_RINvNvMs2_NtCsgFX3jaOk65H_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmul")]

/-- **At `r` a call of `l` has just returned**, made on a run from `s`. -/
def CalledBack [Host] (l : Label) (s r : MachineState) : Prop :=
  ∃ c, CallsAt s l r.pc c ∧ Reaches c r ∧ rspOf r.data = rspOf c.data + 8#64

/-- **At the cut `B`, the return of a call of `l`** that was made on a run from `s`. -/
def Back [Host] (k : Nat) (c : Call) (O : BitVec 64 → Prop) (s : MachineState) (l : Label) (B : Cut2) (PB : (Nat → BitVec 64) → MachineData → Prop) (r : MachineState) : Prop :=
  CalledBack l s r ∧ ∃ g, At2 k c.m0 2008 O NoH B PB g r (rtRel (RelC c))

end

public section

variable [Host] {k : Nat} {s0 s r st : MachineState} {P Q : MachineState → Prop}

omit [Host] in
/-- A call of an allocation in a code is one of its stage. -/
theorem stageOf_lib [Host] {F : List Directive} {k lo hi i : Nat} {l f : Label} {fails : BitVec 64 → Prop} (hi' : (i, some l) ∈ callsIn F lo hi) (hl : allocOf.lookup l = some (f, fails)) :
    (⟨f, Host.addrOf (k + (i + 1)), fails, RefusedExit, fun _ _ ↦ True⟩ : LibSite) ∈ (stageOf F k lo hi).libs :=
  List.mem_filterMap.mpr ⟨(i, l), List.mem_map.mpr ⟨(i, some l), hi', rfl⟩, by simp [hl]⟩

omit [Host] in
/-- A function of the prover that a code calls is one of its stage. -/
theorem stageOf_sub [Host] {F : List Directive} {k lo hi i : Nat} {l : Label} (hi' : (i, some l) ∈ callsIn F lo hi) (h1 : l ∉ stopEntries) (h2 : '@' ∉ l.toList) :
    SubSite.place l AllocAbort ∈ (stageOf F k lo hi).subs :=
  List.mem_map.mpr ⟨l, List.mem_dedup.mpr (List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨_, hi', rfl⟩, decide_eq_true ⟨h1, h2⟩⟩), rfl⟩

/-- An end of a later part of the run is one of the run. -/
theorem Refused.up (h : Refused k s st) (hr : Reaches s0 s) : Refused k s0 st :=
  h.imp_left fun h ↦ h.up hr (fun _ h ↦ h) (fun _ h ↦ h) fun _ h ↦ h

/-- **Two steps, one after the other**, each with its ends from its own start. -/
theorem andThen (h : Eventually (step1 Host.exe) (fun s' ↦ Refused k s s' ∨ P s') s)
    (h' : ∀ s', P s' → Eventually (step1 Host.exe) (fun st ↦ Refused k s' st ∨ Q st) s') :
    Eventually (step1 Host.exe) (fun st ↦ Refused k s st ∨ Q st) s :=
  (eventually_reaches h).bind fun s' ⟨h, hr⟩ ↦ h.elim (fun h ↦ .done _ (.inl h)) fun h ↦ (h' s' h).mono fun _ ↦ Or.imp_left (·.up hr)

/-- A step that does not end, then one that may. -/
theorem thenRun (h : Eventually (step1 Host.exe) P s)
    (h' : ∀ s', P s' → Eventually (step1 Host.exe) (fun st ↦ Refused k s' st ∨ Q st) s') :
    Eventually (step1 Host.exe) (fun st ↦ Refused k s st ∨ Q st) s :=
  andThen (h.mono fun _ ↦ .inr) h'

/-- A call's return is one on a longer run. -/
theorem CalledBack.up {l : Label} (h : CalledBack l s r) (hr : Reaches s0 s) : CalledBack l s0 r :=
  let ⟨c, h1, h2⟩ := h
  ⟨c, ⟨hr.trans h1.1, h1.2⟩, h2⟩

/-- **A refused allocation of the code**: the call at directive `i` answered a failure, and the run goes on to an exit for it. -/
theorem CalledBack.refused {i : Nat} {l f : Label} {fails : BitVec 64 → Prop} (h : CalledBack f s r) (hpc : r.pc = Host.addrOf (k + (i + 1)))
    (hi : (i, some l) ∈ callsIn WitnessProve.code 0 WitnessProve.code.length) (hl : allocOf.lookup l = some (f, fails))
    (hf : fails (reg r.data .rax)) (hr : Reaches r st) (hx : RefusedExit st) : Refused k s st := by
  obtain ⟨c, h1, h2, h3⟩ := h
  exact .inl (.lib (stageOf_lib hi hl) hx ⟨c, r, hpc ▸ h1, h2, hpc, h3, hf, trivial, hr⟩)

/-- **A step to an allocation's return, then one that tests the answer**: the second ends at an exit for a refused allocation only where the answer was a failure. -/
theorem alloc_then {i : Nat} {l f : Label} {fails : BitVec 64 → Prop}
    (hi : (i, some l) ∈ callsIn WitnessProve.code 0 WitnessProve.code.length) (hl : allocOf.lookup l = some (f, fails))
    (h : Eventually (step1 Host.exe) (fun r ↦ r.pc = Host.addrOf (k + (i + 1)) ∧ CalledBack f s r ∧ P r) s)
    (h' : ∀ r, P r → Eventually (step1 Host.exe) (fun st ↦ (fails (reg r.data .rax) ∧ RefusedExit st) ∨ Q st) r) :
    Eventually (step1 Host.exe) (fun st ↦ Refused k s st ∨ Q st) s :=
  h.bind fun r ⟨hpc, hb, hP⟩ ↦ (eventually_reaches (h' r hP)).mono fun _ ⟨h, hr⟩ ↦
    h.imp_left fun ⟨hf, hx⟩ ↦ hb.refused hpc hi hl hf hr hx

/-- The run comes to the return. -/
theorem CalledBack.reaches {l : Label} (h : CalledBack l s r) : Reaches s r :=
  let ⟨_, h1, h2, _⟩ := h
  h1.1.trans h2

/-- **A callee that ends at a refused allocation**, from the state `c` at its entry, on a run from `s`. -/
theorem sub_then {i : Nat} {l : Label} {c : MachineState} (hi : (i, some l) ∈ callsIn WitnessProve.code 0 WitnessProve.code.length) (h1 : l ∉ stopEntries) (h2 : '@' ∉ l.toList)
    (hr : Reaches s c) (hc : c.pc = Kraken.label! l) (h : Eventually (step1 Host.exe) (fun st ↦ AllocAbort st ∨ Q st) c) :
    Eventually (step1 Host.exe) (fun st ↦ Refused k s st ∨ Q st) c :=
  (eventually_reaches h).mono fun _ ⟨h, hr'⟩ ↦ h.imp_left fun h ↦ .inl (.sub (stageOf_sub hi h1 h2) hr hc ⟨hr', h⟩)

/-- **`At2.walk` with the run from its start**: each leaf's continuation is given that `st` reaches the leaf's state. -/
theorem walkReach {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 → Prop)}
    {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k) (hA : At2 k m0 fsz Out H A P g st rel)
    {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv) (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv)
    {R : MachineState → Prop} (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Reaches st st' →
      Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st :=
  walk_thenReach hp hw hA.wf hret hA.pc hA.m cont

omit [Host] in
/-- The table `scanRets` is the code's, and the scans call the groups' `grow_one`. -/
theorem scanRets_ok : (∀ q ∈ scanRets, (q.1, some q.2.1) ∈ callsIn WitnessProve.code 0 WitnessProve.code.length) ∧
    (631, some ProverAsm.Runtime.X64.GrowOneKg.growOneSym) ∈ callsIn WitnessProve.code 0 WitnessProve.code.length ∧ ProverAsm.Runtime.X64.GrowOneKg.growOneSym ∉ stopEntries ∧
      '@' ∉ ProverAsm.Runtime.X64.GrowOneKg.growOneSym.toList := by
  decide +kernel

omit [Host] in
/-- The table `subCalls` is the code's. -/
theorem subCalls_ok : ∀ q ∈ subCalls, (q.1 - 1, some q.2) ∈ callsIn WitnessProve.code 0 WitnessProve.code.length ∧ q.2 ∉ stopEntries ∧ '@' ∉ q.2.toList := by
  decide +kernel

/-- **A call of `subCalls`**, made on a run from `s`, whose callee ends at a refused allocation. -/
theorem sub_back {i : Nat} {l : Label} {env : Env} {c : MachineState} (hi : (i, l) ∈ subCalls) (hr : Reaches s c) (hc : Stop.Ok env k c (.call l i))
    (h : Eventually (step1 Host.exe) (fun st ↦ Q st ∨ AllocAbort st) c) : Eventually (step1 Host.exe) (fun st ↦ Refused k s st ∨ Q st) c :=
  let ⟨h1, h2, h3⟩ := subCalls_ok _ hi
  sub_then h1 h2 h3 hr hc.1 (h.mono fun _ ↦ Or.symm)

/-! ## The return of a call at a cut -/

/-- **At a call from the frame** RSP is `2000` bytes below the entry's. -/
theorem rsp_call {c : Call} {O : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {PA : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st1 : MachineState} (hA : At2 k c.m0 2008 O H A PA g st (rtRel (RelC c))) (h0 : A.rs[0]? = some (17, 2016)) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000 := by
  have hb : (A.envAt k g st.data).regions[0]? = some (c.base, 2016) := by
    show (A.regions g)[0]? = _
    rw [Cut.regions_get, h0]
    show some (g 17, 2016) = _
    rw [hA.fixed.base_eq]
  rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
  rw [Env.base_eq hb]
  show rspOf c.m0 - BitVec.ofNat 64 2008 + BitVec.ofInt 64 8 = _
  bv_omega

variable {c : Call} {O : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2} {PB : (Nat → BitVec 64) → MachineData → Prop} {env : Env}
  {st1 : MachineState}

/-- **The state at the cut after a call** is at the call's return: the call was made at `st1`, RSP `8` into the frame's region. -/
theorem back_of {l : Label} {i : Nat} (hr : Reaches s st1) (hpc : Stop.Ok env k st1 (.call l i))
    (hr1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000) (hBi : B.i = i) (hB0 : B.rs[0]? = some (17, 2016))
    (hBr : B.S.reg .rsp = some (.ptr 0 16))
    (h : Eventually (step1 Host.exe) (fun r ↦ ∃ g, At2 k c.m0 2008 O NoH B PB g r (rtRel (RelC c))) st1) :
    Eventually (step1 Host.exe) (Back k c O s l B PB) st1 :=
  (eventually_reaches h).mono fun r ⟨⟨g, hB⟩, hr2⟩ ↦ by
    have hpcB : r.pc = Host.addrOf (k + i) := hBi ▸ hB.pc
    refine ⟨⟨st1, ⟨hr, hpc.1, hpc.2.trans hpcB.symm⟩, hr2, ?_⟩, g, hB⟩
    have h0 : (B.envAt k g r.data).regions[0]? = some (c.base, 2016) := by
      show (B.regions g)[0]? = _
      rw [Cut.regions_get, hB0]
      show some (g 17, 2016) = _
      rw [hB.fixed.base_eq]
    rw [show rspOf r.data = _ from hB.m.regs .rsp _ hBr]
    show (B.envAt k g r.data).base 0 + BitVec.ofInt 64 16 = _
    rw [Env.base_eq h0, hr1]
    show rspOf c.m0 - BitVec.ofNat 64 2008 + BitVec.ofInt 64 16 = _
    bv_omega

section

omit [Host]

theorem ret94 : (94, "malloc@GOTPCREL", "malloc") ∈ allocRets := by decide
theorem ret156 : (156, "malloc@GOTPCREL", "malloc") ∈ allocRets := by decide
theorem ret199 : (199, "malloc@GOTPCREL", "malloc") ∈ allocRets := by decide
theorem ret724 : (724, "malloc@GOTPCREL", "malloc") ∈ allocRets := by decide
theorem ret903 : (903, "malloc@GOTPCREL", "malloc") ∈ allocRets := by decide
theorem ret1215 : (1215, "malloc@GOTPCREL", "malloc") ∈ allocRets := by decide
theorem ret1735 : (1735, "malloc@GOTPCREL", "malloc") ∈ allocRets := by decide
theorem ret1748 : (1748, "malloc@GOTPCREL", "malloc") ∈ allocRets := by decide
theorem ret1817 : (1817, "_RNvCs5fGHjzWXRav_7___rustc12___rust_alloc", "_RNvCs5fGHjzWXRav_7___rustc12___rust_alloc") ∈ allocRets := by decide
theorem ret1965 : (1965, "_RNvCs5fGHjzWXRav_7___rustc19___rust_alloc_zeroed", "_RNvCs5fGHjzWXRav_7___rustc19___rust_alloc_zeroed") ∈ allocRets := by decide

end

omit [Host] in
/-- The table `allocRets` is the code's. -/
theorem allocRets_ok : ∀ q ∈ allocRets, (q.1 - 1, some q.2.1) ∈ callsIn WitnessProve.code 0 WitnessProve.code.length ∧ 0 < q.1 := by
  decide +kernel

omit [Host] in
theorem allocRets_lookup : ∀ q ∈ allocRets, allocOf.lookup q.2.1 = some (q.2.2, (· = 0)) := by
  intro q hq
  simp only [allocRets, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [allocOf, List.lookup]

/-- **From an allocation's return at the cut `B`, a step that tests the answer** (`alloc_then`). -/
theorem back_fails {i : Nat} {l f : Label} {fails : BitVec 64 → Prop} (hi : (i, some l) ∈ callsIn WitnessProve.code 0 WitnessProve.code.length) (hl : allocOf.lookup l = some (f, fails)) (hBi : B.i = i + 1)
    (h : Eventually (step1 Host.exe) (Back k c O s f B PB) s)
    (h' : ∀ g r, At2 k c.m0 2008 O NoH B PB g r (rtRel (RelC c)) → Eventually (step1 Host.exe) (fun st ↦ (fails (reg r.data .rax) ∧ RefusedExit st) ∨ Q st) r) :
    Eventually (step1 Host.exe) (fun st ↦ Refused k s st ∨ Q st) s :=
  alloc_then hi hl (P := fun r ↦ ∃ g, At2 k c.m0 2008 O NoH B PB g r (rtRel (RelC c)))
    (h.mono fun _ ⟨hb, g, hB⟩ ↦ ⟨hBi ▸ hB.pc, hb, g, hB⟩) fun r ⟨g, hB⟩ ↦ h' g r hB

/-- **At an allocation's return at the cut `B`, the step that tests the answer**, for a call of `allocRets`. -/
theorem back_go {l f : Label} (hi : (B.i, l, f) ∈ allocRets) (h : Back k c O s f B PB r)
    (h' : ∀ g, At2 k c.m0 2008 O NoH B PB g r (rtRel (RelC c)) → Eventually (step1 Host.exe) (fun st ↦ (reg r.data .rax = 0 ∧ RefusedExit st) ∨ Q st) r) :
    Eventually (step1 Host.exe) (fun st ↦ Refused k s st ∨ Q st) r := by
  obtain ⟨h1, h2⟩ := allocRets_ok _ hi
  obtain ⟨hb, g, hB⟩ := h
  exact (eventually_reaches (h' g hB)).mono fun _ ⟨h, hr⟩ ↦ h.imp_left fun ⟨hf, hx⟩ ↦
    hb.refused (by simp only at h2; rw [hB.pc, Nat.sub_add_cancel h2]) h1 (allocRets_lookup _ hi) hf hr hx

omit [Host] in
/-- The call of `posix_memalign` (1308), which answers a code. -/
theorem posix_call : (1308, some "posix_memalign@GOTPCREL") ∈ callsIn WitnessProve.code 0 WitnessProve.code.length := by decide +kernel

/-- **`back_fails`** for a call of `allocRets`, whose refusal is the null pointer. -/
theorem back_then {l f : Label} (hi : (B.i, l, f) ∈ allocRets) (h : Eventually (step1 Host.exe) (Back k c O s f B PB) s)
    (h' : ∀ g r, At2 k c.m0 2008 O NoH B PB g r (rtRel (RelC c)) → Eventually (step1 Host.exe) (fun st ↦ (reg r.data .rax = 0 ∧ RefusedExit st) ∨ Q st) r) :
    Eventually (step1 Host.exe) (fun st ↦ Refused k s st ∨ Q st) s := by
  obtain ⟨h1, h2⟩ := allocRets_ok _ hi
  exact back_fails h1 (allocRets_lookup _ hi) (Nat.sub_add_cancel h2).symm h h'

/-- **A leaf at an exit for a refused allocation**, where the cut's answer in RAX is null. -/
theorem null_leaf (hp : Placed WitnessProve.code k) {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k c.m0 2008 (Out c) H A PB g st (rtRel (RelC c))) (h0 : A.rs[0]? = some (17, 2016)) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hrsp : S.reg .rsp = some (.ptr 0 16)) (hrdi : S.reg .rdi = some (.lit 8))
    {i j : Nat} (hi : i ∈ failSites) (hpc : st'.pc = Host.addrOf (k + i)) (hax : A.S.reg .rax = some (.var j))
    (hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).eval (A.envAt k g st.data) = true)
    (hcause : g j = 0 → Host.refuses) :
    Eventually (step1 Host.exe) (fun st2 ↦ (reg st.data .rax = 0 ∧ RefusedExit st2) ∨ Q st2) st' := by
  have hz : reg st.data .rax = 0 := by
    rw [show reg st.data .rax = _ from hA.m.regs .rax _ hax]
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at hc
    exact hc
  have hgj : g j = 0 := by
    rw [show reg st.data .rax = _ from hA.m.regs .rax _ hax] at hz
    exact hz
  exact (fail_leaf hp hA h0 hm hrsp hrdi hi hpc (by decide) (hcause hgj)).mono fun _ h ↦ .inl ⟨hz, .inl h⟩

end

#guard_axioms andThen
#guard_axioms alloc_then
#guard_axioms sub_then
#guard_axioms back_then
#guard_axioms null_leaf

end ProverX64V3Clmul.KeccakGkr.Prove
