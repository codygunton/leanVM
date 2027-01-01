module

public import ProverAsm.Bus.X64.Balance.Stops
public import ProverAsm.Contract.Bus.Rows.Balance
public import ProverAsm.Runtime.X64.Reach
public import ProverAsm.Runtime.X64.StageStop
public import ProverAsm.Runtime.X64.FailStop

/-!
# `prove_balance`'s forms: the named stops

A stop of the forms' part is a refused allocation: a call of `malloc` or `__rust_alloc` of the function answered `0`, and the run went on to the allocation's failure entry
(`raw_vec::handle_error` with a layout). Each is a `BalanceRefused`: a call of the function's stage.

- `stop_frameQ`: a panic block's walk to a property of the state at the exit;
- `refused_leaf`: a leaf at a block that calls `handle_error` with a nonzero layout comes to `RefusedExit`;
- `balance_lib`: that, after the answer `0` of a call of the function, is a `BalanceRefused`;
- `formAllocs`: the calls of the forms' part that allocate, each a call of the code.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Rows
open ProverX64V3Clmul.Bus.LeafProveBalance

@[expose] public section

section
variable [Host] {k : Nat}

/-- **A panic block's walk from the frame, to an exit with a property**: as `stop_frame`, each leaf's state at the end meets `Q`, given the run's own environment. -/
theorem stop_frameQ {code : List Directive} {jt : List (Nat × Nat)} (hp : Placed code k) {n d : Nat}
    {lv : List Leaf} (hw : run code jt [] d (init [n] [(.rsp, .ptr 0 8)]) = some lv) {d' : Nat}
    (hs : ∀ lf ∈ lv, ∃ l, lf.stop = .call l d') {Q : MachineState → Prop} {st : MachineState} {b : BitVec 64}
    (key : ∀ lf ∈ lv, ∀ st', Match (Env.ofMachine st.data [(b, n)] (fun _ => 0) (Host.addrOf (k + d')).toBitVec) lf.S st'.data →
      lf.stop.Ok (Env.ofMachine st.data [(b, n)] (fun _ => 0) (Host.addrOf (k + d')).toBitVec) k st' → Q st')
    (hpc : st.pc = Host.addrOf (k + d)) (hnw : NoWrap b n) (hmap : Mapped st.data.dmem b n) (hr : rspOf st.data = b + 8#64) :
    Eventually (step1 Host.exe) Q st := by
  let env := Env.ofMachine st.data [(b, n)] (fun _ => 0) (Host.addrOf (k + d')).toBitVec
  have hwf : env.WFRo := by
    refine ⟨fun r b' n' hr' => ?_, fun r b' n' hr' i hi => ?_, fun r r' b1 b2 n1 n2 _ hne h1 h2 => ?_⟩
    · match r, hr' with
      | 0, hr' =>
        simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr'
        obtain ⟨rfl, rfl⟩ := hr'
        exact hnw
    · match r, hr' with
      | 0, hr' =>
        simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr'
        obtain ⟨rfl, rfl⟩ := hr'
        exact hmap i hi
    · match r, r', h1, h2 with
      | 0, 0, _, _ => exact absurd rfl hne
  refine walk_cases hp hw hwf (fun lf hlf => ?_) hpc ?_ fun lf hlf st' hh => ?_
  · obtain ⟨l, hl⟩ := hs lf hlf
    rw [hl]
    rfl
  · refine match_ofMachine (hregions := ⟨rfl, trivial⟩) ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf st.data = b + BitVec.ofInt 64 8
    rw [hr]
    rfl
  · exact .done _ (key lf hlf st' hh.1 hh.2.2)

/-- A call of `raw_vec::handle_error` with a nonzero layout is a refused allocation's exit. -/
theorem refused_of_call {S0 : SState} {env : Env} {st' : MachineState} {d' : Nat} {v : Sym}
    (hok : Stop.Ok env k st' (.call rawVecHandleErrorLabel d')) (hm : Match env S0 st'.data) (hv : S0.reg .rdi = some v)
    (hne : v.eval env ≠ 0) : RefusedExit st' :=
  .inl (⟨hok.1, fun h => hne (by rw [← hm.regs .rdi v hv]; exact h)⟩ : st'.pc = Kraken.label! rawVecHandleErrorLabel ∧ reg st'.data .rdi ≠ 0)

/-- A register that the leaf holds as `8` is nonzero. -/
theorem r15_of {S0 : SState} {env : Env} {st' : MachineState} (hm : Match env S0 st'.data) (hv : S0.reg .r15 = some (.lit 8)) :
    reg st'.data .r15 ≠ 0 := by
  rw [show reg st'.data .r15 = _ from hm.regs .r15 _ hv]
  simp [Sym.eval]

/-- **A refused allocation's block**: from a state at 3818 (after `__rust_alloc`, RDI is R15), 4747, 4749 or 4751 (after `malloc(432)`, RDI 8) with RSP 8 into `fsz + 72` bytes of data memory, the run comes to the
exit of a refused allocation. -/
theorem refused_block (hp : Placed code k) {d : Nat} (hd : d = 3818 ∨ d = 4747 ∨ d = 4749 ∨ d = 4751) {st : MachineState} {b : BitVec 64}
    (hpc : st.pc = Host.addrOf (k + d)) (hnw : NoWrap b (fsz + 72)) (hmap : Mapped st.data.dmem b (fsz + 72))
    (hr : rspOf st.data = b + 8#64) (h15 : d = 3818 → reg st.data .r15 ≠ 0) :
    Eventually (step1 Host.exe) (fun st' => RefusedExit st' ∧ Reaches st st') st := by
  refine (eventually_reaches ?_).mono fun _ ⟨h, hr⟩ => ⟨h, hr⟩
  rcases hd with rfl | rfl | rfl | rfl
  · exact stop_frameQ hp wStop3818 (fun lf hlf => by obtain rfl := List.mem_singleton.1 hlf; exact ⟨_, rfl⟩)
      (fun lf hlf st' hm hok => by
        obtain rfl := List.mem_singleton.1 hlf
        exact refused_of_call hok hm (v := .reg .r15) (by decide +kernel) (by simpa [Sym.eval, Env.ofMachine] using h15 rfl)) hpc hnw hmap hr
  · exact stop_frameQ hp wStop4747 (fun lf hlf => by obtain rfl := List.mem_singleton.1 hlf; exact ⟨_, rfl⟩)
      (fun lf hlf st' hm hok => by
        obtain rfl := List.mem_singleton.1 hlf
        exact refused_of_call hok hm (v := .lit 8) (by decide +kernel) (by simp [Sym.eval])) hpc hnw hmap hr
  · exact stop_frameQ hp wStop4749 (fun lf hlf => by obtain rfl := List.mem_singleton.1 hlf; exact ⟨_, rfl⟩)
      (fun lf hlf st' hm hok => by
        obtain rfl := List.mem_singleton.1 hlf
        exact refused_of_call hok hm (v := .lit 8) (by decide +kernel) (by simp [Sym.eval])) hpc hnw hmap hr
  · exact stop_frameQ hp wStop4751 (fun lf hlf => by obtain rfl := List.mem_singleton.1 hlf; exact ⟨_, rfl⟩)
      (fun lf hlf st' hm hok => by
        obtain rfl := List.mem_singleton.1 hlf
        exact refused_of_call hok hm (v := .lit 8) (by decide +kernel) (by simp [Sym.eval])) hpc hnw hmap hr

/-- **A leaf at a refused allocation's block** (RSP 8 into region 0, the frame): the run comes to the exit. -/
theorem refused_leaf (hp : Placed code k) {m0 : MachineData} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {rel : Option (BitVec 64 → Prop)}
    (hA : At2 k m0 fsz Out H A P g st rel)
    (h0 : A.rs[0]? = some (17, fsz + 72)) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) {d : Nat} (hd : d = 3818 ∨ d = 4747 ∨ d = 4749 ∨ d = 4751)
    (hpc : st'.pc = Host.addrOf (k + d)) (h15 : d = 3818 → reg st'.data .r15 ≠ 0) :
    Eventually (step1 Host.exe) (fun st'' => RefusedExit st'' ∧ Reaches st' st'') st' := by
  have hb : (A.envAt k g st.data).regions[0]? = some (g 17, fsz + 72) := by
    show (A.regions g)[0]? = _
    rw [Cut.regions_get, h0, Option.map_some]
  have hr : rspOf st'.data = g 17 + 8#64 := by
    rw [show rspOf st'.data = _ from hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hb]
    rfl
  exact refused_block hp hd hpc (hA.wf.noWrap 0 _ _ hb)
    (fun i hi => hm.kept_ro hA.wf _ (hA.wf.mapped 0 _ _ hb i hi)) hr h15

/-- For any code `F`: its allocation at a directive is one of its stage. -/
theorem lib_mem {F : List Directive} {i : Nat} {l f : Label} {fails : BitVec 64 → Prop}
    (h : (i, l) ∈ (callsIn F 0 F.length).map fun c ↦ (c.1, c.2.getD "")) (hl : allocOf.lookup l = some (f, fails)) :
    (⟨f, Host.addrOf (k + (i + 1)), fails, RefusedExit, fun _ _ ↦ True⟩ : LibSite) ∈ (stageOf F k 0 F.length).libs :=
  List.mem_filterMap.mpr ⟨_, h, by simp only [hl, Option.map_some]⟩

/-- **A refused allocation of a call of a code's stage**: a call of the allocation `f` at directive `i` of the code, answered `v` that is a refusal, the run then on to the exit. -/
theorem lib_stop {F : List Directive} {d : List ClaimSite} {i : Nat} {l f : Label} {fails : BitVec 64 → Prop}
    (hi : (i, l) ∈ (callsIn F 0 F.length).map fun c ↦ (c.1, c.2.getD "")) (hl : allocOf.lookup l = some (f, fails))
    {s0 r st : MachineState} {v : BitVec 64} (hc : CallAnswered f s0 r v) (hv : fails v)
    (hpc : r.pc = Host.addrOf (k + (i + 1))) (hr : Reaches r st) (he : RefusedExit st) :
    StageStop { stageOf F k 0 F.length with disps := d } s0 st := by
  obtain ⟨c, h1, h2, h3, h4, h5, h6⟩ := hc
  exact .lib (c := ⟨f, Host.addrOf (k + (i + 1)), fails, RefusedExit, fun _ _ ↦ True⟩) (lib_mem hi hl) he
    ⟨c, r, ⟨h1, h2, h3.trans hpc⟩, h4, hpc, h5, h6 ▸ hv, trivial, hr⟩

/-- **A refused allocation of a call of the function.** -/
theorem balance_lib {i : Nat} {l f : Label} {fails : BitVec 64 → Prop}
    (hi : (i, l) ∈ (callsIn balanceCode 0 balanceCode.length).map fun c ↦ (c.1, c.2.getD "")) (hl : allocOf.lookup l = some (f, fails))
    (hf : ∃ calls, leafJobAllocs calls) {s0 r st : MachineState} {v : BitVec 64} (hc : CallAnswered f s0 r v) (hv : fails v)
    (hpc : r.pc = Host.addrOf (k + (i + 1))) (hr : Reaches r st) (he : RefusedExit st) : BalanceRefused k s0 st :=
  let ⟨calls, hcalls⟩ := hf
  ⟨calls, hcalls, lib_stop hi hl hc hv hpc hr he⟩

end

theorem allocOf_malloc : allocOf.lookup "malloc@GOTPCREL" = some ("malloc", (· = 0)) := rfl

theorem allocOf_rust : allocOf.lookup rustAllocLabel = some (rustAllocLabel, (· = 0)) := rfl

/-- The calls of the forms' part that allocate: `malloc` of each side's block, `__rust_alloc` of each side's six tables. -/
def formAllocs : List (Nat × Label) :=
  [(3471, "malloc@GOTPCREL"), (3873, "malloc@GOTPCREL"), (4369, "malloc@GOTPCREL")] ++
    ([3494, 3575, 3631, 3690, 3746, 3831, 3891, 3952, 4025, 4082, 4158, 4308, 4387, 4441, 4543, 4607, 4661, 4725].map
      fun i ↦ (i, rustAllocLabel))

theorem formAllocs_all : (formAllocs.all fun c ↦ ((callsIn balanceCode 0 balanceCode.length).map fun c ↦ (c.1, c.2.getD "")).contains c) = true := by
  decide +kernel

theorem formAllocs_calls : ∀ c ∈ formAllocs, c ∈ (callsIn balanceCode 0 balanceCode.length).map fun c ↦ (c.1, c.2.getD "") := fun c hc ↦
  List.mem_of_elem_eq_true (List.all_eq_true.1 formAllocs_all c hc)

end

end ProverAsm.Bus.X64.Balance
