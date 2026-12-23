module

public import ProverAsm.Bus.X64.Products.Stops
public import ProverAsm.Bus.X64.Products.Q.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Rt
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `gkr::prove_products_with`: `Q`'s panics

Each of `Q`'s panics but 8724 (`qSites`) reads and writes the local area before it calls a stop entry: from
a state there whose 3080 bytes from 8 below RSP are data memory, its walk from `stopL` (the return
slot and the local area, one region) reaches the stop (`stop_callL`, `q_panic_site`); so does a
walk's leaf there, RSP the local area's base (`q_panic_leaf`). 8724 stores through the local area's
word 640 (`BIN.wLoop`'s) first: its block is walked from the leaf's own state (`Kit`'s `q_leafStop`).
-/

namespace ProverAsm.Bus.X64.Products.Q

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement ProverAsm.Statement.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

@[expose] public section

/-- `Q`'s panics but 8724, `RawVec`'s capacity overflow in the inlined `coarsen`, which stores through
`640(%rsp)` before its call (`Kit`'s `q_leafStop`). -/
def qSites : List Nat :=
  [9125, 9128, 9131, 8686, 9114, 9179, 8918, 9185, 8751, 8753, 8758, 8760, 8953, 8959, 8966, 8973, 8975, 8981,
    8994, 9005, 9013, 9020, 9030, 9108, 9171, 9195, 9199]

/-- The state of a panic's walk: RSP 8 into the return slot and the local area (3080 bytes). -/
def stopL : SState := init [3080] [(.rsp, .ptr 0 8)]

end

@[expose] public section

sym_walk wStop9125 := run code jumpTargets [] 9125 stopL
sym_walk wStop9128 := run code jumpTargets [] 9128 stopL
sym_walk wStop9131 := run code jumpTargets [] 9131 stopL
sym_walk wStop8686 := run code jumpTargets [] 8686 stopL
sym_walk wStop9114 := run code jumpTargets [] 9114 stopL
sym_walk wStop9179 := run code jumpTargets [] 9179 stopL
sym_walk wStop8918 := run code jumpTargets [] 8918 stopL
sym_walk wStop9185 := run code jumpTargets [] 9185 stopL
sym_walk wStop8751 := run code jumpTargets [] 8751 stopL
sym_walk wStop8753 := run code jumpTargets [] 8753 stopL
sym_walk wStop8758 := run code jumpTargets [] 8758 stopL
sym_walk wStop8760 := run code jumpTargets [] 8760 stopL
sym_walk wStop8953 := run code jumpTargets [] 8953 stopL
sym_walk wStop8959 := run code jumpTargets [] 8959 stopL
sym_walk wStop8966 := run code jumpTargets [] 8966 stopL
sym_walk wStop8973 := run code jumpTargets [] 8973 stopL
sym_walk wStop8975 := run code jumpTargets [] 8975 stopL
sym_walk wStop8981 := run code jumpTargets [] 8981 stopL
sym_walk wStop8994 := run code jumpTargets [] 8994 stopL
sym_walk wStop9005 := run code jumpTargets [] 9005 stopL
sym_walk wStop9013 := run code jumpTargets [] 9013 stopL
sym_walk wStop9020 := run code jumpTargets [] 9020 stopL
sym_walk wStop9030 := run code jumpTargets [] 9030 stopL
sym_walk wStop9108 := run code jumpTargets [] 9108 stopL
sym_walk wStop9171 := run code jumpTargets [] 9171 stopL
sym_walk wStop9195 := run code jumpTargets [] 9195 stopL
sym_walk wStop9199 := run code jumpTargets [] 9199 stopL

end

public section

variable [Host] {k : Nat}

/-- **A stop call from a panic's walk** (`stop_call` with the local area): from a state at `d` whose
3080 bytes from 8 below RSP are data memory and end below `2^64`, a walk from `stopL` whose leaves
all call stop entries returning to `d'` reaches a stop. -/
theorem stop_callL {code : List Directive} {jt : List (Nat × Nat)} (hp : Placed code k) {d d' : Nat}
    {lv : List Leaf} (hw : run code jt [] d stopL = some lv)
    (hl : ∀ lf ∈ lv, ∃ l ∈ stopEntries, lf.stop = .call l d') {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + d)) (h8 : 8 ≤ (rspOf st.data).toNat)
    (hnw : (rspOf st.data).toNat + 3072 ≤ 2 ^ 64) (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 3080) :
    Eventually (step1 Host.exe) AtStop st := by
  let env := Env.ofMachine st.data [(rspOf st.data - 8#64, 3080)] (fun _ => 0)
    (Host.addrOf (k + d')).toBitVec
  have hlo : (rspOf st.data - 8#64).toNat = (rspOf st.data).toNat - 8 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hwf : env.WFRo := by
    refine ⟨fun r b n hr => ?_, fun r b n hr i hi => ?_, fun r r' b b' n n' _ hne hr hr' => ?_⟩
    · match r, hr with
      | 0, hr =>
        simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        omega
    · match r, hr with
      | 0, hr =>
        simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact hmap i hi
    · match r, r', hr, hr' with
      | 0, 0, _, _ => exact absurd rfl hne
  refine walk_cases hp hw hwf (fun lf hlf => ?_) hpc ?_ fun lf hlf st' hh => ?_
  · obtain ⟨l, -, hs⟩ := hl lf hlf
    rw [hs]
    rfl
  · refine match_ofMachine (hregions := ⟨rfl, trivial⟩) ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf st.data = (rspOf st.data - 8#64) + BitVec.ofInt 64 8
    rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]
  · obtain ⟨l, hle, hs⟩ := hl lf hlf
    have hok := hh.2.2
    rw [hs] at hok
    exact .done _ ⟨l, hle, hok.1⟩

end

set_option hygiene false in
/-- A site's case of `q_panic_site`: its walk ends at a call of a stop entry. -/
local macro "site" w:ident : tactic =>
  `(tactic| exact stop_callL hp $w (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hnw hmap)

public section

variable [Host] {k : Nat}

/-- **A panic of `Q`**: from a state at one of `qSites` whose 3080 bytes from 8 below RSP are data
memory and end below `2^64`, the run is at a stop. -/
theorem q_panic_site (hp : Placed code k) {d : Nat} (hd : d ∈ qSites) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + d)) (h8 : 8 ≤ (rspOf st.data).toNat)
    (hnw : (rspOf st.data).toNat + 3072 ≤ 2 ^ 64) (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 3080) :
    Eventually (step1 Host.exe) AtStop st := by
  simp only [qSites, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · site wStop9125
  · site wStop9128
  · site wStop9131
  · site wStop8686
  · site wStop9114
  · site wStop9179
  · site wStop8918
  · site wStop9185
  · site wStop8751
  · site wStop8753
  · site wStop8758
  · site wStop8760
  · site wStop8953
  · site wStop8959
  · site wStop8966
  · site wStop8973
  · site wStop8975
  · site wStop8981
  · site wStop8994
  · site wStop9005
  · site wStop9013
  · site wStop9020
  · site wStop9030
  · site wStop9108
  · site wStop9171
  · site wStop9195
  · site wStop9199

/-- **A leaf at a panic of `Q`**, RSP the local area's base: the run reaches the stop. -/
theorem q_panic_leaf (hp : Placed code k) {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
    {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}
    (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} (hAs : Std A)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 Out H A (fun g d => Base m0 g d ∧ P g d) g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hrsp : Sy.reg .rsp = some (.ptr 8 0)) {d : Nat}
    (hd : d ∈ qSites) (hpc : st'.pc = Host.addrOf (k + d)) :
    Eventually (step1 Host.exe) AtStop st' :=
  by
  obtain ⟨-, -, hl2⟩ := hA.p.1.loc
  have hr : rspOf st'.data = g 24 := by
    rw [show rspOf st'.data = _ from hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 8 + BitVec.ofInt 64 0 = _
    rw [hAs.base (by omega)]
    exact BitVec.add_zero _
  have h8 : (A.envAt k g st.data).regions[8]? = some (g 24, 3072) := hAs.region g (by omega)
  have h9 : (A.envAt k g st.data).regions[9]? = some (g 25, 8) := hAs.region g (by omega)
  have hnw := hA.wf.noWrap 8 _ _ h8
  have hk := hm.kept_ro hA.wf
  refine q_panic_site hp hd hpc (by have := (pre_stack hpre).1; rw [hr]; omega) (by rw [hr]; exact hnw)
    fun i hi => ?_
  rw [hr, show g 24 - 8#64 = g 25 from hA.p.1.ret.symm]
  by_cases hi8 : i < 8
  · exact hk _ (hA.wf.mapped 9 _ _ h9 i hi8)
  · have e : g 25 + BitVec.ofNat 64 i = g 24 + BitVec.ofNat 64 (i - 8) := by
      rw [hA.p.1.ret]; bv_omega
    rw [e]
    exact hk _ (hA.wf.mapped 8 _ _ h8 (i - 8) (by omega))

end

end ProverAsm.Bus.X64.Products.Q
