module

public import Elf.X64.Sym.Cfg.Rt
public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# Calls of an allocation failure's entry in a cut proof

A contract that may stop only on an allocation failure (`ProverAsm.Statement.SpecOrAlloc`, the WHIR
fragments' `FragmentOrAlloc`) ends a run at `AtAllocFailure`, not at any stop (`AtStop`). The cut
framework's `stop_call` and `At2.stop_leaf` (`Elf.X64.Sym.Cfg.Rt`) reach `AtStop`; here are the
same two steps for the calls of entries in any list `Ls` of labels, and their instances for
`allocFailureEntries`:

- `entry_call`: a walk from `stopS` whose leaves all call an entry of `Ls` reaches one.
- `At2.entry_leaf`: a leaf at such a call's cut, RSP 8 into region 0, reaches one.
- `alloc_call`: `Ls := allocFailureEntries`, the run at `AtAllocFailure`.

Such a contract's post also keeps the hole unmapped (`HoleKept`). A walk does: a byte that was not
data memory at its start is in none of its regions, which are data memory (`Env.WFRo`), so the walk
leaves it as it was (`Match.holeKept`).
-/

namespace NativeRustcX64.Sym.Cfg

open ProverAsm.Runtime

@[expose] public section

section
variable [Host] {k : Nat}

/-- **A walk keeps every byte that was not data memory**, the hole's among them: such a byte is in
none of the regions, so the walk's end has it as its start had (`Match.outside`). -/
theorem Match.holeKept {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) (hwf : env.WFRo)
    {d : MachineData} (h0 : env.mem0 = d.dmem) : HoleKept d m := fun p _ hn => by
  have hout : env.Outside p := fun r b n hr ⟨h1, h2⟩ => by
    have hmap := hwf.mapped r b n hr (p.toNat - b.toNat) (by omega)
    rw [show b + BitVec.ofNat 64 (p.toNat - b.toNat) = p by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by have := hwf.noWrap r b n hr; omega)]
      omega, h0, Option.isNone_iff_eq_none.mp hn] at hmap
    cases hmap
  rw [hm.outside p hout, h0]
  exact hn

/-- **A call of an entry of `Ls` from a walk's leaves**: from a state at `d` whose 8 bytes below RSP
are data memory, a walk from `stopS` whose leaves all call entries of `Ls` returning to `d'` reaches
one of them. -/
theorem entry_call (Ls : List Label) {code : List Directive} {jt : List (Nat × Nat)} (hp : Placed code k)
    {d d' : Nat} {lv : List Leaf} (hw : run code jt [] d stopS = some lv)
    (hl : ∀ lf ∈ lv, ∃ l ∈ Ls, lf.stop = .call l d') {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + d)) (h8 : 8 ≤ (rspOf st.data).toNat)
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l ∈ Ls, st.pc = Kraken.label! l) st := by
  let env := Env.ofMachine st.data [(rspOf st.data - 8#64, 8)] (fun _ => 0)
    (Host.addrOf (k + d')).toBitVec
  have hwf : env.WFRo := by
    refine ⟨fun r b n hr => ?_, fun r b n hr i hi => ?_, fun r r' b b' n n' _ hne hr hr' => ?_⟩
    · match r, hr with
      | 0, hr =>
        simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        have := (rspOf st.data).isLt
        have hlo : (rspOf st.data - 8#64).toNat = (rspOf st.data).toNat - 8 := by
          rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
        omega
    · match r, hr with
      | 0, hr =>
        simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact hmap i hi
    · match r, r', hr, hr' with
      | 0, 0, _, _ => exact absurd rfl hne
  refine (walk_casesAcc (Rd := fun _ => True) (Wr := fun _ => True) hp hw hwf (fun lf hlf => ?_)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial) hpc ?_ fun lf hlf st' hh => ?_).step1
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

/-- **A leaf at a call's cut**, RSP 8 into region 0 (of more than 8 bytes): the call's own lemma `hs`
(`entry_call` from the site) puts the run where `Q` holds. -/
theorem At2.entry_leaf {Q : MachineState → Prop} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k m0 fsz Out H A P g st)
    {b : BitVec 64} {n : Nat} (h0 : (A.envAt k g st.data).regions[0]? = some (b, n)) (hn : 8 < n)
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hrsp : S.reg .rsp = some (.ptr 0 8))
    {d : Nat} (hs : ∀ st : MachineState, st.pc = Host.addrOf (k + d) → 8 ≤ (rspOf st.data).toNat →
      Mapped st.data.dmem (rspOf st.data - 8#64) 8 → Eventually (step1 Host.exe) Q st)
    (hpc : st'.pc = Host.addrOf (k + d)) :
    Eventually (step1 Host.exe) Q st' := by
  have hnw := hA.wf.noWrap 0 b n h0
  have hr : rspOf st'.data = b + 8#64 := by
    rw [show rspOf st'.data = _ from hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq h0]
    rfl
  have hb8 : (b + 8#64).toNat = b.toNat + 8 := toNat_add_ofNat b 8 (by omega)
  refine hs st' hpc (by rw [hr, hb8]; omega) fun i hi => ?_
  rw [hr, BitVec.add_sub_cancel]
  exact hm.kept_ro hA.wf _ (hA.wf.mapped 0 b n h0 i (by omega))

/-- **A call of an allocation failure's entry from a walk's leaves** reaches `AtAllocFailure`. -/
theorem alloc_call {code : List Directive} {jt : List (Nat × Nat)} (hp : Placed code k) {d d' : Nat}
    {lv : List Leaf} (hw : run code jt [] d stopS = some lv)
    (hl : ∀ lf ∈ lv, ∃ l ∈ ProverAsm.Statement.allocFailureEntries, lf.stop = .call l d')
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + d)) (h8 : 8 ≤ (rspOf st.data).toNat)
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) :
    Eventually (step1 Host.exe) ProverAsm.Statement.AtAllocFailure st :=
  entry_call _ hp hw hl hpc h8 hmap

end

end

end NativeRustcX64.Sym.Cfg
