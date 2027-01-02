module

public import ProverAsm.Whir.X64.Ring.Stops
public import ProverAsm.Runtime.X64.NullFrom
public import ProverAsm.Heavy

/-!
# The ring switch's ends

The ring switch calls `malloc` twice, for the states' buffer and for the copy of the claim's point, and a null answer ends the run at `raw_vec::handle_error` with a layout: `RingEnd` names the call. The two
other calls of stop entries on the way (3866, 3872) are checks of the claim: the first compares a length with itself, the second compares the packed witness with the cube of the claim's point, `Packed`.
-/

namespace ProverAsm.Whir.X64.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked

set_option Elab.async false

@[expose] public section

/-- **The packed witness fits the claim's point**: its words, from R14 to R13, are at most the cube of the point's `n` coordinates. -/
def Packed (m0 : MachineData) (n : Nat) : Prop := n < 64 ∧ (reg m0 .r13 - reg m0 .r14).toNat ≤ 2 ^ n

/-- **The ends of the ring switch**, from `s0`: a null answer of `malloc` at one of its two calls, returning to 89 or 167, and `handle_error` with a layout after it. -/
def RingEnd [Host] (k : Nat) (s0 st : MachineState) : Prop :=
  ∃ e ∈ [89, 167], ∃ r : MachineState, r.pc = Host.addrOf (k + e) ∧ NullFrom s0 "malloc" r ∧ Reaches r st ∧ FailStop st

/-- The state at a call of `handle_error`: RSP 8 into the 8 bytes below it, the layout's alignment in RDI. -/
def failS : SState := init [8] [(.rsp, .ptr 0 8), (.rdi, .lit 8)]

sym_walk wFail4450 := run code jt [] 4450 failS
sym_walk wFail4456 := run code jt [] 4456 failS

end

public section

variable [Host] {k : Nat} {s0 s st : MachineState}

/-- **A call of `handle_error`**: from a state at 4450 or 4456 whose 8 bytes below RSP are data memory. -/
theorem fail_site (hp : Placed code k) {d : Nat} (hd : d = 4450 ∨ d = 4456) (hpc : st.pc = Host.addrOf (k + d)) (h8 : 8 ≤ (rspOf st.data).toNat)
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) (hdi : reg st.data .rdi = BitVec.ofNat 64 8) (href : Host.refuses) : Eventually (step1 Host.exe) FailStop st := by
  have key : ∀ {d' : Nat} {S : SState} {lv : List Leaf}, run code jt [] d failS = some lv → lv = [⟨[], S, .call rawVecHandleErrorLabel d'⟩] → S.reg .rdi = some (.lit 8) →
      Eventually (step1 Host.exe) FailStop st := fun {d' S lv} hw hlv hS ↦ by
    let env := Env.ofMachine st.data [(rspOf st.data - 8#64, 8)] (fun _ ↦ 0) (Host.addrOf (k + d')).toBitVec
    have hlo : (rspOf st.data - 8#64).toNat = (rspOf st.data).toNat - 8 := by
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    have one : ∀ {r : Nat} {b : BitVec 64} {n : Nat}, env.regions[r]? = some (b, n) → r = 0 ∧ b = rspOf st.data - 8#64 ∧ n = 8 := fun {r b n} hr ↦ by
      match r, hr with
      | 0, hr =>
        simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
        exact ⟨rfl, hr.1.symm, hr.2.symm⟩
    have hwf : env.WFRo := by
      refine ⟨fun r b n hr ↦ ?_, fun r b n hr i hi ↦ ?_, fun r r' b b' n n' _ hne hr hr' ↦ absurd ((one hr).1.trans (one hr').1.symm) hne⟩
      · obtain ⟨-, rfl, rfl⟩ := one hr
        have := (rspOf st.data).isLt
        omega
      · obtain ⟨-, rfl, rfl⟩ := one hr
        exact hmap i hi
    subst hlv
    refine walk_then hp hw hwf ⟨rfl, trivial⟩ hpc ?_ ⟨fun st' hh ↦ .done _ ⟨hh.2.2.1, ?_⟩, trivial⟩
    · refine match_ofMachine (hregions := ⟨rfl, trivial⟩) ⟨?_, hdi, trivial⟩ trivial trivial trivial
      show rspOf st.data = (rspOf st.data - 8#64) + BitVec.ofInt 64 8
      rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]
    · rw [show reg st'.data .rdi = BitVec.ofNat 64 8 from hh.1.regs .rdi _ hS]
      exact ⟨by decide, href⟩
  rcases hd with rfl | rfl
  · exact key wFail4450 rfl rfl
  · exact key wFail4456 rfl rfl

/-- **A leaf at a call of `handle_error`**, as `stop_leaf`. -/
theorem fail_leaf (hp : Placed code k) {m0 : MachineData} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st' : MachineState} {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 Out H A P g st rel) (hrs : A.rs[0]? = some (17, 18016)) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hrsp : S.reg .rsp = some (.ptr 0 8)) (hdi : S.reg .rdi = some (.lit 8)) {d : Nat} (hd : d = 4450 ∨ d = 4456) (hpc : st'.pc = Host.addrOf (k + d)) (href : Host.refuses) :
    Eventually (step1 Host.exe) FailStop st' := by
  have h0 := Fragment.region0 (size := 18008) hA hrs st.data
  have hnw := hA.wf.noWrap 0 _ _ h0
  have hr : rspOf st'.data = Fragment.fragBase m0 + 8#64 := by
    rw [show rspOf st'.data = _ from hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq h0]
    rfl
  have hb8 : (Fragment.fragBase m0 + 8#64).toNat = (Fragment.fragBase m0).toNat + 8 := toNat_add_ofNat _ 8 (by omega)
  refine fail_site hp hd hpc (by rw [hr, hb8]; omega) (fun i hi ↦ ?_) (hm.regs .rdi _ hdi) href
  rw [hr, BitVec.add_sub_cancel]
  exact hm.kept_ro hA.wf _ (hA.wf.mapped 0 _ _ h0 i (by omega))

/-- A null answer on a run from a state that `s0` reaches. -/
theorem _root_.ProverAsm.Runtime.NullFrom.pre {l : Label} {r : MachineState} (h0 : Reaches s0 s) (h : NullFrom s l r) : NullFrom s0 l r :=
  let ⟨c, ⟨h1, h2, h3⟩, h4⟩ := h
  ⟨c, ⟨h0.trans h1, h2, h3⟩, h4⟩

/-- The ends are calls of a stop entry. -/
theorem RingEnd.atStop (h : RingEnd k s0 st) : AtStop st :=
  let ⟨_, _, _, _, _, _, h1, _⟩ := h
  ⟨rawVecHandleErrorLabel, by decide +kernel, h1⟩

/-- **The ends, named by the opening's allocations**. -/
theorem RingEnd.stage {G : Stage} (hG : ∀ e ∈ [89, 167], ∃ exit, LibSite.c "malloc" (Host.addrOf (k + e)) exit ∈ G.libs ∧ ∀ st, FailStop st → exit st) (h : RingEnd k s0 st) : StageStop G s0 st := by
  obtain ⟨e, he, r, hpc, hn, hr, hs⟩ := h
  obtain ⟨exit, hm, hx⟩ := hG e he
  rw [← hpc] at hm
  exact hn.stop hm hr (hx _ hs)

end

end ProverAsm.Whir.X64.Ring
