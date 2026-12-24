module

public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkOn

/-!
# Symbolic cuts, phase 2: a site leaf

A site is a fragment of a function that a walk does not run: it stops before it (its first directive a cut,
`Stop.at`), and a contract takes the machine from its start to its resume address with RSP as it was. A linked
executable's relaxed thread-local access is one (`ProverAsm.Runtime.TlsSite`): the assembly runs
`leaq …@TLSLD(%rip), %rdi; callq __tls_get_addr@PLT` there, the linked process one load of the thread pointer.

`At2.site`: the site's contract (in any step relation `R`), then the cut after it, checked as a call leaf's edge
(`callOk2`) on the leaf's state with RSP 8 lower (`SState.lowerRsp`), the call's state at its callee's entry
without the return address written (`lowerRsp`). Only RSP differs, which `callOk2` reads 8 above; the callee's
effect (`CallEff`) reads only the memory and the callee-saved registers, so the site's state gives it
(`CallEff.lowerRsp`). `At2.walkOn`: a walk from a cut of a function placed off its sites (`PlacedOn`).

HELD (TLS site-map spike, `docs/ai/prover-fv/drafts/tls-sitemap-spike.md`).
-/

namespace NativeRustcX64.Sym.Cfg

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- A machine state with RSP 8 lower, as at a callee's entry, the return address not written. -/
def lowerRsp (d : MachineData) : MachineData := { d with regs := d.regs.set64 .rsp (rspOf d - 8#64) }

/-- A symbolic state with RSP, a pointer into a region, 8 lower. -/
def _root_.NativeRustcX64.Sym.SState.lowerRsp (S : SState) : SState :=
  match S.reg .rsp with
  | some (.ptr r o) => S.setReg .rsp (some (.ptr r (o - 8)))
  | _ => S

theorem rspOf_lowerRsp (d : MachineData) : rspOf (lowerRsp d) = rspOf d - 8#64 :=
  get64_set64_self d.regs .rsp _

theorem _root_.NativeRustcX64.Sym.Match.lowerRsp [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    {r : Nat} {o : Int} (h : S.reg .rsp = some (.ptr r o)) : Match env S.lowerRsp (NativeRustcX64.Sym.Cfg.lowerRsp d) := by
  unfold SState.lowerRsp
  rw [h]
  refine hm.set64 .rsp fun u hu => ?_
  cases hu
  have hr : rspOf d = env.base r + BitVec.ofInt 64 o := hm.regs .rsp _ h
  show env.base r + BitVec.ofInt 64 (o - 8) = rspOf d - 8#64
  rw [hr, show o - 8 = o + (-8 : Int) by omega, BitVec.ofInt_add,
    show BitVec.ofInt 64 (-8) = -8#64 by decide, ← BitVec.add_assoc, BitVec.sub_eq_add_neg]

/-- A callee's effect from a state is its effect from that state with RSP 8 lower: `CallEff` reads only the
memory and the callee-saved registers. -/
theorem CallEff.lowerRsp [Kraken.Labels] {E : Env} {Out : BitVec 64 → Prop} {m0 : MachineData} {B : Cut2}
    {g' : Nat → BitVec 64} {p : Nat} {clim : List (Nat × Nat × Nat)} {Rc : BitVec 64 → Prop}
    {d1 d2 : MachineData} (h : CallEff E Out m0 B g' p clim Rc d1 d2) :
    CallEff E Out m0 B g' p clim Rc (lowerRsp d1) d2 where
  frame := h.frame
  rc := h.rc
  apart := h.apart
  kept := h.kept
  saved r hr := (h.saved r hr).trans
    (get64_set64_ne _ _ fun he => by subst he; exact absurd hr (by decide)).symm

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
  {S : SState}

/-- **A walk from a cut, the function placed off `X`** (`PlacedOn`): as `At2.walk`, the walk's cuts holding `X`
and its start outside it. -/
theorem At2.walkOn {code : List Directive} {jt : List (Nat × Nat)} {cuts X : List Nat}
    (hp : PlacedOn X code k) (hXl : noLabelIn X code = true) (hcut : cutsHold X cuts = true)
    (hA : At2 k m0 fsz Out H A P g st) (hiX : A.i ∉ X) {lv : List Leaf}
    (hw : run code jt cuts A.i A.S = some lv)
    (hret : AllOf (fun lf => lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (A.envAt k g st.data) k st' →
      Eventually (step1 Host.exe) R st') lv) :
    Eventually (step1 Host.exe) R st :=
  walk_then_on hp hXl hcut hw hiX hA.wf hret hA.pc hA.m cont

/-- **A site leaf**: the walk stopped at the site's start `st1` (a cut, `S` its state, RSP a pointer into the
frame); the site's contract `hfrag`, in the step relation `R`, takes the machine to directive `i` with RSP as
it was and `Qc` relating the two states; then `B` under `σ`, checked as a call leaf's edge on `S` with RSP 8
lower (`hok`), and `hB` as for `At2.call` from the site's state. -/
theorem At2.site {R : MachineState → (MachineState → Prop) → Prop}
    (hA : At2 k m0 fsz Out H A P g st) {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data) {r : Nat} {o : Int}
    (hrsp : S.reg .rsp = some (.ptr r o)) {i : Nat} {Qc : MachineData → MachineData → Prop}
    (hfrag : Eventually R (fun st2 => st2.pc = Host.addrOf (k + i) ∧
      rspOf st2.data = rspOf st1.data ∧ Qc st1.data st2.data) st1)
    (hi : B.i = i) {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {p : Nat} {lim clim : List (Nat × Nat × Nat)} {cp : List (Nat × Nat × Nat)} {Rc : BitVec 64 → Prop}
    (hok : callOk2 σ res resM A B p S.lowerRsp lim clim cp = true)
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      CallEff (A.envAt k g st.data) Out m0 B (gC σ res resM (A.envAt k g st.data) st2.data) p clim
        Rc st1.data st2.data ∧
      (∀ c ∈ cp, ∀ j < c.2.2, st2.data.dmem.get?
        ((B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base c.1 +
          BitVec.ofNat 64 j) =
        st1.data.dmem.get? ((A.envAt k g st.data).base c.2.1 + BitVec.ofNat 64 j)) ∧
      Fresh2 m0 st2.data Out B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases,
        q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds,
        (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat <
          q.2) ∧
      (∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ clim) a ∨ H g a →
        InLim (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) B.dirty a ∨
          H' (gC σ res resM (A.envAt k g st.data) st2.data) a ∨ Out a ∨ Unm m0 a) ∧
      P' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually R (fun st2 => At2 k m0 fsz Out H' B P'
      (gC σ res resM (A.envAt k g st.data) st2.data) st2) st1 :=
  hfrag.monoR fun st2 ⟨hpc, hsp, hq⟩ =>
    At2.call_result (st1 := ⟨lowerRsp st1.data, st1.pc⟩) (Qc := fun _ d2 => Qc st1.data d2) hA
      (hm.lowerRsp hrsp) hi hok hpc
      (by show rspOf st2.data = rspOf (lowerRsp st1.data) + 8#64
          rw [hsp, rspOf_lowerRsp, BitVec.sub_add_cancel]) hq
      fun st2 hq => (hB st2 hq).imp_left CallEff.lowerRsp

end

end

end NativeRustcX64.Sym.Cfg
