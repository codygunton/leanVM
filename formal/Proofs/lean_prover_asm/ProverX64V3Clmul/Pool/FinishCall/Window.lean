module

public import ProverAsm.Runtime.OpenSite
public import ProverAsm.Runtime.QuietKit
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import ProverAsm.Runtime.X64.PlacedBut
import ProverAsm.Witness.ImageSplit

/-!
# The two dispatches of `finish` in `segments::run`: the checks of their openings and of their waits (x86-64)

Each pass of `finish` opens its dispatch with `movq $0, 256(%rbp)`. From there to `drain`'s call, with the wake loop, is the window; from `drain`'s
return to the end of the spin on `Pool::exited`, with the loop that closes `Pool::entry`, is the wait. `Window` has a dispatch's certificate and its
checks:

| | opening | `drain`'s call | its return | the wait's end | the wake loop |
|---|---|---|---|---|---|
| `fixWin` | `3763` | `3775` | `3776` | `3793` | `4191` to `4219` |
| `cntWin` | `3994` | `4006` | `4007` | `4024` | `4220` to `4248` |

The site holds the pool in RBP; it has no slot of its own in either part. The closing bit is not in a register at the call: each round of the loop loads
it into RDX. `Window.quiet`, `Window.out`: what the pool's contract asks of the wait, and the registers at its end.

No window and no wait has the directive 2131, the end of the segments' dispatch, and the checks do not read it. So they hold where `segments::run` is placed but for 2131 (`Window.frag`, `Window.waitFrag`).
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun (code)

@[expose] public section

/-- The wait's directives, from `drain`'s return at `ret`. -/
def waitCode (ret : Nat) : List Directive := (code.drop ret).take 18

/-- The checker's states of the wait: no register of known value. -/
def waitTable (ret : Nat) : List (Nat × Quiet.AS) := Quiet.table .rbp [] (waitCode ret) 17 (Quiet.start [])

/-- What the code after the wait uses, as at the call: RSP, the pool in RBP, the dispatch lock's flag in R13, the site's RBX. -/
def waitRegs : List (Reg64 × Quiet.AV) := [(.rsp, .ini .rsp 0), (.rbp, .ini .rbp 0), (.r13, .ini .r13 0), (.rbx, .ini .rbx 0)]

/-- The site: its call entered at `m`, for the pool at `p`. -/
abbrev waitCtx (p : BitVec 64) (m : MachineData) : Quiet.Ctx := ⟨p, m, .rbp, []⟩

/-- At the read of worker `t + 1`'s flag, for a dispatch opened at `opn`. -/
def headOf (cert : Open.Cert) (opn : Nat) : Open.St := Open.cutOf cert code 60 opn (Open.openSt .rbp [] cert)

/-- **A dispatch's window and wait, checked**: opened at `opn`, `drain`'s call at `cert.call`, its return at `ret`; the callee-saved registers at the
call are `fin`: RBP the pool, R13 as at the opening, and RBX where the site needs it (`kb`). -/
structure Window where
  opn : Nat
  ret : Nat
  cert : Open.Cert
  fin : Open.Vals
  kb : Bool
  call : cert.call + 1 = ret
  rd : cert.rd = []
  wr : cert.wr = []
  /-- Whatever the directive at 2131 is. -/
  check : (fun d ↦ Open.check cert fin (code.set 2131 d) (headOf cert opn) 60 opn (Open.openSt .rbp [] cert)) = fun _ ↦ true
  apart : ret + 18 ≤ 2131 ∨ 2131 < ret
  fixed : fin.fixed cert = true
  regs : fin.regs.lookup .rbp = some (.var 1) ∧ fin.regs.lookup .r13 = some (.var 33) ∧ (kb = true → fin.regs.lookup .rbx = some (.var 21))
  wait : Quiet.check .rbp [] (waitCode ret) 17 (Quiet.start []) = true
  waitOut : (waitTable ret).all (fun x ↦ decide (x.1 ≤ 17) && (decide (x.1 ≠ 17) || (decide (x.2.ph = .waited) &&
    waitRegs.all fun y ↦ decide (Quiet.getR x.2.regs y.1 = some y.2)))) = true
  last : Quiet.isInstr (waitCode ret)[17 - 1]? = true

/-- The fixups' certificate: `drain`'s call, the read of a worker's flag, the loop's counter R15, no own slot, the labels. -/
def fixCert : Open.Cert := ⟨3775, 4201, [.r15], [], [], [(".LSegmentsRun_616", 4191), (".LSegmentsRun_617", 4196),
  (".LSegmentsRun_618", 4200), (".LSegmentsRun_591", 3772), (".LSegmentsRun_835", 5111)]⟩

/-- The count pass's certificate. -/
def cntCert : Open.Cert := ⟨4006, 4230, [.r15], [], [], [(".LSegmentsRun_646", 4003), (".LSegmentsRun_683", 4220),
  (".LSegmentsRun_684", 4225), (".LSegmentsRun_685", 4229), (".LSegmentsRun_836", 5119)]⟩

/-- **The fixups' dispatch.** -/
def fixWin : Window where
  opn := 3763
  ret := 3776
  cert := fixCert
  fin := Open.finalsOf fixCert code 60 [] (headOf fixCert 3763)
  kb := false
  call := rfl
  rd := rfl
  wr := rfl
  check := by kernel_rfl
  apart := by decide
  fixed := by decide +kernel
  regs := by decide +kernel
  wait := by decide +kernel
  waitOut := by decide +kernel
  last := by decide +kernel

/-- **The count pass's dispatch.** -/
def cntWin : Window where
  opn := 3994
  ret := 4007
  cert := cntCert
  fin := Open.finalsOf cntCert code 60 [] (headOf cntCert 3994)
  kb := false
  call := rfl
  rd := rfl
  wr := rfl
  check := by kernel_rfl
  apart := by decide
  fixed := by decide +kernel
  regs := by decide +kernel
  wait := by decide +kernel
  waitOut := by decide +kernel
  last := by decide +kernel

end

public section

section
variable [Host] {k : Nat} {p : BitVec 64} {m : MachineData} (W : Window)

omit [Host] in
private theorem of_set {α : Type} {F : List α} {n : Nat} {P : List α → Prop} (d : α) (h : ∀ d, P (F.set n d)) : P F := by
  by_cases hn : n < F.length
  · have h1 := h F[n]
    rwa [List.set_getElem_self] at h1
  · have h1 := h d
    rwa [List.set_eq_of_length_le (Nat.le_of_not_lt hn)] at h1

/-- The code of the window, where the function is placed but for 2131. -/
theorem Window.frag (hp : PlacedBut 2131 code k) : ∃ f, Quiet.Frag f k ∧ Open.check W.cert W.fin f (headOf W.cert W.opn) 60 W.opn (Open.openSt .rbp [] W.cert) = true := by
  have key : ∀ {f : List Directive}, NativeRustcX64.Placed f k → Quiet.Frag f k := fun {f} hp ↦ by
    have := Quiet.Frag.of_placed hp 0 f.length
    rwa [List.drop_zero, List.take_length, Nat.add_zero] at this
  rcases hp with hp | ⟨-, d, -, hp⟩
  · exact ⟨_, key hp, of_set (P := fun f ↦ Open.check W.cert W.fin f (headOf W.cert W.opn) 60 W.opn (Open.openSt .rbp [] W.cert) = true) (.label "") (congrFun W.check)⟩
  · exact ⟨_, key hp, congrFun W.check d⟩

/-- The code of the wait, where the function is placed but for 2131. -/
theorem Window.waitFrag (hp : PlacedBut 2131 code k) : Quiet.Frag (waitCode W.ret) (k + W.ret) := by
  rcases hp with hp | ⟨-, d, -, hp⟩
  · exact Quiet.Frag.of_placed hp W.ret 18
  · have e : ((List.set code 2131 d).drop W.ret).take 18 = waitCode W.ret := List.ext_getElem? fun i ↦ by
      have h := W.apart
      unfold waitCode
      rw [List.getElem?_take, List.getElem?_take]
      split
      · rw [List.getElem?_drop, List.getElem?_drop, List.getElem?_set_ne (by omega)]
      · rfl
    exact e ▸ Quiet.Frag.of_placed hp W.ret 18

/-- **The site meets `QuietWait`**: its call entered at `m` with the pool in RBP; `J` its states before the call. -/
theorem Window.quiet (hp : PlacedBut 2131 code k) {J : MachineState → Prop}
    (hJ : ∀ st₀, J st₀ → st₀.pc = Kraken.label! drainLabel → rspOf st₀.data = rspOf m → reg st₀.data .rdi = p →
      ∀ g, calleeSaved g = true → st₀.data.regs.get64 g = m.regs.get64 g) (hK : (waitCtx p m).Ok)
    (hret : retOf m = Host.addrOf (k + W.ret)) :
    QuietWait Host.exe p (waitCtx p m).Slot m J (Host.addrOf (k + (W.ret + 17))) (Quiet.Inv (waitCtx p m) (k + W.ret) (waitTable W.ret)) :=
  Quiet.quietWait_of (K := waitCtx p m) (o := 17) (kn := []) (W.waitFrag hp) hK hJ (fun _ _ h ↦ nomatch h) hret W.wait

/-- **At the wait's end** RSP, RBP, R13 and RBX are as the call left them. -/
theorem Window.out (hp : PlacedBut 2131 code k) {st : MachineState} (h : Quiet.Inv (waitCtx p m) (k + W.ret) (waitTable W.ret) st)
    (hpc : st.pc = Host.addrOf (k + (W.ret + 17))) :
    rspOf st.data = rspOf m + 8#64 ∧ st.data.regs.get64 .rbp = m.regs.get64 .rbp ∧ st.data.regs.get64 .r13 = m.regs.get64 .r13 ∧
      st.data.regs.get64 .rbx = m.regs.get64 .rbx ∧ st.data.df = false := by
  have hall := List.all_eq_true.mp W.waitOut
  obtain ⟨x, hx, hxo, t, hs⟩ := Quiet.Inv.out (o := 17) (W.waitFrag hp) h hpc
    (fun x hx ↦ of_decide_eq_true (Bool.and_eq_true_iff.mp (hall x hx)).1) W.last
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hall x hx)).2 with h | h
  · exact absurd hxo (of_decide_eq_true h)
  have hreg := fun y (hy : y ∈ waitRegs) ↦ hs.regs y (Quiet.getR_mem (of_decide_eq_true
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 y hy)))
  have hini : ∀ {r : Reg64}, r ≠ .rsp → (Quiet.AV.ini r 0).Ok (waitCtx p m) t st.data.dmem (st.data.regs.get64 r) →
      st.data.regs.get64 r = m.regs.get64 r := by
    intro r hne h
    have h : st.data.regs.get64 r = Quiet.Ctx.ini (waitCtx p m) r + BitVec.ofNat 64 0 := h
    rw [h, BitVec.add_zero, Quiet.Ctx.ini, ite_eq_right hne]
  refine ⟨?_, hini nofun (hreg (.rbp, .ini .rbp 0) (by simp [waitRegs])), hini nofun (hreg (.r13, .ini .r13 0) (by simp [waitRegs])),
    hini nofun (hreg (.rbx, .ini .rbx 0) (by simp [waitRegs])), hs.df⟩
  have h : st.data.regs.get64 .rsp = Quiet.Ctx.ini (waitCtx p m) .rsp + BitVec.ofNat 64 0 := hreg (.rsp, .ini .rsp 0) (by simp [waitRegs])
  rw [BitVec.add_zero, Quiet.Ctx.ini, ite_eq_left rfl] at h
  exact h

end

/-- Every stop entry is a stop that the pool's contract allows a claim: `resume_unwind` is one of them. -/
theorem atStop_ok [Host] : StopsOk AtStop :=
  ⟨fun _ h ↦ h, .inr fun _ h ↦ ⟨resumeUnwindLabel, by decide +kernel, h⟩⟩

/-- The passes' claims have no stop. -/
theorem noStop_ok [Host] : StopsOk (fun _ ↦ False) :=
  ⟨fun _ h ↦ h.elim, .inl fun _ h ↦ h.elim⟩

#guard_axioms Window.quiet
#guard_axioms Window.out

end

end ProverX64V3Clmul.Pool.FinishCall
