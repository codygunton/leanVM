module

public import ProverX64V3Clmul.Runtime.DispKit.InitCall
public import ProverX64V3Clmul.Runtime.DispKit.NamedCall

/-!
# `POOL`'s setup at `POOL`'s test, with its call and its return named (x86-64)
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll)
open ProverX64V3Clmul.Trace (writesIn get?_of_unwritten)

public section

variable [Host] {code : List Directive} {k : Nat}

/-- **`POOL`'s setup, with its call and its return named**: from `POOL`'s test (`s`) with `POOL` not initialized, under the setup's contract (`P`, `Q`, stopping in `Stp`, keeping the frame mapped), to the setup's entry; from there to a stop in `Stp` or to the return `e`; and from `e` by the jump back from `back` to the lock's
directive `s'`, memory and the registers `kr` those of `e`. -/
theorem init_step_callOf {jt : List (Nat × Nat)} {cuts cuts' : List Nat}
    {s back s' fsz : Nat} (hp : WalkFrom code k jt cuts s) (hp' : WalkFrom code k jt cuts' back) {l : Label} {kr : List Reg64} {lv lv' : List Leaf}
    (hw : run code jt cuts s (onceS fsz) = some lv) (hok : initOk l kr back lv = true)
    (hw' : run code jt cuts' back (callS fsz) = some lv') (hok' : jmpOk s' kr lv' = true)
    {Stp : MachineState → Prop} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (hspec : CallOrStop Stp (Kraken.label! l) P Q) {base : BitVec 64}
    (hQk : ∀ m m', Q m m' → ∀ q, InRange base fsz q → (m.dmem.get? q).isSome → (m'.dmem.get? q).isSome)
    (h16 : 16 ≤ fsz) (hnw : NoWrap base fsz) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + s)) (hrsp : rspOf st.data = base + 16#64)
    (hmap : Mapped st.data.dmem base fsz) (hPnw : NoWrap (addrOf poolLabel) 12)
    (hPmap : Mapped st.data.dmem (addrOf poolLabel) 12) (hap : Apart base fsz (addrOf poolLabel) 12)
    (hun : PoolUninit st.data.dmem)
    (hpre : ∀ m, AtSetupCall k back base kr st.data m → P m) :
    NamedCall (fun c ↦ c.pc = Kraken.label! l ∧ AtSetupCall k back base kr st.data c.data) Stp
      (fun c e (_ : Unit) ↦ c.pc = Kraken.label! l ∧ AtSetupCall k back base kr st.data c.data ∧ e.pc = retOf c.data ∧ rspOf e.data = rspOf c.data + 8#64 ∧ Q c.data e.data)
      (fun o st' ↦ ∃ c e, o = some (c, e, ()) ∧ st'.pc = Host.addrOf (k + s') ∧ rspOf st'.data = base + 16#64 ∧
        (∀ q, st'.data.dmem.get? q = e.data.dmem.get? q) ∧ (∀ r ∈ kr, reg st'.data r = reg e.data r) ∧ st'.data.df = e.data.df) st := by
  -- The walk to the call is `init_step` with the setup's entry as the stop.
  refine Eventually.bind (init_stepOf (Stp := fun c ↦ c.pc = Kraken.label! l ∧ AtSetupCall k back base kr st.data c.data) (P := AtSetupCall k back base kr st.data) (Q := fun _ _ ↦ False)
    hp hp' hw hok hw' hok' (fun m hm ↦ .done _ (.inr ⟨rfl, hm⟩)) (fun _ _ h ↦ h.elim) h16 hnw hpc hrsp hmap hPnw hPmap hap hun fun _ h ↦ h) fun st1 h1 ↦ ?_
  rcases h1 with ⟨hpc0, hA⟩ | ⟨_, _, _, h, _⟩
  swap
  · exact h.elim
  obtain ⟨dm, pcm⟩ := st1
  subst hpc0
  refine .done _ (.inr ⟨⟨rfl, hA⟩, (hspec dm (hpre dm hA)).mono fun st2 h2 ↦ ?_⟩)
  rcases h2 with ⟨hpc2, hrsp2, hq⟩ | hstop2
  swap
  · exact .inl hstop2
  refine .inr ⟨(), ⟨rfl, hA, hpc2, hrsp2, hq⟩, ?_⟩
  -- The jump back to the lock.
  have hkm : Mapped st2.data.dmem base fsz := fun i hi ↦ hQk _ _ hq _ (inRange_of_lt _ hi) (hA.kept _ (hmap i hi))
  have hrsp2' : rspOf st2.data = base + 16#64 := by
    rw [hrsp2, hA.rsp, BitVec.add_assoc]
    rfl
  set env' : Env := Env.ofMachine st2.data [(base, fsz)] with henv'
  have hwf' : env'.WFRo := (Env.wf_of (env := env') ⟨⟨hkm, hnw⟩, trivial⟩
    (List.pairwise_singleton _ _)).toWFRo
  have hm2 : Match env' (callS fsz) st2.data := match_ofMachine ⟨rfl, trivial⟩ ⟨by
    show reg st2.data .rsp = base + BitVec.ofInt 64 16
    exact hrsp2', trivial⟩ trivial trivial trivial
  obtain ⟨lf', rfl⟩ : ∃ lf', lv' = [lf'] := by
    match lv', hok' with
    | [lf'], _ => exact ⟨lf', rfl⟩
    | [], h' => simp [jmpOk] at h'
    | _ :: _ :: _, h' => simp [jmpOk] at h'
  simp only [jmpOk, Bool.and_eq_true, decide_eq_true_eq] at hok'
  obtain ⟨⟨⟨⟨-, hstop'⟩, hrsp'⟩, hwi'⟩, hkeep'⟩ := hok'
  refine hp' hw' hwf' (fun lf hlf ↦ by
      rw [List.mem_singleton] at hlf; subst hlf; rw [hstop']; trivial)
    (hpc2.trans hA.retA) hm2 fun lf hlf st3 h3 ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm3, -, hpc3⟩ := h3
  rw [hstop'] at hpc3
  refine .done _ ⟨_, st2, rfl, hpc3, ?_, fun q ↦ ?_, fun r hr ↦ ?_, hm3.df⟩
  · exact (hm3.regs .rsp _ hrsp').trans (by
      show base + BitVec.ofInt 64 16 = base + 16#64
      rfl)
  · exact get?_of_unwritten hm3 hwf' hwi' fun r hr ↦ by cases hr
  · exact reg_of_keepsAll (fun r v h ↦ hm3.regs r v h) hkeep' hr

/-- `init_step_callOf` where the function is placed, but perhaps for one directive to which the two walks do not come. -/
theorem init_step_call {c : Nat} (hp : PlacedBut c code k) {jt : List (Nat × Nat)} {cuts cuts' : List Nat} [F : FenceAt c code jt cuts] [F' : FenceAt c code jt cuts']
    {s back s' fsz : Nat} {l : Label} {kr : List Reg64} {lv lv' : List Leaf}
    (hw : run code jt cuts s (onceS fsz) = some lv) (hok : initOk l kr back lv = true)
    (hw' : run code jt cuts' back (callS fsz) = some lv') (hok' : jmpOk s' kr lv' = true)
    {Stp : MachineState → Prop} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (hspec : CallOrStop Stp (Kraken.label! l) P Q) {base : BitVec 64}
    (hQk : ∀ m m', Q m m' → ∀ q, InRange base fsz q → (m.dmem.get? q).isSome → (m'.dmem.get? q).isSome)
    (h16 : 16 ≤ fsz) (hnw : NoWrap base fsz) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + s)) (hrsp : rspOf st.data = base + 16#64)
    (hmap : Mapped st.data.dmem base fsz) (hPnw : NoWrap (addrOf poolLabel) 12)
    (hPmap : Mapped st.data.dmem (addrOf poolLabel) 12) (hap : Apart base fsz (addrOf poolLabel) 12)
    (hun : PoolUninit st.data.dmem)
    (hpre : ∀ m, AtSetupCall k back base kr st.data m → P m) (hi : s ∉ F.B := by decide +kernel) (hi' : back ∉ F'.B := by decide +kernel) :
    NamedCall (fun c ↦ c.pc = Kraken.label! l ∧ AtSetupCall k back base kr st.data c.data) Stp
      (fun c e (_ : Unit) ↦ c.pc = Kraken.label! l ∧ AtSetupCall k back base kr st.data c.data ∧ e.pc = retOf c.data ∧ rspOf e.data = rspOf c.data + 8#64 ∧ Q c.data e.data)
      (fun o st' ↦ ∃ c e, o = some (c, e, ()) ∧ st'.pc = Host.addrOf (k + s') ∧ rspOf st'.data = base + 16#64 ∧
        (∀ q, st'.data.dmem.get? q = e.data.dmem.get? q) ∧ (∀ r ∈ kr, reg st'.data r = reg e.data r) ∧ st'.data.df = e.data.df) st :=
  init_step_callOf (hp.walkFrom hi) (hp.walkFrom hi') hw hok hw' hok' hspec hQk h16 hnw hpc hrsp hmap hPnw hPmap hap hun hpre

end

#guard_axioms init_step_call

end ProverX64V3Clmul.DispKit
