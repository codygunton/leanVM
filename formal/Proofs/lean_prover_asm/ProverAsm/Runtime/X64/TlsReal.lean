module

public import ProverAsm.Runtime.X64.TlsWorker
public import Bridge.ProverX64V3Clmul.Code.Ntt.TransposeLaneMajorClosure0Closure0

/-!
# The pinned code's pair in `transpose_lane_major`'s task closure, on the dispatcher and on a worker

The dispatcher runs this closure for its own tasks, and each worker runs it for its claims. The pair is at its
directives 13 and 14.
-/

namespace ProverAsm.Runtime.TlsRun

open NativeRustcX64 ProverAsm.Runtime.TlsPair ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0

@[expose] public section

/-- The label of the pair's `tls_index`. -/
abbrev realIndex : Label := scratchTlsIndexLabel

end

public section

theorem real_pair : (pairCode realIndex).IsInfixAt code 13 := by
  show (pairCode realIndex).IsPrefix (code.drop 13)
  decide +kernel

variable [Host] {Q : MachineState → Prop} {kc kp ks : Nat} {tb : BitVec 64} {s : MachineState}

/-- **The dispatcher's site.** The return address on the stack selects the continuation: the open function is open at the
directive after THIS pair only, and `stub_reach` returns each other caller to its own address. -/
theorem dispatcher_site (hc : NativeRustcX64.Placed code kc) (h7 : Host.layout.size (kc + 13) = 7)
    (h5 : Host.layout.size (kc + 13 + 1) = 5) (hp : NativeRustcX64.Placed pltEntry kp)
    (hf : NativeRustcX64.Placed (stub tb (Host.addrOf (kc + 13 + 2))) ks) (hQ : Outside Q (kc + 13) kp ks)
    (h : Eventually (step1 Host.exe) Q s) :
    Eventually (siteStep (step1 Host.exe) (·.pc = Host.addrOf (kc + 13)) (Inside (kc + 13)) (MovFs0 tb))
      (fun s ↦ Q s ∨ Off (·.pc = Host.addrOf (kc + 13)) (fun s ↦ SiteOk tb realIndex s.data ∧ GotOk s.data) (Inside (kc + 13)) s) s :=
  pair_run ⟨real_pair.trans hc.1 (by simp [pairCode]), h7, h5, hp, hf⟩ hQ h

/-- **The worker's site**, for a segment that ends at the call: with the move, the claim comes to the next boundary `Q`. -/
theorem worker_site {rt : Runtime} {Rd Wr : BitVec 64 → Prop} (hc : NativeRustcX64.Placed code kc)
    (h7 : Host.layout.size (kc + 13) = 7) (h5 : Host.layout.size (kc + 13 + 1) = 5) (hp : NativeRustcX64.Placed pltEntry kp)
    (hs : ∀ l ∈ "__tls_get_addr@PLT" :: oneStepCalls, ∀ j < 2, Host.addrOf (kc + 13 + j) ≠ Kraken.label! l)
    (hs' : ∀ l ∈ oneStepCalls, Kraken.label! "__tls_get_addr@PLT" ≠ Kraken.label! l)
    (hgot : ¬ Rd (gotAddr "__tls_get_addr"))
    (hQ : ∀ m, (∀ j < 2, ¬ Q ⟨m, Host.addrOf (kc + 13 + j)⟩) ∧ ¬ Q ⟨m, Kraken.label! "__tls_get_addr@PLT"⟩)
    (h : Eventually (RunStepIn Host.exe rt Rd Wr) (fun s ↦ RtCallInOpen rt tb Rd Wr s Q) s) :
    Eventually (siteStep (WStep rt tb Rd Wr) (·.pc = Host.addrOf (kc + 13)) (Inside (kc + 13)) (MovFs0 tb))
      (fun s ↦ Q s ∨ Off (·.pc = Host.addrOf (kc + 13)) (fun s ↦ SiteOk tb realIndex s.data) (Inside (kc + 13)) s) s :=
  worker_run ⟨real_pair.trans hc.1 (by simp [pairCode]), h7, h5, hp, hs, hs'⟩ hgot hQ (seg_run h)

end

end ProverAsm.Runtime.TlsRun
