module

public import ProverAsm.Model.Shim.Main
public import ProverX64V3Clmul.Shim.Contracts
import ProverAsm.Heavy

/-!
# The context of the statement's executor from `start`'s program

`StartProgram.context`: `start`'s program for a valid input, with its hint map in any order, exports advice that gives the statement's executor the context
(`Exec.Ctx.of`) of the statement's own advice. `Main.start_okOr` says this of the execution only; the replay's steps (`ReplayParts`) are stated on the context.
-/

namespace ProverAsm.Model.Shim

open LeanVM LeanVM.Prover
open ProverAsm.Model.Execute ProverAsm.Statement

public section

/-- **`start`'s program on a valid input's words**, for each order of its hint map: the compiled program is good and encodes the statement's, and its advice has the
statement's frame, streams, context and execution. -/
theorem start_context {x : Input} {A : Areas} (hv : ValidInput x) (he : Encodes x A)
    (hmf : x.adv.mainFrame < 2 ^ 32) {pI pH pA pNB pNL pS pE pV : Nat}
    (hI : AreaOk pI A.instructions.length 8) (hH : AreaOk pH A.hints.length 8) (hA : AreaOk pA A.armSizes.length 8)
    (hNB : AreaOk pNB (ProverAsm.Statement.nameBytes A.names).length 1) (hNL : AreaOk pNL A.names.length 8)
    (hS : AreaOk pS A.streams.length 8) (hE : AreaOk pE A.entries.length 8) (hV : AreaOk pV A.values.length 8) :
    ∃ p : Program, OkOr (start (Header.ofInput x A pI pH pA pNB pNL pS pE pV) (Contents.ofAreas A)) p ∧
      ∀ hints', hints'.Perm p.decoded.hints → (p.decoded.compiled hints').Good ∧ (p.decoded.compiled hints').Encodes x.prog ∧
        p.decoded.witness = x.adv.streams ∧ ((p.decoded.compiled hints').advice p.decoded.witness).mainFrame = x.adv.mainFrame ∧
        Exec.Ctx.of x.prog ((p.decoded.compiled hints').advice p.decoded.witness) = Exec.Ctx.of x.prog x.adv ∧
        Exec.execute x.prog x.input ((p.decoded.compiled hints').advice p.decoded.witness) = Exec.execute x.prog x.input x.adv := by
  obtain ⟨hs, ops, hperm, hpw, hmap, hfits, hcount, hok⟩ := decode_okOr gInj hv he hmf hI hH hA hNB hNL hS hE hV
  have hlen : ops.length = 2 ^ x.prog.logSize := by simpa using congrArg List.length hmap
  refine ⟨⟨⟨ops, hs.map fun e ↦ (e.1, e.2.map RHint.ofExec), x.adv.mainFrame, x.adv.streams, (x.input.word0, x.input.word1)⟩,
    stackBytecode (ops.map fun op ↦ (encode op).getD [])⟩, ?_, fun hints' hp ↦ ?_⟩
  · unfold start
    exact hok.bind ((programNew_okOr hlen hv.1).bind (OkOr.pure _))
  · obtain ⟨hgood, henc⟩ := compiled_spec hv hperm hpw hmap hfits hcount hp
    exact ⟨hgood, henc, rfl, rfl, ctxOf_congr rfl (advice_table_eq hv.2.2.2.1 hperm hp _), execute_advice_eq hv.2.2.2.1 hperm hp⟩

/-- **The same of `StartProgram`.** -/
theorem _root_.ProverX64V3Clmul.Shim.StartProgram.context {x : Input} {program : Program} (hv : ValidInput x)
    (h : ProverX64V3Clmul.Shim.StartProgram x program) :
    let cp := program.decoded.compiled program.decoded.hints
    cp.Good ∧ cp.Encodes x.prog ∧ program.decoded.witness = x.adv.streams ∧ (cp.advice program.decoded.witness).mainFrame = x.adv.mainFrame ∧
      Exec.Ctx.of x.prog (cp.advice program.decoded.witness) = Exec.Ctx.of x.prog x.adv ∧
      Exec.execute x.prog x.input (cp.advice program.decoded.witness) = Exec.execute x.prog x.input x.adv := by
  obtain ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, henc, hmf, ⟨hI, hH, hA, hNB, hNL, hS, hE, hV⟩, q, hq, hs, hperm, rfl⟩ := h
  obtain ⟨p, hok, hall⟩ := start_context hv henc hmf hI hH hA hNB hNL hS hE hV
  have hpq : q = p := by
    unfold ProverAsm.Model.End.startRun at hq
    rcases hok o with ⟨o', h⟩ | h
    · rw [StateT.run'_eq] at hq
      simp only [StateT.run, h] at hq
      exact (Except.ok.inj hq).symm
    · rw [StateT.run'_eq] at hq
      simp only [StateT.run, h] at hq
      cases hq
  subst hpq
  exact hall hs hperm

end

end ProverAsm.Model.Shim

#guard_axioms ProverX64V3Clmul.Shim.StartProgram.context
