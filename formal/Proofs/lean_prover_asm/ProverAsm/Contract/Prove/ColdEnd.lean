module

public import ProverAsm.Contract.Prove.ColdArms
public import ProverAsm.Layout.X64.Build.S4.ColdStep
import ProverAsm.Heavy

/-!
# From 2009 with no pool to 2656

`Cx.Env.coldEnd9`: the arm `ColdEnd9` of the join. No dispatch up to 2009 set the pool up. A table's fill does, the
KECCAK fill at the latest (`ColdIn.fills`). From there the back part runs from the moved start, whose arguments are
without the steps' lanes: these were freed at 2022.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.Back
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

set_option Elab.async false

public section

/-- **2009 to 2656 with no pool at 2009, and two threads or more.** `hcf`: the fills' contracts with no pool; `hfs`:
with one. `hpad`: the `padding` functions, with their stops in `c.Stp`. -/
theorem Cx.EnvP.coldEnd9 [Host] {c : Cx} {Sr Sd S2 Sm kt kj kR kL kLin kc km Sf Sp : Nat}
    (E : c.EnvP (BuildCodeBut 2656 c.cd kt kj kR kL kLin kc km) Sr Sd S2 Sm) (hSf : Sf + 8 ≤ c.S) (hSp : Sp + 8 ≤ c.S)
    (hnc : NCommittedSpec) (hpad : S4.PaddingS c.Stp c.rt Sp)
    (hcf : ProverAsm.Layout.TableFill.ColdFillsSpecS c.rt Sf c.Si c.cell c.tb c.off (Disp.PlAt c.tb c.off) c.Stp)
    (hfs : ProverAsm.Layout.TableFill.FillsSpecS c.rt Sf c.cell c.tb c.off) : c.ColdEnd9 := by
  rintro h2 s e ⟨g, hQ, J⟩
  have C : S4.ColdIn c.rt c.S c.σ0 c.tb c.off c.prog c.img c.steps c.a c.n c.pool c.wp0 c.line c.m0 :=
    ⟨E.start, E.cold, E.link, E.reads, E.threads⟩
  obtain ⟨κ, hκ⟩ := E.memLen
  have hcl := E.claim
  have hbu := E.budget
  refine (C.fills (Q := stackQ s.data) E.code.main (E.panicOk _) hSf E.taus E.sr E.free hnc hSp hpad
    (by rw [hκ]; exact Nat.two_pow_pos κ) hcf (fun _ _ _ _ _ _ h ↦ h) hfs h2 E.held (.inr ⟨g, s, hQ, J⟩)).bind
    fun e1 hx ↦ ?_
  rcases hx with ⟨line, rt₀, σn, p, wp, sc, m1, h1, h3, h4, K, W, g', hA⟩ | hx | hx
  · have : PanicOk c.Stp (onFoot c.a.freeLanes m1) := S4.panicOk_freed (E.panicOk c.a.inputs)
    have ho : sc.off = c.off := by rw [h1]; rfl
    exact (back_2624 (Stp := c.Stp) E.code.main E.code.memory E.code.counters W.buildPre (ho.symm ▸ E.drain) (by omega)
      E.drainS E.sr E.sm E.free E.memcpy E.memcpyM hκ hA).mono fun st hx ↦ hx.imp_right fun ⟨h5, h6, h7⟩ ↦
        ⟨h5, (h6.release W.buildPre (by have := E.sr; omega)).of_freeLanes, h7.mono fun _ ⟨h8, h9⟩ ↦
          ⟨h8, rt₀, σn, c.n, p, wp, sc, _, m1, ⟨h3, h4, ho, ⟨_, .inr rfl⟩, W.buildPre, by rw [← W.tbs, h1]; rfl, rfl,
          ⟨_, _, .inr rfl, ⟨_, rfl⟩, fun b hb ↦ (List.mem_cons.mp hb).imp_right freed1_taken,
            fun ha ↦ absurd (congrArg BuildArgs.blocksBuf ha).symm E.held, W, K⟩⟩, h9⟩⟩
  · exact .done _ (.inl hx)
  · exact .done _ (.inl hx)

/-- `Cx.EnvP.coldEnd9` where the function is placed and each failed allocation is a stop. -/
theorem Cx.Env.coldEnd9 [Host] {c : Cx} {Sr Sd S2 Sm kt kj kR kL kLin kc km Sf Sp : Nat}
    (E : c.Env Sr Sd S2 Sm kt kj kR kL kLin kc km) (hSf : Sf + 8 ≤ c.S) (hSp : Sp + 8 ≤ c.S)
    (hnc : NCommittedSpec) (hpad : PaddingKeptSpec c.rt Sp)
    (hcf : ProverAsm.Layout.TableFill.ColdFillsSpecS c.rt Sf c.Si c.cell c.tb c.off (Disp.PlAt c.tb c.off) c.Stp)
    (hfs : ProverAsm.Layout.TableFill.FillsSpecS c.rt Sf c.cell c.tb c.off) : c.ColdEnd9 :=
  (E.but 2656).coldEnd9 hSf hSp hnc (.of_fail E.fail hpad) hcf hfs

end

#guard_axioms Cx.Env.coldEnd9

end ProverAsm.Contract.Prove.EntryImage
