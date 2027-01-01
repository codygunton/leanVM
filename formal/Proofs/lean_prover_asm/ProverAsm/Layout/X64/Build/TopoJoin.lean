module

public import ProverAsm.Layout.X64.Build.TopoCall
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.D1Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `g_powers`' dispatch after `TOPOLOGY`'s setup (218)

The slow path of `TOPOLOGY`'s test jumps back to `.LBB325_28` (218), past the test. `cD218` is `cD` there; `wD218` has
`wD`'s three leaves (the inline path twice, the publication).

- `cD218_step`: `cD_step` from 218, for `BuildPreCore`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-- **`cD` at `.LBB325_28` (218)**, where the slow path of `TOPOLOGY`'s test comes back. -/
def cD218 : Cut2 := { cD with i := 218 }

sym_walk wD218 := run code jt cutsD cD218.i cD218.S

end

/-- The inline path from 218 (`wD_i_ok`). -/
theorem wD218_i_ok : edgeOk2 σDI cD218 c377 rD wD218.S0 dirtyF = true ∧
    (dirtyFD ++ dirtyF).all (covered σDI [] cD218 c377) = true := by
  decide +kernel

/-- The publication's start from 218 (`wD_p_ok`). -/
theorem wD218_p_ok : edgeOk2 [] cD218 cP rD wD218.S1 dirtyF = true ∧
    (dirtyFD ++ dirtyF).all (covered [] [] cD218 cP) = true := by
  decide +kernel

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs σ : RtState} {T : Nat} {cold : Option Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs}
  {m0 d : MachineData}

/-- **To the two paths from `.LBB325_28` (218)**, where the slow path of `TOPOLOGY`'s test comes back: the inline path at task `0`, for at most `4096` words or fewer than two threads; else the publication. -/
theorem cD218_step (hp : Placed code k) (h : BuildPreCore cold rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 cD218 (PD rt S σs (threadsOf cold T) k tb
    (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 c377
        (fun g d => PD rt S σs (threadsOf cold T) k tb (tb + addrOf inTaskDtpoffLabel) m0 g d ∧ g 93 = 0) g st2) ∨
      2 ≤ threadsOf cold T ∧ ∃ g, 4096 < (g 26).toNat ∧ AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 cP
          (PD rt S σs (threadsOf cold T) k tb (tb + addrOf inTaskDtpoffLabel) m0) g st2) st := by
  have hrs : cD218.rs[0]? = some (17, 2888 + 8) := rfl
  obtain ⟨⟨⟨hB, σ, hr, hbuf⟩, -⟩, hT, h87⟩ := id hA.p
  have wr : ∀ {σ : List (Nat × Sym)} {B : Cut2} {S' : SState} {lim : List (Nat × Nat × Nat)},
      edgeOk2 σ cD218 B rD S' lim = true → writesWithin S' lim = true := fun hok => by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have go : ∀ {S' : SState} {st1 : MachineState} {g'}, Match (cD218.envAt k g st.data) S' st1.data → writesWithin S' dirtyF = true →
      (∀ j < 88, g' j = g j) → PD rt S σs (threadsOf cold T) k tb (tb + addrOf inTaskDtpoffLabel) m0 g' st1.data :=
          fun hm hw hg =>
    hA.p.move hg hm.df (hr.walkCore h hS8 hA hrs hm (by decide) hw)
      (hbuf.imp id fun hf => freshK_step hf hf.1 fun i hi => hm.kept_ro hA.wf _ (hf.2.2.1 i hi))
  -- the inline path, to `c377`
  have inl : ∀ st1 : MachineState, Match (cD218.envAt k g st.data) wD218.S0 st1.data → st1.pc = Host.addrOf (k + c377.i) →
      ∃ g, AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 c377
        (fun g d => PD rt S σs (threadsOf cold T) k tb (tb + addrOf inTaskDtpoffLabel) m0 g d ∧ g 93 = 0) g st1 :=
            fun st1 hm hpc => by
    obtain ⟨hok, hcov⟩ := wD218_i_ok
    have hg : ∀ j < 88, gOf σDI (cD218.envAt k g st.data) j = g j := fun j hj => gOf_low (n := 93) (by decide) _ (by omega)
    have h87' := (hg 87 (by decide)).trans h87
    exact ⟨_, At2.next (B := c377) (σ := σDI) (p := rD) (lim := dirtyF) (H' := fun _ _ => False)
      (P' := fun g d => PD rt S σs (threadsOf cold T) k tb (tb + addrOf inTaskDtpoffLabel) m0 g d ∧ g 93 = 0) hA hm hpc
          hok (fresh2_none (by decide))
      (fun q hq => aliasD_at hA (rest := []) rfl rfl (B := c377) (rest' := []) rfl hg h87' _ q hq)
      (boundsD_atCore h hA (B := c377) rfl rfl rfl (hg 17 (by decide)) h87' _)
      (fun a ha => .inl (ha.elim (fun ha => covered_all (fun _ _ => rfl) hcov ha) False.elim)) ⟨go hm (wr hok) hg, rfl⟩⟩
  refine At2.walk (cuts := cutsD) (jt := jt) hp hA wD218 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st1 hl => .done _ (.inl (inl st1 hl.1 hl.2.2)), fun st1 hl => .done _ (.inl (inl st1 hl.1 hl.2.2)), fun st1 hl => ?_, trivial⟩
  -- the publication's start
  obtain ⟨hm, ⟨hc, hn, -⟩, hpc⟩ := hl
  obtain ⟨hok, hcov⟩ := wD218_p_ok
  have hg : ∀ j < 88, gOf [] (cD218.envAt k g st.data) j = g j := fun _ _ => rfl
  refine .done _ (.inr ⟨?_, _, ?_, At2.next (B := cP) (σ := []) (p := rD) (lim := dirtyF) (H' := fun _ _ => False)
    (P' := PD rt S σs (threadsOf cold T) k tb (tb + addrOf inTaskDtpoffLabel) m0) hA hm hpc hok
    (fresh2_none (by decide))
    (fun q hq => aliasD_at hA (rest := []) rfl rfl (B := cP) (rest' := []) rfl hg h87 _ q hq)
    (boundsD_atCore h hA (B := cP) rfl rfl rfl rfl h87 _)
    (fun a ha => .inl (ha.elim (fun ha => covered_all (fun _ _ => rfl) hcov ha) False.elim)) (go hm (wr hok) hg)⟩)
  rotate_left
  · have hn' : (SBool.cmp .ult .W64 (.var 26) (.lit 4097)).eval (cD218.envAt k g st.data) = false := hn
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64] at hn'
    have : ¬ (g 26).toNat < 4097 := by simpa [BitVec.ult] using hn'
    show 4096 < (g 26).toNat
    omega
  have h2 : ¬ (g 85 + g 84).toNat < 2 := by
    have hc' : (SBool.cmp .ult .W64 (.bin .add .W64 (.var 85) (.var 84)) (.lit 2)).eval (cD218.envAt k g st.data) = false := hc
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64] at hc'
    simpa [BitVec.ult] using hc'
  rw [BitVec.toNat_add, Nat.add_comm, hT] at h2
  exact Nat.le_of_not_lt fun hlt => h2 (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hlt)

end

#guard_axioms cD218_step

end ProverAsm.Layout.X64.Build
