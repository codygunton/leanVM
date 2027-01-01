module

public import ProverAsm.Layout.X64.Build.Front
public import ProverAsm.Layout.X64.Frag.Kit

/-!
# The memory's length at the build's start (118 to 152) (x86-64)

`start_stop`: with a memory whose length is no power of two, the build's start stops (`log_mem`'s `assert!`, the `panic`
at 1289). The instruction at 1856 may be another one (`PlacedBut`): the run does not come to it.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

public section

/-- **A memory whose length is no power of two stops the build at its start.** -/
theorem start_stop [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
    {sc : Scratches} {a : BuildArgs}
    {m0 : MachineData} (hp : PlacedBut 1856 code k) (h : BuildPreAt .none rt S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (hne : ¬ ∃ κ, a.mem.len = 2 ^ κ) : Eventually (step1 Host.exe) AtStop ⟨m0, Host.addrOf (k + 118)⟩ := by
  have hA : AtB k σ0 T sc a (tb + addrOf inTaskDtpoffLabel) m0 c0 (P0 m0) (startG (tb + addrOf inTaskDtpoffLabel) m0)
      ⟨m0, Host.addrOf (k + c0.i)⟩ :=
    (start_at h hS8 (fun q hq hx ↦ hq (let ⟨r, hr, hin⟩ := hx; ⟨r, List.mem_append_left _ hr, hin⟩)) rfl).toRel
  have hrs : c0.rs[0]? = some (17, 2888 + 8) := rfl
  have pow : CmpOp.apply .eq .W32 (UnOp.apply .popcnt .W64 ((Sym.load 1 24 8).eval
      (c0.envAt k (startG (tb + addrOf inTaskDtpoffLabel) m0) m0)))
      (BitVec.ofNat 64 1) = true → False := fun hx ↦ by
    have hv : (Sym.load 1 24 8).eval (c0.envAt k (startG (tb + addrOf inTaskDtpoffLabel) m0) m0) = BitVec.ofNat 64
        a.mem.len :=
      ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (ProverAsm.Bus.X64.wordAt_of_usizeAt h.args.1.1.2.1)
    have hl := (ProverAsm.Layout.X64.Frag.log2_of_popcnt hx).1
    rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.args.1.1.2.1.1] at hl
    exact hne ⟨_, hl⟩
  refine At2.walkB (cuts := cuts1) (jt := jt) hp hA w0 ⟨trivial, trivial, rfl, trivial, trivial⟩ ?_
  obtain ⟨r0, r3, -⟩ := stops1_rsp
  have hs : ∀ d ∈ stopSites, WalkFrom code k jt [] d := fun d hd ↦ hp.walkFrom ((by decide +kernel : ∀ d ∈ stopSites, d ∉ near1856) d hd)
  refine ⟨fun s hl ↦ stop_leafOf hs hA hrs hl.1 r0 (by decide) hl.2.2, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
    fun s hl ↦ stop_leafOf hs hA hrs hl.1 r3 (by decide) hl.2.2, trivial⟩
  · obtain ⟨-, ⟨-, -, hx⟩, -⟩ := hl
    exact (pow (Eq.mp (Bool.not_eq_false' _) hx.1)).elim
  · obtain ⟨-, ⟨-, -, hx⟩, -⟩ := hl
    exact (pow (Eq.mp (Bool.not_eq_false' _) hx.1)).elim

end

#guard_axioms start_stop

end ProverAsm.Layout.X64.Build
