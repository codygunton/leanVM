module

public import ProverX64V3Clmul.Execute.WalkMem.E2.ExpPow.States
public import ProverX64V3Clmul.Execute.WalkMem.HintEntry
public import ProverX64V3Clmul.Execute.WalkMem.Leaf
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public import ProverX64V3Clmul.Execute.GPowLoop
public import ProverX64V3Clmul.Pool.GPowers.Seed
public import ProverX64V3Clmul.Pool.GPowers.SeedModel

/-!
# `walk::<Mem>`'s inlined `g_pow` (x86-64): the loop

The loop (`GPowLoop`) in `walk::<Mem>`: its walks start in `powS` at any machine in `On` with the
iteration's locals (`pow_match`), a leaf that wrote nothing keeps them (`On.leaf_quiet`), so
`pow_run` is `GPowLoop.pow_run` with that invariant.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.ExpPow

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.FieldE
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.GPowLoop (PowCode PowWalks)
open ProverX64V3Clmul.Pool.GPowers (powAcc)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat}

/-- The loop's environment at `m`: the fixed regions, the lookup (region `5`). -/
abbrev powEnv (c : Ctx) (m : MachineData) : Env :=
  c.env m [(addrOf lcpi1Label, 16)] [5] 0

/-- **The loop's walks start in `powS`**: at any machine in `On` with the iteration's locals. -/
theorem pow_match {m : MachineData} (hon : On c s L m) {pc steps fp : Nat}
    (hit : IterLocals c pc steps fp m.dmem) :
    (powEnv c m).WFRo ∧ Match (powEnv c m) powS m := by
  have hb5 : (powEnv c m).regions[5]? = some (addrOf lcpi1Label, 16) := rfl
  have hb0 : (powEnv c m).base 0 = c.R - 8#64 :=
    Env.base_eq (c.env_base_fixed _ _ _ _ c.fixedRegs_frame)
  obtain ⟨hlk, hal, -⟩ := hon.held.wconsts
  refine ⟨hon.env_wf_ro (fun e he ↦ by
      rw [List.mem_singleton] at he; subst he
      exact hon.roData_ok (by simp [roData, keccakRoLabels_eq]))
    (fun j hj ↦ by simp at hj; subst hj; simp), ?_⟩
  refine hon.handler_match (regs := []) (al := []) (labs := [(lcpi1Label, 5)])
    (ws := c27Words ++ [⟨5, 0, 8, .lit Field.Inv.spillLo⟩, ⟨5, 8, 8, .lit Field.Inv.spillHi⟩])
    (bd := [alignFact 5 16]) (fun l hl ↦ ?_) (fun q hq ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun w hw ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil)
  · simp only [List.mem_singleton] at hl; subst hl; exact Env.base_eq hb5
  · simp only [List.mem_singleton] at hq; subst hq
    show (BinOp.apply .and .W64 ((powEnv c m).base 5 + BitVec.ofInt 64 0)
      (BitVec.ofNat 64 15)).toNat < 1
    have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
    rw [Env.base_eq hb5, z0, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
    rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  · rcases List.mem_append.mp hw with hw | hw
    · exact c27_words hit hb0 w hw
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> simp only at hi ⊢ <;> rw [Env.base_eq hb5]
      · show m.dmem.get? (addrOf lcpi1Label + BitVec.ofNat 64 (0 + i)) =
          some (Sym.byteOf (BitVec.ofNat 64 Field.Inv.spillLo) i)
        rw [hlk (0 + i) (by simp [Field.Inv.spillBytes]; omega)]
        interval_cases i <;> rfl
      · show m.dmem.get? (addrOf lcpi1Label + BitVec.ofNat 64 (8 + i)) =
          some (Sym.byteOf (BitVec.ofNat 64 Field.Inv.spillHi) i)
        rw [hlk (8 + i) (by simp [Field.Inv.spillBytes]; omega)]
        interval_cases i <;> rfl

/-- **The loop runs to its end** in `walk::<Mem>` (`GPowLoop.pow_run`, the invariant `On` with
the iteration's locals): from `iM` with the exponent `e ≠ 0` (RAX, RCX `0`), at `iE` with the
result `powAcc r b e`, memory, RSP, the direction flag and the kept registers as at the start. -/
theorem pow_run (hpl : Placed ExecuteMem.code k) {P : PowCode} (hw : PowWalks ExecuteMem.code jt powS P)
    {pc steps fp : Nat} :
    ∀ (e : Nat) (st : MachineState), On c s L st.data →
      IterLocals c pc steps fp st.data.dmem → st.pc = Host.addrOf (k + P.iM) → e ≠ 0 →
      e < 2 ^ 64 → reg st.data .rax = BitVec.ofNat 64 e → reg st.data .rcx = 0#64 →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + P.iE) ∧
        st'.data.dmem = st.data.dmem ∧ rspOf st'.data = rspOf st.data ∧
        st'.data.df = st.data.df ∧
        reg st'.data P.r = powAcc (reg st.data P.r) (reg st.data P.b) e ∧
        ∀ x ∈ P.ks, reg st'.data x = reg st.data x) st :=
  fun e st hon hit ↦ GPowLoop.pow_run (I := fun m ↦ On c s L m ∧ IterLocals c pc steps fp m.dmem)
    (E := powEnv c) hpl hw (fun _ _ ↦ rfl) (fun _ h ↦ pow_match h.1 h.2)
    (fun _ _ _ h hm hmem hrsp ↦
      have ⟨hd, hr, hdf, hon'⟩ := h.1.leaf_quiet (pow_match h.1 h.2).1 hm hmem hrsp
      ⟨hd, hr, hdf, hon', hd ▸ h.2⟩) e st ⟨hon, hit⟩

#guard_axioms pow_run

end

end ProverX64V3Clmul.Execute.WalkMem.E2.ExpPow
