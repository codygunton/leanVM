module

public import ProverAsm.Commit.X64.Ood.Cuts
public import Bridge.ProverAsm.Statement.Commit.X64
public import NativeProver.Transcript.Bytes
public import NativeRustcProverX64.Transcript.Proof.Common

/-!
# `ood_sample`'s calls of stop entries are not reached

The calls of stop entries (`stopSites`) are cuts of the main walks; each leaf there is refuted from its conditions
(decision 14(c)):

- `panic_fmt` at 7225 (`.LBB325_1141`, assembly line 107698): the walk from `cM` takes it when the state's tag at
  `960(%rsp)` is not `0` (a grind's challenge waiting). After `sample_vec` the sponge is one that drew
  `log_n ≥ 1` challenges (`sampledN_ground`), so none waits and the tag is `0` (`load_tag_at`, `panic_conds`).
- `slice_index_fail` at 7038 (`.LBB325_1117`, line 107487): the walk from `cJ` takes it when the lane `4 c`
  is not below `22`. The count `c` is below `4` (`PJ`), so the lane is at most `12` (`lane_conds`).
-/

namespace ProverAsm.Commit.X64.Ood

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

public section

/-- A challenge drawn leaves no grind's challenge waiting. -/
theorem sampled_ground_none (sp : Sponge) : (ProverAsm.Statement.Transcript.sampled sp).2.ground = none := by
  cases h : sp.ground <;>
    simp [ProverAsm.Statement.Transcript.sampled, LeanVM.Protocol.Compile.squeeze, h, LeanVM.Protocol.Compile.duplex]

/-- The sponge after `n + 1` challenges is the one after `n` from the sponge after the first. -/
theorem sampledN_snd_succ (sp : Sponge) (n : Nat) :
    (sampledN sp (n + 1)).2 = (sampledN (ProverAsm.Statement.Transcript.sampled sp).2 n).2 := by
  simp only [sampledN]

/-- **After at least one challenge no grind's challenge waits.** -/
theorem sampledN_ground (sp : Sponge) (n : Nat) (hn : 0 < n) : (sampledN sp n).2.ground = none := by
  induction n generalizing sp with
  | zero => omega
  | succ n ih =>
    rw [sampledN_snd_succ]
    rcases n with _ | n
    · simp only [sampledN]
      exact sampled_ground_none sp
    · exact ih _ (by omega)

/-- The tag of a state `o` bytes into region `r` with no challenge waiting, as the environment loads it:
zero. -/
theorem load_tag_at [Kraken.Labels] {env : Env} {r o : Nat} {s : Sponge}
    (h : ProverAsm.Statement.TranscriptTier.FsAt env.mem0 (env.base r + BitVec.ofNat 64 o) s)
    (hg : s.ground = none) : env.load r o 8 = 0 := by
  obtain ⟨B, hB, hat⟩ := h
  have h8 : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 o) (B.take 8) := fun i hi => by
    rw [List.length_take] at hi
    rw [hat i (by omega), List.getElem_take]
  rw [NativeProver.Transcript.take_tag hB hg] at h8
  exact NativeRustcProverX64.Transcript.load_word h8

/-- **`panic_fmt`'s leaf (7225) is not reached**: its condition, the tag at `960(%rsp)` not `0`, fails. -/
theorem panic_conds [Kraken.Labels] {env : Env} (h0 : env.load 0 968 8 = 0) :
    ¬ CondsOk env [(SBool.not (SBool.cmp .eq .W64 (.load 0 968 8) (.lit 0)), true)] := by
  simp [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, h0]

/-- **`slice_index_fail`'s leaf (7038) is not reached**: its condition, the lane `4 c` (ghost 23 shifted) not
below `22`, fails. -/
theorem lane_conds [Kraken.Labels] {env : Env}
    (h : ((Sym.var 23).eval env <<< 2).ult (BitVec.ofNat 64 22) = true) :
    ¬ CondsOk env [(SBool.not (SBool.cmp .ult .W64 (.bin .shl .W64 (.var 23) (.lit 2)) (.lit 22)), true)] := by
  simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64] at h ⊢
  simp only [shiftCount_lit .W64 2 (by decide)]
  simp [h]

end

end ProverAsm.Commit.X64.Ood
