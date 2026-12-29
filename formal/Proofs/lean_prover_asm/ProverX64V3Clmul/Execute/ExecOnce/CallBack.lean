module

public import ProverX64V3Clmul.Execute.ExecOnce.Call1229
public import ProverX64V3Clmul.Execute.ExecOnce.CallState
public import ProverX64V3Clmul.Execute.ExecOnce.RunEnd.Frees
import all ProverX64V3Clmul.Execute.ExecOnce.Walks8
import ProverAsm.Heavy

/-!
# What the interpreter's call leaves behind (x86-64)

The walk of `execute_once` past the call of `segments::run` or `walk::<Mem>` needs the walk's state before the call (`RunEnd.run_post_ok`). The callee's precondition does not say it.

- `CallBack`: that state, at either call;
- `planBlk_of`: the plan's blocks as the drops name them, from the ghosts.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)

@[expose] public section

/-- **The walk's state behind the interpreter's call** `d`, with `seg` the call of `segments::run` (from 1216), else that of `walk::<Mem>` (from 1241); the runtime at `σ'`,
the callee's blocks `bl`:

- the state `st` at the cut before the call, its ghosts `g`, and the leaf of the walk from it to the call;
- the function's blocks: the objects' `F`, which the callee gets with the `Vec`'s buffer, and the plan's, which the function drops after. -/
def CallBack [Host] (k : Nat) (c : Call) (hk : VecHdr) (seg : Bool) (σ' : RtState) (bl : List Region) (d : MachineData) : Prop :=
  ∃ (g : Nat → BitVec 64) (P : (Nat → BitVec 64) → MachineData → Prop) (st : MachineState) (B0 F rest : List Region) (n1 n2 n3 : Nat),
    AtD k c (fun _ ↦ False) (if seg then c1216 else c1241) P g st ∧
    Match ((if seg then c1216 else c1241).envAt k g st.data) (if seg then wv1216.S2 else wv1241.S0) d ∧ SegIn c st.data d ∧
    c.fr.RtNow σ' B0 d ∧ CallBlks c B0 F (hk.block lanesBytes) ∧ bl = F ++ hk.block lanesBytes ∧ B0.Perm (F ++ rest) ∧ B0.Nodup ∧
    rest.Perm (planBlk g n1 n2 n3 [])

end

public section

/-- **The plan's blocks in the drops' order.** `h31`, `h35`, `h69`: the capacities of the index table, the lists and the hints' stream numbers. -/
theorem planBlk_of {g : Nat → BitVec 64} {nc L K : Nat} {lp hp : BitVec 64} (h31 : g 31 = BitVec.ofNat 64 nc) (hn : 0 < nc) (hn' : nc < 2 ^ 64) (h34 : g 34 = lp)
    (h35 : g 35 = BitVec.ofNat 64 L) (hL : L < 2 ^ 64) (h69 : g 69 = BitVec.ofNat 64 K) (hK : K < 2 ^ 64) (h70 : g 70 = hp) :
    (hsBlk K hp ++ (lsBlk L lp ++ [(g 32, 4 * nc)])).Perm (planBlk g (4 * nc) (32 * L) (4 * K) []) := by
  have cap : ∀ {v : Nat} {b : Region}, v < 2 ^ 64 → capBlock (BitVec.ofNat 64 v) b = if v = 0 then [] else [b] := fun {v b} hv ↦ by
    unfold capBlock
    by_cases h : v = 0
    · rw [ite_eq_left h, ite_eq_left (by rw [h]; rfl)]
    · rw [ite_eq_right h, ite_eq_right fun e ↦ h (by
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at this
        exact this)]
  unfold planBlk hsBlk lsBlk
  rw [h31, h35, h69, h34, h70, cap hn', cap hL, cap hK, ite_eq_right (Nat.pos_iff_ne_zero.mp hn), List.append_nil, ← Multiset.coe_eq_coe]
  simp only [← Multiset.coe_add]
  abel

#guard_axioms planBlk_of

end

end ProverX64V3Clmul.Execute.ExecOnce
