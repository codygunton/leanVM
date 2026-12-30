module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepFL

/-!
# A level of the climb: a full parent's split, in memory

`fl_fx`: from `FL pi` (the new node `N`'s children as regions) to `FX pi`: the walk reparents
`N`'s children, and picks the half `X` that takes the middle entry of the level below (`P`'s left
half, or `N`). There the nodes are the split's (`splitCfg`), all in memory, and the insert into
`X` starts (`QI`, the identity map); the split's middle entry (ghosts `97` to `100`) out of the
nodes.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew.Coll (AgreeBlks)

set_option Elab.async false

@[expose] public section

/-- The half's base ghost: the new node's `96`, the parent's `89`. -/
def xbOf (pi : Nat) : Nat := if sgt pi then 96 else 89

/-- **The split's facts along the half's insert**: the level's ghosts, the left half `PL` (`89`)
and the new node `NN` (`96`) among the nodes, at `X`'s height, `X` one of them; `N` not the
root. -/
def EF (c91 c92 c95 c96 c97 c98 c99 c100 : BitVec 64) (h H : Nat) (ns : List FNode) (X : FNode)
    (g : Nat → BitVec 64) : Prop :=
  g 95 = c95 ∧ g 96 = c96 ∧ g 97 = c97 ∧ g 98 = c98 ∧ g 99 = c99 ∧ g 100 = c100 ∧
    (∃ PL ∈ ns, PL.a = g 89 ∧ PL.h = X.h) ∧ (∃ NN ∈ ns, NN.a = g 96 ∧ NN.p = 0 ∧ NN.h = X.h) ∧
    (X.a = g 89 ∨ X.a = g 96) ∧ g 96 ≠ g 69 ∧ g 89 ≠ g 96 ∧
    (g 90).toNat = h ∧ (g 70).toNat = H ∧ X.h = h + 1 ∧ g 91 = c91 ∧ g 92 = c92

/-- The split's middle entry's `Vec` bounds (`MidOk`'s). -/
def MidV (cj w : Nat) (c97 c99 : BitVec 64) : Prop :=
  c99.toNat ≤ c97.toNat ∧ c97.toNat < 2 ^ 63 ∧ c99.toNat ≤ w - 1 - loW cj ∧ c97.toNat ≤ 2 ^ 15

/-- The blocks beside the nodes along the half's insert. -/
def exF (c91 c92 c97 c98 : BitVec 64) : List HeapBlock :=
  vecBlock 2 c91.toNat c92.toNat ++ vecBlock 2 c97.toNat c98.toNat

theorem sidx_le (pi : Nat) (h : pi < 12) : sidx pi ≤ sxlen pi ∧ sxlen pi < 11 := by
  revert pi; decide

theorem sxlen_eq (pi : Nat) : sxlen pi = if sgt pi then 10 - smid pi else smid pi := rfl

/-- The half chosen by the cmov's `RAX` low byte `1`: the new node. -/
theorem replaceLow8 (x : BitVec 64) (b : BitVec 8) : (x.replaceLow b).setWidth 8 = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e : ∀ n (y : BitVec n) (z : BitVec 8), y.append z = y ++ z := fun _ _ _ => rfl
  simp only [BitVec.getLsbD_setWidth, BitVec.replaceLow, BitVec.drop, e, BitVec.getLsbD_append,
    hi, show i < 64 by omega, decide_true, Bool.true_and, ↓reduceIte]

theorem sideIte_eval [Kraken.Labels] (env : Env) : sideIte.eval env = (Sym.ptr 13 0).eval env := by
  have hx : low .W8 (sideX.eval env) = 1#8 := by
    show ((((env.vars 125).replaceLow ((BitVec.ofNat 64 1).setWidth 8)).setWidth 32).setWidth 64).setWidth 8 = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_setWidth_of_le _ (by decide),
      replaceLow8]
    rfl
  have hc : (SBool.cmp .eq .W8 (.bin .and .W8 sideX sideX) (.lit 0)).eval env = false := by
    show (low .W8 (ext .W8 (low .W8 (sideX.eval env) &&& low .W8 (sideX.eval env))) ==
      low .W8 (BitVec.ofNat 64 0)) = false
    rw [hx]
    decide
  show (if (SBool.cmp .eq .W8 (.bin .and .W8 sideX sideX) (.lit 0)).eval env then _ else _) = _
  rw [hc]
  rfl

section
variable {ns : List FNode} {root : BitVec 64} {H : Nat} {D : BitVec 64 → Prop} {P : FNode}
  {m : Nat} {N : BitVec 64}

/-- **The split keeps the entries' `Vec`s' bounds.** -/
theorem vecsOk_splitCfg {L : Nat} (hl : LinksD ns root H D) (hP : P ∈ ns) (hv : VecsOk ns L) :
    VecsOk (splitCfg ns P m N) L := by
  intro c hc x hx
  rcases List.mem_cons.mp hc with rfl | hc
  · exact hv P hP x (List.mem_of_mem_drop hx)
  · obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hc
    by_cases h : c.a = P.a
    · obtain rfl := hl.eq_of_a hc' hP h
      rw [splitUpd_P] at hx
      exact hv c hc' x (List.mem_of_mem_take hx)
    · rw [(splitUpd_keep h).2.2] at hx
      exact hv c hc' x hx

/-- The split's blocks with the level's: the middle entry's `Vec` out, `N` in. -/
theorem perm_split (hl : LinksD ns root H D) (hP : P ∈ ns) (hh : 0 < P.h) (hm : m < P.vals.length)
    (v : List HeapBlock) :
    (flatBlocks ns ++ (v ++ [(N, 464)])).Perm
      (flatBlocks (splitCfg ns P m N) ++ (v ++ vecBlock 2 P.vals[m].2.1 P.vals[m].2.2.1)) := by
  have h := flatBlocks_splitCfg (N := N) hl hP hh hm
  rw [List.perm_iff_count] at h ⊢
  intro b
  have := h b
  simp only [List.count_append, List.count_cons, List.count_nil] at this ⊢
  omega

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
