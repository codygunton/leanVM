module

public import ProverAsm.Bus.X64.LayoutTables.DropForm.Top

/-!
# `drop_glue::<Form>`: after `dying_next`

A null result ends the loop: every block of the tree is freed and the function returns
(`back_ret`). Otherwise the result's node holds entry `k`'s key at its index, a region born from
the node's block (`back_step`).
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutTables.DropForm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.DyingNext (InBlocks RtI Keep Mem Front IterAt HandleAt Hn count kvAt
  restBlocks inRange_off inRange_nat mem_foldl_erase nodup_of_apart)
open ProverAsm.Model.Layout.Verifier (FormRs)
open ProverX64V3Clmul.Verifier.LayoutFormForm

set_option Elab.async false

/-! ## The key's address -/

theorem keyBase_eval [Kraken.Labels] (env : Env) :
    keyBase.eval env = env.vars 20 + (env.vars 22 + env.vars 22 * 2) * 8 := by
  simp only [keyBase, eval_mkAdd64, eval_mkBin, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rfl

theorem capAt_eval [Kraken.Labels] (env : Env) : capAt.eval env = keyBase.eval env + 8 := by
  simp only [capAt, eval_mkAdd64, Sym.eval]
  rfl

theorem ptrAt_eval [Kraken.Labels] (env : Env) : ptrAt.eval env = capAt.eval env + 8 := by
  simp only [ptrAt, capAt, eval_mkAdd64, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm (BitVec.ofNat 64 8) (keyBase.eval env)]
  rfl

/-- The key at index `i` of the node at `a`: `8 + 24 · i` bytes in. -/
theorem key_addr (a : BitVec 64) (i : Nat) :
    a + (BitVec.ofNat 64 i + BitVec.ofNat 64 i * 2) * 8 + 8 = off a (8 + 24 * i) := by
  rw [off, BitVec.add_assoc]
  congr 1
  rw [show (2 : BitVec 64) = BitVec.ofNat 64 2 from rfl, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1
  omega

/-! ## The end -/

/-- The live blocks less those freed, the freed ones distinct and live: a permutation. -/
theorem live_perm : ∀ {F L : List (BitVec 64 × Nat)}, F.Nodup → (∀ f ∈ F, f ∈ L) →
    L.Perm (F ++ F.foldl List.erase L)
  | [], _, _, _ => by simp
  | f :: F, L, hnd, hin => by
    rw [List.nodup_cons] at hnd
    have hf := hin f List.mem_cons_self
    have ih := live_perm (L := L.erase f) hnd.2 fun x hx => by
      have hxf : x ≠ f := fun he => hnd.1 (he ▸ hx)
      exact (List.mem_erase_of_ne hxf).mpr (hin x (List.mem_cons_of_mem _ hx))
    rw [List.foldl_cons, List.cons_append]
    exact (List.perm_cons_erase hf).trans (List.Perm.cons f ih)

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {t : Option Node} {h : Nat}
  {m0 : MachineData}

/-- The memory with every block of the tree freed: `drop_glue::<Form>`'s postcondition. -/
theorem post_of (C : Ctx rt S σ0 (formBlocks t) m0) {F : List (BitVec 64 × Nat)} {d : MachineData}
    (hM : Mem rt σ0 m0 (formBlocks t) F d) (hperm : F.Perm (formBlocks t)) (hsv : Saved m0 d)
    (hso : SameOutside m0.dmem d.dmem fun a => scratch m0 S a ∨ Out σ0 S m0 (formBlocks t) a ∨
      Unm m0 a) :
    DropFormPost rt S σ0 t m0 d := by
  obtain ⟨hdf, ⟨σ, ⟨hinv, hla, hgot⟩, hown, hlive⟩, -⟩ := hM
  have hT := C.T; have hS := C.S128
  have hnd := nodup_of_apart C.pw (formBlocks_pos t)
  refine ⟨σ, ⟨hsv, hinv, hla, hso.mono fun a ha => ?_, fun a ha => ?_, hgot⟩, ?_, hdf⟩
  · rcases ha with ha | (ha | ha | ⟨b, hb, hin⟩) | ha
    · exact .inr (.inl ha)
    · exact .inl ha
    · refine .inr (.inl ?_)
      unfold scratch
      rw [inRange_iff (by rw [C.stk]; omega), C.stk] at ha ⊢
      omega
    · exact .inr (.inr (.inl ⟨b, hb, hin⟩))
    · exact .inr (.inr (.inr ha))
  · rcases hown a ha with h' | h' | ⟨b, hb, hin⟩
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr ⟨b, hperm.subset hb, hin⟩)
  · rw [hlive]
    exact (live_perm (hperm.nodup_iff.mpr hnd) fun f hf => (C.blk f (hperm.subset hf)).1).trans
      (List.Perm.append_right _ hperm)

end

end ProverAsm.Bus.X64.LayoutTables.DropForm

end
