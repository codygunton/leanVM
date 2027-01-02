module

public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Ss
public import ProverAsm.Bus.X64.Sort.QsK.SsCall

/-!
# `quicksort<(usize, usize)>`'s small sort: around the `sort8_stable` calls

The calls themselves are `Ss.call8`'s. Here: the scratch from the frame's base (`sp_base`), the arguments as the code
computes them (`arg_hS`, `arg_sp`, `arg_sp8`), and a run sorted lexicographically as by the key (`sorted_key`).
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs

set_option Elab.async false

@[expose] public section

/-- The scratch, from the frame's base. -/
theorem sp_base (m0 : MachineData) : rspOf m0 - BitVec.ofNat 64 uu.F + BitVec.ofInt 64 24 = sp m0 := by
  rw [sp, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  congr 1

/-- A pair's words are words. -/
theorem eat_snd {d : MachineData} {v : BitVec 64} {L : List T} (h : EAt d v L) : ∀ x ∈ L, x.2 < 2 ^ 64 := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact (h i hi).2.1

/-- Sorted lexicographically, sorted by `keyUU`. -/
theorem sorted_key {d : MachineData} {v : BitVec 64} {L : List T} (h : EAt d v L) (hs : L.Pairwise LexLe) :
    L.Pairwise fun x y => keyUU x ≤ keyUU y :=
  List.Pairwise.imp_of_mem (fun hx hy hl => (lexLe_key (eat_snd h _ hx) (eat_snd h _ hy)).mp hl) hs

/-- `16 h` past `v`, as the code computes it. -/
theorem arg_hS [Kraken.Labels] {E : Env} {n : Nat} (h21 : E.vars 21 = BitVec.ofNat 64 n) (hn : n < 2 ^ 59) :
    (sh4 hS).eval E = BitVec.ofNat 64 (16 * (n / 2)) :=
  ev_sh4 (ev_hS h21 (by omega)) (by omega)

/-- The scratch's `[j]`, from the frame's base. -/
theorem arg_sp (b x : BitVec 64) : BitVec.ofNat 64 16 + (b + BitVec.ofInt 64 8 + x) = b + BitVec.ofInt 64 24 + x := by
  rw [show BitVec.ofInt 64 24 = BitVec.ofInt 64 8 + BitVec.ofNat 64 16 by decide]
  ac_rfl

/-- The scratch's `[n + 8]`, from the frame's base. -/
theorem arg_sp8 (b : BitVec 64) (n : Nat) :
    BitVec.ofNat 64 144 + (b + BitVec.ofInt 64 8 + BitVec.ofNat 64 (16 * n)) =
      b + BitVec.ofInt 64 24 + BitVec.ofNat 64 (16 * (n + 8)) := by
  rw [Nat.mul_add, BitVec.ofNat_add, show BitVec.ofInt 64 24 = BitVec.ofInt 64 8 + BitVec.ofNat 64 16 by decide,
    show BitVec.ofNat 64 144 = BitVec.ofNat 64 16 + BitVec.ofNat 64 (16 * 8) by decide]
  ac_rfl

end

end ProverAsm.Bus.X64.Sort.QsK.SsUU
