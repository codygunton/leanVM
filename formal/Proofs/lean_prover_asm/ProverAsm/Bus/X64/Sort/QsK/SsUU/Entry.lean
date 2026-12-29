module

public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Facts
public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Walks
public import ProverAsm.Bus.X64.Sort.Qs.Tails
public import ProverAsm.Bus.X64.Sort.QsK.SsTop

/-!
# `quicksort<(usize, usize)>`'s small sort: from `ss`

`ss_step`: below `2` elements the return, the slice sorted as it is; below `8`, `s2`, the frame seen as its top
(`Qs.AtQ.shrink`) and the scratch's `[0]` and `[h]` born; from `16`, the first `sort8_stable` call; from `8`, the
inlined `sort4_stable`s at `357`.
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs ProverAsm.Bus.X64.Sort.SmallP
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open ProverX64V3Clmul.Std.UsizeUsizeLt6

set_option Elab.async false

@[expose] public section

/-! ## Addresses -/

/-- RSP, from the frame's top: `16` below the scratch. -/
theorem rsp_eq (m0 : MachineData) :
    rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofInt 64 (-792) + BitVec.ofNat 64 16 = sp m0 := by
  rw [← sp_eq, BitVec.add_assoc]
  congr 1

section
variable [Kraken.Labels] {E : Env}

/-- `16 x`. -/
theorem ev_sh4 {x : Sym} {h : Nat} (hx : x.eval E = BitVec.ofNat 64 h) (hh : h < 2 ^ 60) :
    (sh4 x).eval E = BitVec.ofNat 64 (16 * h) :=
  ev_shl4 hx hh

end

/-! ## The return -/

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}
  {g : Nat → BitVec 64} {st : MachineState}

/-- At `ss`, unpacked. -/
theorem pss_elim (hpre : Pre LexLe rt S L σ xs m0) {d : MachineData} (h : PSs LexLe rt S σ xs m0 g d) :
    ∃ σc pre cur, d.df = false ∧ cur.length < 33 ∧ RtNow 16 rt S σ xs m0 σc d ∧
      EAt d (reg m0 .rdi) pre ∧ EAt d (vC m0 pre) cur ∧ (pre ++ cur).Perm xs ∧ Model.Sort.Done LexLe pre cur ∧
      g 20 = vC m0 pre ∧ g 21 = BitVec.ofNat 64 cur.length := by
  obtain ⟨hdf, h33, σc, pre, cur, hrt, hv, hp, hd, h20, h21⟩ := h
  have hlb := len_bound hpre
  have hl : pre.length + cur.length = xs.length := by simpa using hp.length_eq
  have h33' : cur.length < 33 := by
    rw [h21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h33
    exact h33
  obtain ⟨h1, h2⟩ := ElemsAt.append.mp hv
  exact ⟨σc, pre, cur, hdf, h33', hrt, h1, by simpa [vC, off] using h2, hp, hd, h20, h21⟩

end

end

end ProverAsm.Bus.X64.Sort.QsK.SsUU
