module

public import ProverAsm.Layout.TableFill.Keccak.Steps
public import ProverAsm.Layout.TableFill.Keccak.Site
public import ProverAsm.Layout.TableFill.HeadWords

/-!
# `KeccakTable::fill`: the facts at `__tls_get_addr`'s return

At `cT` (105) the frame holds the job's environment (`envWords`), the height twice and the rows' count (`wordsK`), the
windows' array at `80` (`ArrAt`) and
the padding block at `37344` (`PadAt`), and `filled` is set. `yOf`: the environment, in the frame from `fb`.
`fillHead`: `AtHead` from `cT`'s words,
`AfterTls` and `KX`.
-/

namespace ProverAsm.Layout.TableFill.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Tables (TableKind runRows)

@[expose] public section

/-- **The job's environment in `KECCAK`'s frame** from `fb`: its five words at `2272`, the height's word at `40`, the
padding block at `37344`, the rows' count's word at `56`, the closure at `64` and the height's copy it points to at
`48`, the windows' array at `80`; the trace `ta`. -/
def yOf [Kraken.Labels] (c : Call) (ta : BitVec 64) : FillEnv :=
  ⟨fb O c + BitVec.ofNat 64 2272, fb O c + BitVec.ofNat 64 40, fb O c + BitVec.ofNat 64 37344,
    fb O c + BitVec.ofNat 64 56, fb O c + BitVec.ofNat 64 64, fb O c + BitVec.ofNat 64 80, c.ctx, ta,
    fb O c + BitVec.ofNat 64 48, 0⟩

end

public section

section
variable [Host] {k : Nat} {c : Call} (he : Entry c) (hk : c.kind = .keccak) (hS : O.fsz ≤ c.S)
include he hk hS

/-- **`AtHead` at `cT`**, from `cT`'s words and the facts there. -/
theorem fillHead {Sr : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) cT (fun g d => AfterTls c Sr 63 g d ∧ KX c g d) g st
        (rtRel c.σ.own)) :
    ∃ y σc, AtHead fn k c (rspOf c.m0 - BitVec.ofNat 64 fn.fsz + 8#64) y σc st := by
  obtain ⟨hT, ⟨h60, h61⟩, h64, hArr, hPad⟩ := hA.p
  obtain ⟨ta, hta, -⟩ := he.ctxAt.2.1
  have hsh : HeadShape O cT := shapeH fun q hq => by simp at hq; exact hq
  obtain ⟨σc, N⟩ := now_of_tls he hS hsh hA hT
  obtain ⟨-, -, -, -, -, hdf, -, h63⟩ := hT
  have hh : c.a.height < 2 ^ 64 := he.ctxAt.2.2.2.2.2.2.1
  have hn := n_eq hk
  have hdata : off (fb O c + BitVec.ofNat 64 2272) = fun x => fb O c + BitVec.ofNat 64 (2272 + x) := by
    funext x; exact addr_add _ _ _
  have hreg : ∀ r v, cT.S.reg r = some v → st.data.regs.get64 r = v.eval (cT.envAt k g st.data) := hA.m.regs
  refine ⟨yOf c ta, σc, {
    pc := hA.pc
    rsp := ?_
    rax := (hreg .rax (.var 63) rfl).trans h63
    df := hdf
    tasks := (hreg .r15 (.var 64) rfl).trans h64
    height := (hreg .r13 (.var 60) rfl).trans h60
    envR := fun r hr => ?_
    lt := hh
    now := N
    it := it_of_tls he hS hsh hA
    env := ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, (fb_add O c 2264).symm, rfl, ?_, ?_⟩
    filled := ?_
    saved := topSaved_of rfl hA rfl (by decide) fun w hw => List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _
      (List.mem_append_left _ hw))) }⟩
  · rw [rspOf, hreg .rsp (.ptr 0 8) rfl]
    show (cT.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [b_base0 hsh.rs hA]
    rfl
  · obtain rfl := List.mem_singleton.1 hr
    refine ((hreg .r12 (.ptr 0 2272) rfl).trans ?_).trans (fb_add O c 2264).symm
    show (cT.envAt k g st.data).base 0 + BitVec.ofInt 64 2272 = _
    rw [b_base0 hsh.rs hA]
    rfl
  -- the environment
  · exact b_ptr hsh.rs hA (o := 2272) (x := 40) (z := 40) (by decide) rfl
  · show WordAt _ (off (fb O c + BitVec.ofNat 64 2272) 8) 8 _
    rw [hdata]; exact b_ptr hsh.rs hA (z := 37344) (by decide) rfl
  · show WordAt _ (off (fb O c + BitVec.ofNat 64 2272) 16) 8 _
    rw [hdata]; exact b_ptr hsh.rs hA (z := 56) (by decide) rfl
  · show WordAt _ (off (fb O c + BitVec.ofNat 64 2272) 24) 8 _
    rw [hdata]; exact b_ptr hsh.rs hA (z := 64) (by decide) rfl
  · show WordAt _ (off (fb O c + BitVec.ofNat 64 2272) 32) 8 _
    rw [hdata]; exact b_ptr hsh.rs hA (z := 80) (by decide) rfl
  · have h := b_var hsh.rs hA (o := 40) (j := 60) (by decide)
    rwa [h60, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh] at h
  · have h := b_var hsh.rs hA (o := 56) (j := 61) (by decide)
    have hr : fillRows c.kind c.a.trace = c.a.trace.keccak.size := by rw [hk]; rfl
    rw [h61, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := he.rowsLe; rw [hr] at this; omega)] at h
    rw [hr]; exact h
  · refine usizeAt_agree hta fun i hi => ?_
    have hm := usize_mapped hta i hi
    show st.data.dmem.get? (off c.ctx 24 + _) = c.m0.dmem.get? (off c.ctx 24 + _)
    rw [show off c.ctx 24 + BitVec.ofNat 64 i = off c.ctx (24 + i) from addr_add _ _ _] at hm ⊢
    exact reads_eq he hS hA hsh.rs hsh.al hsh.dirty (he.ctxReads _ (by omega)) hm
  · rw [hk]
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · have h := b_usizeR hA (r := 0) (o := 64) (v := .ptr 1 0) (by decide)
      rw [b_base0 hsh.rs hA, show (Sym.ptr 1 0).eval (cT.envAt k g st.data) = (cT.envAt k g st.data).base 1 +
        BitVec.ofInt 64 0 from rfl, rsH_base (B := cT) rfl g st.data (r := 1) (j := 4) (n := 96) rfl,
        show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, show g 4 = c.ctx from hA.fixed.regs .rsi] at h
      exact wordAt_usize h le_rfl (BitVec.isLt _)
    · show WordAt _ (off (fb O c + BitVec.ofNat 64 64) 8) 8 _
      rw [show off (fb O c + BitVec.ofNat 64 64) 8 = fb O c + BitVec.ofNat 64 72 from addr_add _ _ _]
      exact b_ptr hsh.rs hA (o := 72) (x := 48) (z := 48) (by decide) rfl
    · show st.data.dmem.get? (off (fb O c + BitVec.ofNat 64 48) i) =
        st.data.dmem.get? (off (fb O c + BitVec.ofNat 64 40) i)
      rw [off, off, addr_add, addr_add, ← b_base0 hsh.rs hA st.data]
      exact (hA.m.known ⟨0, 48, 8, .var 60⟩ (by decide) i hi).trans
        (hA.m.known ⟨0, 40, 8, .var 60⟩ (by decide) i hi).symm
  · intro cc hc
    have hc' : cc < 137 := by rw [hk] at hc; exact hc
    have hnw : NoWrap (off (fb O c + BitVec.ofNat 64 37344) (8 * runRows * cc)) (8 * runRows) := by
      rw [show off (fb O c + BitVec.ofNat 64 37344) (8 * runRows * cc) =
        fb O c + BitVec.ofNat 64 (37344 + 256 * cc) by rw [off, addr_add]; simp only [runRows]]
      exact frame_nw' he hS (by simp only [runRows]; have : O.fsz = 72464 := rfl; omega)
    change KsAt st.data.dmem (off (fb O c + BitVec.ofNat 64 37344) (8 * runRows * cc)) _
    refine (ProverAsm.Layout.FillJob.Block.ksAt_iff (by simpa using hnw)).mpr fun i hi u hu => ?_
    simp only [List.length_replicate] at hi
    have hi' : i < 32 := by simpa only [runRows] using hi
    rw [List.getElem_replicate, off, addr_add, addr_add,
      show 37344 + (8 * runRows * cc + (8 * i + u)) = 37344 + 256 * cc + 8 * i + u by simp only [runRows]; omega]
    exact hPad cc hc' i hi' u hu
  · intro i hi
    have hi' : i < 137 := by rw [he.winLen, hn] at hi; exact hi
    obtain ⟨ht, ha⟩ := hArr i hi'
    have hwin : c.win i = c.a.windows[i] := by simp [Call.win, hi]
    rw [hwin] at ht ha
    refine ⟨?_, fun hne => ?_⟩
    · show WordAt _ (off (fb O c + BitVec.ofNat 64 80) (16 * i)) 1 _
      rw [off, addr_add]
      split_ifs at ht ⊢ <;> exact wordAt_usize ht (by decide) (by decide)
    · show UsizeAt _ (off (fb O c + BitVec.ofNat 64 80) (16 * i + 8)) _
      rw [off, addr_add, ← Nat.add_assoc]
      exact (ha hne).1
  -- the frame's bytes
  · intro p ⟨r, hr, hin⟩ hnc
    rw [hk] at hr
    simp only [fillEnvRegions, fillClosureRegions, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact env_frame he hS (C := fn.toSiteC) rfl (x := 2272) (by decide) (by decide) (by dsimp only; decide) hin
    · exact env_frame he hS (C := fn.toSiteC) rfl (x := 40) (by decide) (by decide) (by dsimp only; decide) hin
    · exact env_frame he hS (C := fn.toSiteC) rfl (x := 37344) (by decide) (by decide) (by dsimp only; decide) hin
    · exact env_frame he hS (C := fn.toSiteC) rfl (x := 56) (by decide) (by decide) (by dsimp only; decide) hin
    · exact env_frame he hS (C := fn.toSiteC) rfl (x := 80) (by decide) (by decide) (by dsimp only; decide) hin
    · exact absurd hin hnc
    · exact env_frame he hS (C := fn.toSiteC) rfl (x := 64) (by decide) (by decide) (by dsimp only; decide) hin
    · exact env_frame he hS (C := fn.toSiteC) rfl (x := 48) (by decide) (by decide) (by dsimp only; decide) hin
  · intro r hr
    rw [hk] at hr
    simp only [fillEnvRegions, fillClosureRegions, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact frame_nw' he hS (by dsimp only; decide)
    · exact frame_nw' he hS (by dsimp only; decide)
    · exact frame_nw' he hS (by dsimp only; decide)
    · exact frame_nw' he hS (by dsimp only; decide)
    · exact frame_nw' he hS (by dsimp only; decide)
    · exact he.ctxNw
    · exact frame_nw' he hS (by dsimp only; decide)
    · exact frame_nw' he hS (by dsimp only; decide)
  · have h := b_usizeR hA (r := 10) (o := 0) (v := .lit 137) (by decide)
    rw [base10 hA rfl rfl st.data, show (off c.ctx 96 + BitVec.ofNat 64 0) = off c.ctx 96 from BitVec.add_zero _] at h
    rw [hn]; exact h

end

#guard_axioms fillHead

end

end ProverAsm.Layout.TableFill.Keccak
