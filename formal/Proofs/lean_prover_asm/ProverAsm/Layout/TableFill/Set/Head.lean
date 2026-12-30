module

public import ProverAsm.Layout.TableFill.Set.Steps
public import ProverAsm.Layout.TableFill.Set.Site
public import ProverAsm.Layout.TableFill.HeadWords

/-!
# `SetTable::fill`: the facts at `__tls_get_addr`'s return

At `cT` (266) the frame holds the job's environment (`envWords`, `arrayWords`, `padWords`) and `filled` is set. `yOf`:
the environment, in the frame
from `fb`. `fillHead`: `AtHead` from `cT`'s words and `TP`.
-/

namespace ProverAsm.Layout.TableFill.Set

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Tables (TableKind runRows)

@[expose] public section

/-- **The job's environment in `SET`'s frame** from `fb`: its five words at `48`, the height's word at `24`, the
padding block at `256`, the rows' count's word at `104`, the closure at `240` and its slot at `96`, the windows' array
at `112`; the trace `ta`. -/
def yOf [Kraken.Labels] (c : Call) (ta : BitVec 64) : FillEnv :=
  ⟨fb O c + BitVec.ofNat 64 48, fb O c + BitVec.ofNat 64 24, fb O c + BitVec.ofNat 64 256,
    fb O c + BitVec.ofNat 64 104, fb O c + BitVec.ofNat 64 240, fb O c + BitVec.ofNat 64 112, c.ctx, ta,
    fb O c + BitVec.ofNat 64 96, 0⟩

end

public section

/-! ## `cT`'s words -/

theorem memW {w : Write} (h : w ∈ wordsW) : w ∈ cT.words :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))
theorem memE {w : Write} (h : w ∈ envWords) : w ∈ cT.words :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
theorem memA {w : Write} (h : w ∈ arrayWords) : w ∈ cT.words :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
theorem memP {w : Write} (h : w ∈ padWords) : w ∈ cT.words :=
  List.mem_append_left _ (List.mem_append_right _ h)

section
variable [Host] {k : Nat} {c : Call} (he : Entry c) (hk : c.kind = .set) (hS : O.fsz ≤ c.S)
include he hk hS

/-- **`AtHead` at `cT`**, from `cT`'s words and `TP`. -/
theorem fillHead {Sr : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) cT (TP c Sr) g st (rtRel c.σ.own)) :
    ∃ y σc, AtHead fn k c (rspOf c.m0 - BitVec.ofNat 64 fn.fsz + 8#64) y σc st := by
  obtain ⟨hT, hW, ⟨h61, ta, hta, h62⟩, hpad, h64⟩ := hA.p
  have hsh : HeadShape O cT := ⟨rfl, rfl, rfl, fun q hq => by
    simp only [cT, List.mem_cons, List.not_mem_nil, or_false] at hq; exact hq⟩
  obtain ⟨σc, N⟩ := now_of_tls he hS hsh hA hT
  obtain ⟨-, -, -, -, -, hdf, -, h63⟩ := hT
  have h60 : g 60 = BitVec.ofNat 64 c.a.height := hW.1
  have hh : c.a.height < 2 ^ 64 := he.ctxAt.2.2.2.2.2.2.1
  have hlen : c.a.windows.length = 8 := he.winLen.trans (n_eq hk)
  have hdata : off (fb O c + BitVec.ofNat 64 48) = fun x => fb O c + BitVec.ofNat 64 (48 + x) := by
    funext x; exact addr_add _ _ _
  have hrg : ∀ r v, cT.S.reg r = some v → st.data.regs.get64 r = v.eval (cT.envAt k g st.data) := hA.m.regs
  refine ⟨yOf c ta, σc, {
    pc := hA.pc
    rsp := ?_
    rax := (hrg .rax (.var 63) rfl).trans h63
    df := hdf
    tasks := (hrg .r15 (.var 64) rfl).trans h64
    height := (hrg .r14 (.var 60) rfl).trans h60
    envR := fun r hr => absurd hr List.not_mem_nil
    lt := hh
    now := N
    it := it_of_tls he hS hsh hA
    env := ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, (fb_add O c 40).symm, rfl, ?_, ?_⟩
    filled := ?_
    saved := topSaved_of rfl hA rfl (by decide) fun w hw => memW (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ hw))) }⟩
  · rw [rspOf, hrg .rsp (.ptr 0 8) rfl]
    show (cT.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [b_base0 (B := cT) rfl hA]
    rfl
  -- the environment
  · exact b_ptr rfl hA (o := 48) (x := 24) (z := 24) (memE (by decide)) rfl
  · show WordAt _ (off (fb O c + BitVec.ofNat 64 48) 8) 8 _
    rw [hdata]; exact b_ptr rfl hA (z := 256) (memE (by decide)) rfl
  · show WordAt _ (off (fb O c + BitVec.ofNat 64 48) 16) 8 _
    rw [hdata]; exact b_ptr rfl hA (z := 104) (memE (by decide)) rfl
  · show WordAt _ (off (fb O c + BitVec.ofNat 64 48) 24) 8 _
    rw [hdata]; exact b_ptr rfl hA (z := 240) (memE (by decide)) rfl
  · show WordAt _ (off (fb O c + BitVec.ofNat 64 48) 32) 8 _
    rw [hdata]; exact b_ptr rfl hA (z := 112) (memE (by decide)) rfl
  · have h := b_var rfl hA (o := 24) (j := 60) (memW (by decide))
    rwa [h60, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh] at h
  · have h := b_var rfl hA (o := 104) (j := 61) (memW (by decide))
    have hr : fillRows c.kind c.a.trace = c.a.trace.set.size := by rw [hk]; rfl
    rw [h61, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := he.rowsLe; rw [hr] at this; omega)] at h
    rw [hr]; exact h
  · refine usizeAt_agree hta fun i hi => ?_
    have hm := usize_mapped hta i hi
    show st.data.dmem.get? (off c.ctx 24 + _) = c.m0.dmem.get? (off c.ctx 24 + _)
    rw [show off c.ctx 24 + BitVec.ofNat 64 i = off c.ctx (24 + i) from addr_add _ _ _] at hm ⊢
    exact reads_eq he hS hA hsh.rs hsh.al hsh.dirty (he.ctxReads _ (by omega)) hm
  · rw [hk]
    refine ⟨b_ptr rfl hA (o := 240) (x := 96) (z := 96) (memW (by decide)) rfl, ?_, ?_⟩
    · have h := b_usizeR hA (r := 0) (o := 96) (v := .ptr 1 0) (memW (by decide))
      rw [b_base0 (B := cT) rfl hA, show (Sym.ptr 1 0).eval (cT.envAt k g st.data) = (cT.envAt k g st.data).base 1 +
        BitVec.ofInt 64 0 from rfl, rsH_base (B := cT) rfl g st.data (r := 1) (j := 4) (n := 96) rfl,
        show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, show g 4 = c.ctx from hA.fixed.regs .rsi] at h
      exact wordAt_usize h le_rfl (BitVec.isLt _)
    · have h := b_var rfl hA (o := 248) (j := 62) (memW (by decide))
      rw [h62, BitVec.add_comm (64#64) ta] at h
      show WordAt _ (off (fb O c + BitVec.ofNat 64 240) 8) 8 (off ta 64).toNat
      rw [show off (fb O c + BitVec.ofNat 64 240) 8 = fb O c + BitVec.ofNat 64 248 from addr_add _ _ _]
      exact wordAt_usize h le_rfl (BitVec.isLt _)
  · intro cc hc
    rw [hk] at hc ⊢
    change cc < 8 at hc
    have hnw : NoWrap (off (fb O c + BitVec.ofNat 64 256) (8 * runRows * cc)) (8 * runRows) := by
      rw [show off (fb O c + BitVec.ofNat 64 256) (8 * runRows * cc) = fb O c + BitVec.ofNat 64 (256 + 256 * cc)
        by rw [off, addr_add]; simp only [runRows]]
      exact frame_nw' he hS (by simp only [runRows]; have : O.fsz = 2352 := rfl; omega)
    change KsAt st.data.dmem (off (fb O c + BitVec.ofNat 64 256) (8 * runRows * cc)) _
    refine (ProverAsm.Layout.FillJob.Block.ksAt_iff (by simpa using hnw)).mpr fun i hi u hu => ?_
    simp only [List.length_replicate] at hi
    rw [List.getElem_replicate]
    have hw := b_var rfl hA (o := 256 + 256 * cc + 8 * i) (j := 80 + cc) (memP
      (List.mem_flatMap.mpr ⟨cc, List.mem_range.mpr hc, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩⟩))
    have hb := ProverAsm.Bus.X64.bytes_of_usizeAt hw u hu
    rw [hpad cc hc, BitVec.ofNat_toNat, BitVec.setWidth_eq, hk] at hb
    rw [← hb, off, addr_add, addr_add, addr_add]
    simp only [runRows]
    congr 3
    omega
  · intro i hi
    have hi8 : i < 8 := by omega
    obtain ⟨hD1, hD2⟩ := hW.2.1 i hi8
    have hwin : c.win i = c.a.windows[i] := by simp [Call.win, hi]
    have hD1' : g (30 + i) = if c.a.windows[i].2 = 0 then 0#64 else 1#64 := by rw [← hwin]; exact hD1
    have hD2' : c.a.windows[i].2 ≠ 0 → g (50 + i) = c.a.windows[i].1 := fun h => by
      rw [← hwin] at h ⊢; exact (hD2 h).1
    have ht := b_var rfl hA (o := 112 + 16 * i) (j := 30 + i) (memA
      (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi8, by simp⟩))
    rw [hD1'] at ht
    refine ⟨?_, fun hne => ?_⟩
    · show WordAt _ (off (fb O c + BitVec.ofNat 64 112) (16 * i)) 1 _
      rw [off, addr_add]
      split_ifs at ht ⊢ <;> exact wordAt_usize ht (by decide) (by decide)
    · have ha := b_var rfl hA (o := 120 + 16 * i) (j := 50 + i) (memA
        (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi8, by simp⟩))
      rw [hD2' hne] at ha
      show UsizeAt _ (off (fb O c + BitVec.ofNat 64 112) (16 * i + 8)) _
      rw [off, addr_add, show 112 + (16 * i + 8) = 120 + 16 * i by omega]
      exact ha
  -- the frame's bytes
  · intro p ⟨r, hr, hin⟩ hnc
    rw [hk] at hr
    simp only [fillEnvRegions, fillClosureRegions, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact env_frame he hS (C := fn.toSiteC) rfl (x := 48) (by decide) (by decide) (by dsimp only; decide) hin
    · exact env_frame he hS (C := fn.toSiteC) rfl (x := 24) (by decide) (by decide) (by dsimp only; decide) hin
    · exact env_frame he hS (C := fn.toSiteC) rfl (x := 256) (by decide) (by decide) (by dsimp only; decide) hin
    · exact env_frame he hS (C := fn.toSiteC) rfl (x := 104) (by decide) (by decide) (by dsimp only; decide) hin
    · exact env_frame he hS (C := fn.toSiteC) rfl (x := 112) (by decide) (by decide) (by dsimp only; decide) hin
    · exact absurd hin hnc
    · exact env_frame he hS (C := fn.toSiteC) rfl (x := 240) (by decide) (by decide) (by dsimp only; decide) hin
    · exact env_frame he hS (C := fn.toSiteC) rfl (x := 96) (by decide) (by decide) (by dsimp only; decide) hin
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
  · have h := b_usizeR hA (r := 10) (o := 0) (v := .lit 8) (List.mem_append_right _ (List.mem_singleton_self _))
    rw [base10 hA rfl rfl st.data, show (off c.ctx 96 + BitVec.ofNat 64 0) = off c.ctx 96 from BitVec.add_zero _] at h
    rw [n_eq hk]; exact h

end

#guard_axioms fillHead

end

end ProverAsm.Layout.TableFill.Set
