module

public import ProverAsm.Layout.TableFill.Jump.Steps
public import ProverAsm.Layout.TableFill.Jump.Site
public import ProverAsm.Layout.TableFill.HeadWords

/-!
# `JumpTable::fill`: the facts at `__tls_get_addr`'s return

At `cT` the frame holds the job's environment and `filled` is set. `yOf`: the environment, in the frame from `fb`.
`fillHead`: `AtHead` from `cT`'s words and `TP`.
-/

namespace ProverAsm.Layout.TableFill.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Tables (TableKind runRows)

@[expose] public section

/-- **The job's environment in `JUMP`'s frame** from `fb`: its five words at `4032`, the height's word at `80`, the
padding block's copy at `448`, the rows' count's word at `168`, the closure at `400`, its slice's copy at `432` and
its
memory word's copy at `160`, the windows' array at `176`; the trace `ta`. -/
def yOf [Kraken.Labels] (c : Call) (ta : BitVec 64) : FillEnv :=
  ⟨fb O c + BitVec.ofNat 64 4032, fb O c + BitVec.ofNat 64 80, fb O c + BitVec.ofNat 64 448,
    fb O c + BitVec.ofNat 64 168, fb O c + BitVec.ofNat 64 400, fb O c + BitVec.ofNat 64 176, c.ctx, ta,
    fb O c + BitVec.ofNat 64 432, fb O c + BitVec.ofNat 64 160⟩

end

public section

/-! ## `cT`'s words -/

theorem memW {w : Write} (h : w ∈ wordsW) : w ∈ cT.words :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ h))))
theorem memA {w : Write} (h : w ∈ arrayWords) : w ∈ cT.words :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
theorem memP {w : Write} (h : w ∈ padWords 448) : w ∈ cT.words :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
theorem memE {w : Write} (h : w ∈ envWords) : w ∈ cT.words :=
  List.mem_append_left _ (List.mem_append_right _ h)

/-- Two words of the same value have the same bytes. -/
theorem usize_bytes {d d' : DataMem} {a a' : BitVec 64} {v : Nat} (h : UsizeAt d a v) (h' : UsizeAt d' a' v) :
    ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = d'.get? (a' + BitVec.ofNat 64 i) := fun i hi => by
  rw [ProverAsm.Bus.X64.bytes_of_usizeAt h i hi, ProverAsm.Bus.X64.bytes_of_usizeAt h' i hi]

section
variable [Host] {k : Nat} {c : Call} (he : Entry c) (hk : c.kind = .jump) (hS : O.fsz ≤ c.S)
include he hk hS

/-- **`AtHead` at `cT`**, from `cT`'s words and the facts there. -/
theorem fillHead {Sr : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) cT (TP c Sr) g st (rtRel c.σ.own)) :
    ∃ y σc, AtHead fn k c (rspOf c.m0 - BitVec.ofNat 64 fn.fsz + 8#64) y σc st := by
  obtain ⟨hT, hW, ⟨h61, ⟨ta, hta, h62⟩, h65, h66, h67⟩, hpad, h64⟩ := hA.p
  have hsh : HeadShape O cT := ⟨rfl, rfl, rfl, fun q hq => by
    simp only [cT, List.mem_cons, List.not_mem_nil, or_false] at hq; exact hq⟩
  obtain ⟨σc, N⟩ := now_of_tls he hS hsh hA hT
  obtain ⟨-, -, -, -, -, hdf, -, h63⟩ := hT
  have hn : c.kind.nCommittedColumns = 14 := by simp [hk, TableKind.nCommittedColumns]
  have h60 : g 60 = BitVec.ofNat 64 c.a.height := hW.1
  have hh : c.a.height < 2 ^ 64 := he.ctxAt.2.2.2.2.2.2.1
  have hfs : O.fsz = 7664 := rfl
  have hdata : off (fb O c + BitVec.ofNat 64 4032) = fun x => fb O c + BitVec.ofNat 64 (4032 + x) := by
    funext x; exact addr_add _ _ _
  have hreg : ∀ r v, cT.S.reg r = some v → st.data.regs.get64 r = v.eval (cT.envAt k g st.data) := hA.m.regs
  -- a context's word the closure copies: its bytes as at the entry
  have ctxEq : ∀ o, o + 8 ≤ 96 → ∀ {v}, UsizeAt c.m0.dmem (off c.ctx o) v → UsizeAt st.data.dmem (off c.ctx o) v :=
    fun o ho v hv => usizeAt_agree hv fun i hi => by
      have hm := usize_mapped hv i hi
      rw [show off c.ctx o + BitVec.ofNat 64 i = off c.ctx (o + i) from addr_add _ _ _] at hm ⊢
      exact reads_eq he hS hA hsh.rs hsh.al hsh.dirty (he.ctxReads _ (by omega)) hm
  have copy : ∀ {o x : Nat} {j : Nat}, (⟨0, x, 8, .var j⟩ : Write) ∈ cT.words → o + 8 ≤ 96 →
      UsizeAt c.m0.dmem (off c.ctx o) (g j).toNat →
      ∀ i < 8, st.data.dmem.get? (off (fb O c + BitVec.ofNat 64 x) i) =
        st.data.dmem.get? (off c.ctx (o + i)) := @fun o x j hw ho hv i hi => by
    rw [show off c.ctx (o + i) = off c.ctx o + BitVec.ofNat 64 i from (addr_add _ _ _).symm]
    exact usize_bytes (b_var hsh.rs hA hw) (ctxEq o ho hv) i hi
  refine ⟨yOf c ta, σc, {
    pc := hA.pc
    rsp := ?_
    rax := (hreg .rax (.var 63) rfl).trans h63
    df := hdf
    tasks := (hreg .r15 (.var 64) rfl).trans h64
    height := (hreg .r14 (.var 60) rfl).trans h60
    envR := fun r hr => ?_
    lt := hh
    now := N
    it := it_of_tls he hS hsh hA
    env := ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, (fb_add O c 4024).symm, rfl, ?_, ?_⟩
    filled := ?_
    saved := topSaved_of rfl hA rfl (by decide) fun w hw => memW (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ hw))) }⟩
  · rw [rspOf, hreg .rsp (.ptr 0 8) rfl]
    show (cT.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [b_base0 hsh.rs hA]
    rfl
  · obtain rfl := List.mem_singleton.1 hr
    refine ((hreg .r12 (.ptr 0 4032) rfl).trans ?_).trans (fb_add O c 4024).symm
    show (cT.envAt k g st.data).base 0 + BitVec.ofInt 64 4032 = _
    rw [b_base0 hsh.rs hA]
    rfl
  -- the environment
  · exact b_ptr hsh.rs hA (o := 4032) (x := 80) (z := 80) (memE (by decide)) rfl
  · show WordAt _ (off (fb O c + BitVec.ofNat 64 4032) 8) 8 _
    rw [hdata]; exact b_ptr hsh.rs hA (z := 448) (memE (by decide)) rfl
  · show WordAt _ (off (fb O c + BitVec.ofNat 64 4032) 16) 8 _
    rw [hdata]; exact b_ptr hsh.rs hA (z := 168) (memE (by decide)) rfl
  · show WordAt _ (off (fb O c + BitVec.ofNat 64 4032) 24) 8 _
    rw [hdata]; exact b_ptr hsh.rs hA (z := 400) (memE (by decide)) rfl
  · show WordAt _ (off (fb O c + BitVec.ofNat 64 4032) 32) 8 _
    rw [hdata]; exact b_ptr hsh.rs hA (z := 176) (memE (by decide)) rfl
  · have h := b_var hsh.rs hA (o := 80) (j := 60) (memW (by decide))
    rwa [h60, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh] at h
  · have h := b_var hsh.rs hA (o := 168) (j := 61) (memW (by decide))
    rwa [h61, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := he.rowsLe; omega)] at h
  · exact ctxEq 24 (by decide) hta
  · rw [hk]
    refine ⟨?_, ?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
    · have h := b_var hsh.rs hA (o := 400) (j := 62) (memW (by decide))
      rw [h62, hk, BitVec.add_comm _ ta] at h
      exact wordAt_usize h le_rfl (BitVec.isLt _)
    · show WordAt _ (off (fb O c + BitVec.ofNat 64 400) 8) 8 _
      rw [off, addr_add]; exact b_ptr hsh.rs hA (z := 432) (memW (by decide)) rfl
    · show WordAt _ (off (fb O c + BitVec.ofNat 64 400) 16) 8 _
      rw [off, addr_add]; exact b_ptr hsh.rs hA (z := 160) (memW (by decide)) rfl
    · have h := b_usizeR hA (r := 0) (o := 424) (v := .ptr 1 0) (memW (by decide))
      rw [b_base0 hsh.rs hA, show (Sym.ptr 1 0).eval (cT.envAt k g st.data) = (cT.envAt k g st.data).base 1 +
        BitVec.ofInt 64 0 from rfl, rsH_base (B := cT) rfl g st.data (r := 1) (j := 4) (n := 96) rfl,
        show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, show g 4 = c.ctx from hA.fixed.regs .rsi] at h
      show WordAt _ (off (fb O c + BitVec.ofNat 64 400) 24) 8 _
      rw [off, addr_add]
      exact wordAt_usize h le_rfl (BitVec.isLt _)
    · show st.data.dmem.get? (off (fb O c + BitVec.ofNat 64 432) i) = st.data.dmem.get? (off c.ctx (56 + i))
      rcases Nat.lt_or_ge i 8 with h8 | h8
      · exact copy (memW (by decide)) (by decide) h66 i h8
      · have h := copy (x := 440) (o := 64) (memW (by decide)) (by decide) h67 (i - 8) (by omega)
        rw [off, addr_add, show 432 + i = 440 + (i - 8) by omega, ← addr_add, ← off, h,
          show 64 + (i - 8) = 56 + i by omega]
    · exact copy (x := 160) (memW (by decide)) (by decide) h65 i hi
  · intro cc hc
    replace hc : cc < 14 := hn ▸ hc
    have hnw : NoWrap (off (fb O c + BitVec.ofNat 64 448) (8 * runRows * cc)) (8 * runRows) := by
      rw [show off (fb O c + BitVec.ofNat 64 448) (8 * runRows * cc) = fb O c + BitVec.ofNat 64 (448 + 256 * cc)
        by rw [off, addr_add]; simp only [runRows]]
      exact frame_nw' he hS (by simp only [runRows]; omega)
    change KsAt st.data.dmem (off (fb O c + BitVec.ofNat 64 448) (8 * runRows * cc)) _
    refine (ProverAsm.Layout.FillJob.Block.ksAt_iff (by simpa using hnw)).mpr fun i hi u hu => ?_
    simp only [List.length_replicate] at hi
    rw [List.getElem_replicate]
    have hw := b_var hsh.rs hA (o := 448 + 256 * cc + 8 * i) (j := 160 + cc) (memP
      (List.mem_flatMap.mpr ⟨cc, List.mem_range.mpr hc, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩⟩))
    have hb := ProverAsm.Bus.X64.bytes_of_usizeAt hw u hu
    rw [hpad cc hc, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hb
    rw [← hb, off, addr_add, addr_add, addr_add]
    simp only [runRows]
    congr 3
    omega
  · intro i hi
    have hlen : c.a.windows.length = 14 := he.winLen.trans hn
    have hi14 : i < 14 := by omega
    obtain ⟨hD1, hD2⟩ := hW.2.1 i hi14
    have hwin : c.win i = c.a.windows[i] := by simp [Call.win, hi]
    have hD1' : g (100 + i) = if c.a.windows[i].2 = 0 then 0#64 else 1#64 := by rw [← hwin]; exact hD1
    have hD2' : c.a.windows[i].2 ≠ 0 → g (120 + i) = c.a.windows[i].1 := fun h => by
      rw [← hwin] at h ⊢; exact (hD2 h).1
    have ht := b_var hsh.rs hA (o := 176 + 16 * i) (j := 100 + i) (memA
      (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi14, by simp⟩))
    rw [hD1'] at ht
    refine ⟨?_, fun hne => ?_⟩
    · show WordAt _ (off (fb O c + BitVec.ofNat 64 176) (16 * i)) 1 _
      rw [off, addr_add]
      split_ifs at ht ⊢ <;> exact wordAt_usize ht (by decide) (by decide)
    · have ha := b_var hsh.rs hA (o := 184 + 16 * i) (j := 120 + i) (memA
        (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi14, by simp⟩))
      rw [hD2' hne] at ha
      show UsizeAt _ (off (fb O c + BitVec.ofNat 64 176) (16 * i + 8)) _
      rw [off, addr_add, show 176 + (16 * i + 8) = 184 + 16 * i by omega]
      exact ha
  -- the frame's bytes
  · intro p ⟨r, hr, hin⟩ hnc
    rw [hk] at hr
    simp only [fillEnvRegions, fillClosureRegions, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact env_frame he hS (C := fn.toSiteC) rfl (x := 4032) (by decide) (by decide) (by dsimp only; omega) hin
    · exact env_frame he hS (C := fn.toSiteC) rfl (x := 80) (by decide) (by decide) (by dsimp only; omega) hin
    · exact env_frame he hS (C := fn.toSiteC) rfl (x := 448) (by decide) (by decide) (by dsimp only; decide) hin
    · exact env_frame he hS (C := fn.toSiteC) rfl (x := 168) (by decide) (by decide) (by dsimp only; omega) hin
    · exact env_frame he hS (C := fn.toSiteC) rfl (x := 176) (by decide) (by decide) (by dsimp only; decide) hin
    · exact absurd hin hnc
    · exact env_frame he hS (C := fn.toSiteC) rfl (x := 400) (by decide) (by decide) (by dsimp only; omega) hin
    · exact env_frame he hS (C := fn.toSiteC) rfl (x := 432) (by decide) (by decide) (by dsimp only; omega) hin
    · exact env_frame he hS (C := fn.toSiteC) rfl (x := 160) (by decide) (by decide) (by dsimp only; omega) hin
  · intro r hr
    rw [hk] at hr
    simp only [fillEnvRegions, fillClosureRegions, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact frame_nw' he hS (by dsimp only; omega)
    · exact frame_nw' he hS (by dsimp only; omega)
    · exact frame_nw' he hS (by dsimp only; decide)
    · exact frame_nw' he hS (by dsimp only; omega)
    · exact frame_nw' he hS (by dsimp only; decide)
    · exact he.ctxNw
    · exact frame_nw' he hS (by dsimp only; omega)
    · exact frame_nw' he hS (by dsimp only; omega)
    · exact frame_nw' he hS (by dsimp only; omega)
  · have h := b_usizeR hA (r := 10) (o := 0) (v := .lit 14) (List.mem_append_right _ (List.mem_singleton_self _))
    rw [base10 hA rfl rfl st.data, show (off c.ctx 96 + BitVec.ofNat 64 0) = off c.ctx 96 from BitVec.add_zero _] at h
    show UsizeAt _ _ c.kind.nCommittedColumns
    rw [hn]; exact h

end

#guard_axioms fillHead

end

end ProverAsm.Layout.TableFill.Jump
