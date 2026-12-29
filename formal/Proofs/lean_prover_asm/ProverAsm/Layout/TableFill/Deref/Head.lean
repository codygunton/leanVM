module

public import ProverAsm.Layout.TableFill.Deref.Steps
public import ProverAsm.Layout.TableFill.Deref.Site
public import ProverAsm.Layout.TableFill.HeadWords

/-!
# `DerefTable::fill`: the facts at `__tls_get_addr`'s return

At `__tls_get_addr`'s return the frame holds the job's environment (`envWords` at `4288`, `arrayWords`, `padWords 448`)
and `filled` is set. `yOf`: the
environment, in the frame from `fb`. `headCols`: `AtHead` at any cut with `cT`'s words and registers, for any function
whose site is laid out as
`DEREF`'s, from the facts `TP` states. `Arith`'s fill has `DEREF`'s frame and words and its own site, so it uses
`headCols` too. `fillHead`: `DEREF`'s.
-/

namespace ProverAsm.Layout.TableFill.Deref

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Tables (TableKind runRows)
open ProverAsm.Layout.FnSite (FnC)

@[expose] public section

/-- **The job's environment in `DEREF`'s frame** from `fb`: its five words at `4288`, the height's word at `88`, the
padding block's copy at `448`, the rows' count's word at `184`, the closure at `432` and its slot at `176`, the
windows' array at `192`; the trace `ta`. -/
def yOf [Kraken.Labels] (O : Offs) (c : Call) (ta : BitVec 64) : FillEnv :=
  ⟨fb O c + BitVec.ofNat 64 4288, fb O c + BitVec.ofNat 64 88, fb O c + BitVec.ofNat 64 448,
    fb O c + BitVec.ofNat 64 184, fb O c + BitVec.ofNat 64 432, fb O c + BitVec.ofNat 64 192, c.ctx, ta,
    fb O c + BitVec.ofNat 64 176, 0⟩

/-- **A function whose site is laid out as `DEREF`'s**: the frame, the environment's word and its address in R12, the
count in R15, the height in R14, the
site's slots below the environment. -/
structure DerefLike (C : FnC) : Prop where
  fsz : C.fsz = 8176
  env : C.env = 4280
  nR : C.nR = .r15
  hR : C.hR = .r14
  envR : C.envR = some .r12
  slots : ∀ s ∈ C.frW, s.1 + s.2 + 8 ≤ 32

end

public section

theorem fn_like : DerefLike fn := ⟨rfl, rfl, rfl, rfl, rfl, by decide⟩

/-- A table whose closure is `cols`' (`XOR`, `MUL`, `DEREF`): its claims, its bytes. -/
theorem cols_closure {kind : TableKind} (hk : kind = .deref ∨ ∃ x, kind = .arith x) (d : DataMem) (y : FillEnv) :
    (FillClosureAt d kind y ↔ WordAt d y.clo 8 y.cs.toNat ∧ WordAt d y.cs 8 y.ctx.toNat ∧
      WordAt d (off y.clo 8) 8 (off y.ta (traceRowsOff kind)).toNat) ∧
      fillClosureRegions kind y = [(y.clo, 16), (y.cs, 8)] := by
  rcases hk with rfl | ⟨x, rfl⟩ <;> exact ⟨Iff.rfl, rfl⟩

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

section
variable [Host] {O : Offs} {c : Call} (he : Entry c) (hS : O.fsz ≤ c.S)
include he hS

/-- **`AtHead`** at a cut `B` with `cT`'s words and registers, for a function laid out as `DEREF`'s and a table whose
closure is `cols`', from `TP`'s
facts: `__tls_get_addr`'s return (`AfterTls`), the windows (ghosts `100 + i`, `120 + i`, the height `60`), the trace's
rows' count (`61`) and rows' word
(`62`), the padding row's words (`160 + j`) and the tasks' count (`64`). -/
theorem headCols (hfs : O.fsz = 8176) (hkind : c.kind = .deref ∨ ∃ x, c.kind = .arith x)
    {C : FnC} (hK : DerefLike C) {k : Nat} {B : Cut2} (hsh : HeadShape O B) (hBw : B.words = cT.words)
    (hsv : ∀ w ∈ savedWords O, w ∈ B.words)
    (hBi : B.i = C.head) (hrsp : B.S.reg .rsp = some (.ptr 0 8)) (hrax : B.S.reg .rax = some (.var 63))
    (hr14 : B.S.reg .r14 = some (.var 60)) (hr15 : B.S.reg .r15 = some (.var 64))
    (hr12 : B.S.reg .r12 = some (.ptr 0 4288)) {P : (Nat → BitVec 64) → MachineData → Prop} {Sr : Nat}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) B P g st
        (rtRel c.σ.own))
    (hT : AfterTls c Sr 63 g st.data) (hW : WinsP ⟨100, 120, 140, 60⟩ c 15 none g)
    (h61 : g 61 = BitVec.ofNat 64 (fillRows c.kind c.a.trace)) {ta : BitVec 64}
    (hta : UsizeAt c.m0.dmem (off c.ctx 24) ta.toNat) (h62 : g 62 = BitVec.ofNat 64 (traceRowsOff c.kind) + ta)
    (hpad : ∀ j < 15, g (160 + j) = kWord (c.kind.padding.getD j 0))
    (h64 : g 64 = BitVec.ofNat 64 ((c.a.height + runRows - 1) / runRows)) :
    ∃ y σc, AtHead C k c (rspOf c.m0 - BitVec.ofNat 64 C.fsz + 8#64) y σc st := by
  obtain ⟨σc, N⟩ := now_of_tls he hS hsh hA hT
  obtain ⟨-, -, -, -, -, hdf, -, h63⟩ := hT
  have hf : C.fsz = O.fsz := hK.fsz.trans hfs.symm
  have hsl := hK.slots
  have hn : c.kind.nCommittedColumns = 15 := by
    rcases hkind with h | ⟨x, h⟩ <;> simp [h, TableKind.nCommittedColumns]
  have hcl := cols_closure hkind st.data.dmem (yOf O c ta)
  have h60 : g 60 = BitVec.ofNat 64 c.a.height := hW.1
  have hh : c.a.height < 2 ^ 64 := he.ctxAt.2.2.2.2.2.2.1
  have hlen : c.a.windows.length = 15 := he.winLen.trans hn
  have hmem : ∀ {w : Write}, w ∈ cT.words → w ∈ B.words := fun h => hBw ▸ h
  have hdata : off (fb O c + BitVec.ofNat 64 4288) = fun x => fb O c + BitVec.ofNat 64 (4288 + x) := by
    funext x; exact addr_add _ _ _
  have hreg : ∀ r v, B.S.reg r = some v → st.data.regs.get64 r = v.eval (B.envAt k g st.data) := hA.m.regs
  refine ⟨yOf O c ta, σc, {
    pc := by rw [← hBi]; exact hA.pc
    rsp := ?_
    rax := (hreg .rax _ hrax).trans h63
    df := hdf
    tasks := by rw [hK.nR]; exact (hreg .r15 _ hr15).trans h64
    height := by rw [hK.hR]; exact (hreg .r14 _ hr14).trans h60
    envR := fun r hr => ?_
    lt := hh
    now := N
    it := it_of_tls he hS hsh hA
    env := ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, rfl, ?_, ?_⟩
    filled := ?_
    saved := topSaved_of hsh.rs hA hf (by omega) hsv }⟩
  · rw [rspOf, hreg .rsp _ hrsp, hf]
    show (B.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [b_base0 hsh.rs hA]
    rfl
  · rw [hK.envR] at hr
    obtain rfl := List.mem_singleton.1 hr
    rw [hK.env, hf, fb_add]
    refine (hreg .r12 _ hr12).trans ?_
    show (B.envAt k g st.data).base 0 + BitVec.ofInt 64 4288 = _
    rw [b_base0 hsh.rs hA]
    rfl
  -- the environment
  · exact b_ptr hsh.rs hA (o := 4288) (x := 88) (z := 88) (hmem (memE (by decide))) rfl
  · show WordAt _ (off (fb O c + BitVec.ofNat 64 4288) 8) 8 _
    rw [hdata]; exact b_ptr hsh.rs hA (z := 448) (hmem (memE (by decide))) rfl
  · show WordAt _ (off (fb O c + BitVec.ofNat 64 4288) 16) 8 _
    rw [hdata]; exact b_ptr hsh.rs hA (z := 184) (hmem (memE (by decide))) rfl
  · show WordAt _ (off (fb O c + BitVec.ofNat 64 4288) 24) 8 _
    rw [hdata]; exact b_ptr hsh.rs hA (z := 432) (hmem (memE (by decide))) rfl
  · show WordAt _ (off (fb O c + BitVec.ofNat 64 4288) 32) 8 _
    rw [hdata]; exact b_ptr hsh.rs hA (z := 192) (hmem (memE (by decide))) rfl
  · have h := b_var hsh.rs hA (o := 88) (j := 60) (hmem (memW (by decide)))
    rwa [h60, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh] at h
  · have h := b_var hsh.rs hA (o := 184) (j := 61) (hmem (memW (by decide)))
    rwa [h61, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := he.rowsLe; omega)] at h
  · refine usizeAt_agree hta fun i hi => ?_
    have hm := usize_mapped hta i hi
    show st.data.dmem.get? (off c.ctx 24 + _) = c.m0.dmem.get? (off c.ctx 24 + _)
    rw [show off c.ctx 24 + BitVec.ofNat 64 i = off c.ctx (24 + i) from addr_add _ _ _] at hm ⊢
    exact reads_eq he hS hA hsh.rs hsh.al hsh.dirty (he.ctxReads _ (by omega)) hm
  · refine (hcl.1.mpr ⟨b_ptr hsh.rs hA (o := 432) (x := 176) (z := 176) (hmem (memW (by decide)))
      rfl, ?_, ?_⟩)
    · have h := b_usizeR hA (r := 0) (o := 176) (v := .ptr 1 0) (hmem (memW (by decide)))
      rw [b_base0 hsh.rs hA, show (Sym.ptr 1 0).eval (B.envAt k g st.data) = (B.envAt k g st.data).base 1 +
        BitVec.ofInt 64 0 from rfl, rsH_base (B := B) hsh.rs g st.data (r := 1) (j := 4) (n := 96) rfl,
        show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, show g 4 = c.ctx from hA.fixed.regs .rsi] at h
      exact wordAt_usize h le_rfl (BitVec.isLt _)
    · have h := b_var hsh.rs hA (o := 440) (j := 62) (hmem (memW (by decide)))
      rw [h62, BitVec.add_comm _ ta] at h
      show WordAt _ (off (fb O c + BitVec.ofNat 64 432) 8) 8 (off ta (traceRowsOff c.kind)).toNat
      rw [show off (fb O c + BitVec.ofNat 64 432) 8 = fb O c + BitVec.ofNat 64 440 from addr_add _ _ _]
      exact wordAt_usize h le_rfl (BitVec.isLt _)
  · intro cc hc
    replace hc : cc < 15 := hn ▸ hc
    have hnw : NoWrap (off (fb O c + BitVec.ofNat 64 448) (8 * runRows * cc)) (8 * runRows) := by
      rw [show off (fb O c + BitVec.ofNat 64 448) (8 * runRows * cc) = fb O c + BitVec.ofNat 64 (448 + 256 * cc)
        by rw [off, addr_add]; simp only [runRows]]
      exact frame_nw' he hS (by simp only [runRows]; omega)
    change KsAt st.data.dmem (off (fb O c + BitVec.ofNat 64 448) (8 * runRows * cc)) _
    refine (ProverAsm.Layout.FillJob.Block.ksAt_iff (by simpa using hnw)).mpr fun i hi u hu => ?_
    simp only [List.length_replicate] at hi
    rw [List.getElem_replicate]
    have hw := b_var hsh.rs hA (o := 448 + 256 * cc + 8 * i) (j := 160 + cc) (hmem (memP
      (List.mem_flatMap.mpr ⟨cc, List.mem_range.mpr hc, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩⟩)))
    have hb := ProverAsm.Bus.X64.bytes_of_usizeAt hw u hu
    rw [hpad cc hc, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hb
    rw [← hb, off, addr_add, addr_add, addr_add]
    simp only [runRows]
    congr 3
    omega
  · intro i hi
    have hi15 : i < 15 := by omega
    obtain ⟨hD1, hD2⟩ := hW.2.1 i hi15
    have hwin : c.win i = c.a.windows[i] := by simp [Call.win, hi]
    have hD1' : g (100 + i) = if c.a.windows[i].2 = 0 then 0#64 else 1#64 := by rw [← hwin]; exact hD1
    have hD2' : c.a.windows[i].2 ≠ 0 → g (120 + i) = c.a.windows[i].1 := fun h => by
      rw [← hwin] at h ⊢; exact (hD2 h).1
    have ht := b_var hsh.rs hA (o := 192 + 16 * i) (j := 100 + i) (hmem (memA
      (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi15, by simp⟩)))
    rw [hD1'] at ht
    refine ⟨?_, fun hne => ?_⟩
    · show WordAt _ (off (fb O c + BitVec.ofNat 64 192) (16 * i)) 1 _
      rw [off, addr_add]
      split_ifs at ht ⊢ <;> exact wordAt_usize ht (by decide) (by decide)
    · have ha := b_var hsh.rs hA (o := 200 + 16 * i) (j := 120 + i) (hmem (memA
        (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi15, by simp⟩)))
      rw [hD2' hne] at ha
      show UsizeAt _ (off (fb O c + BitVec.ofNat 64 192) (16 * i + 8)) _
      rw [off, addr_add, show 192 + (16 * i + 8) = 200 + 16 * i by omega]
      exact ha
  · show fb O c + BitVec.ofNat 64 4288 = _
    rw [hK.env, hf, fb_add]
  -- the frame's bytes
  · intro p ⟨r, hr, hin⟩ hnc
    rw [fillEnvRegions, hcl.2] at hr
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact env_frame he hS hf (x := 4288) (by decide) (fun s hs => (hsl s hs).trans (by decide))
          (by dsimp only; omega) hin
    · exact env_frame he hS hf (x := 88) (by decide) (fun s hs => (hsl s hs).trans (by decide))
          (by dsimp only; omega) hin
    · exact env_frame he hS hf (x := 448) (by decide) (fun s hs => (hsl s hs).trans (by decide))
        (by dsimp only; rw [hn]; simp only [runRows]; omega) hin
    · exact env_frame he hS hf (x := 184) (by decide) (fun s hs => (hsl s hs).trans (by decide))
          (by dsimp only; omega) hin
    · exact env_frame he hS hf (x := 192) (by decide) (fun s hs => (hsl s hs).trans (by decide))
          (by dsimp only; rw [hn]; omega) hin
    · exact absurd hin hnc
    · exact env_frame he hS hf (x := 432) (by decide) (fun s hs => (hsl s hs).trans (by decide))
          (by dsimp only; omega) hin
    · exact env_frame he hS hf (x := 176) (by decide) (fun s hs => (hsl s hs).trans (by decide))
          (by dsimp only; omega) hin
  · intro r hr
    rw [fillEnvRegions, hcl.2] at hr
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact frame_nw' he hS (by dsimp only; omega)
    · exact frame_nw' he hS (by dsimp only; omega)
    · exact frame_nw' he hS (by dsimp only; rw [hn]; simp only [runRows]; omega)
    · exact frame_nw' he hS (by dsimp only; omega)
    · exact frame_nw' he hS (by dsimp only; rw [hn]; omega)
    · exact he.ctxNw
    · exact frame_nw' he hS (by dsimp only; omega)
    · exact frame_nw' he hS (by dsimp only; omega)
  · have h := b_usizeR hA (r := 10) (o := 0) (v := .lit 15) (hmem (List.mem_append_right _
      (List.mem_singleton_self _)))
    rw [base10 hA hsh.rs hsh.al st.data, show (off c.ctx 96 + BitVec.ofNat 64 0) = off c.ctx 96 from
      BitVec.add_zero _] at h
    show UsizeAt _ _ c.kind.nCommittedColumns
    rw [hn]; exact h

end

section
variable [Host] {k : Nat} {c : Call} (he : Entry c) (hk : c.kind = .deref)
include he hk

/-- **`AtHead` at `cT`**, from `cT`'s words and `TP`. -/
theorem fillHead (hS : O.fsz ≤ c.S) {Sr : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) cT (TP c Sr) g st (rtRel c.σ.own)) :
    ∃ y σc, AtHead fn k c (rspOf c.m0 - BitVec.ofNat 64 fn.fsz + 8#64) y σc st := by
  obtain ⟨hT, hW, ⟨h61, ta, hta, h62⟩, hpad, h64⟩ := hA.p
  exact headCols he hS rfl (.inl hk) fn_like
    ⟨rfl, rfl, rfl, fun q hq => by simp only [cT, List.mem_cons, List.not_mem_nil, or_false] at hq; exact hq⟩ rfl
    (fun w hw => memW (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hw)))) rfl
    rfl rfl rfl rfl rfl hA hT hW h61 hta h62 hpad h64

end

#guard_axioms fillHead

end

end ProverAsm.Layout.TableFill.Deref
