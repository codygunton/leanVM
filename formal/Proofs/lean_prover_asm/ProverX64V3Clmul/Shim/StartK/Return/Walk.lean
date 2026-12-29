module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Shim.StartK.Return
public import ProverX64V3Clmul.Shim.StartK.Return.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.StartK.Return.Cuts
public meta import ProverX64V3Clmul.Shim.Start.Cuts

/-!
# `start`'s return from `h694`: the walk, and `StartLeaves` on the success arm

`wH694` is the symbolic walk from directive 694. It has two leaves: the niche (695, with 696 taken: a call of the witness's drop, back at 743) and the success (694 to 725, then 205 to 214, `ret`).

`h694_success`: from `AtS c h694 (Ret.P694K c tb)` the run reaches `start`'s return with `StartPostK`, hence `StartLeaves`. The niche leaf is refuted by `RetFacts.hne`. This is a conditional supplier, not a proof of `StartSpecK`: the facts `RetFacts` are premises (see `Return.lean`), and phases B to H up to the call, the call, and every failure arm stay open.

The leaf checks that read `wH694` are in this module, the walk's own.
-/

namespace ProverX64V3Clmul.Shim.Start

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)
open ProverX64V3Clmul.Shim.ProgramNew (tablesRegion)
open ProverAsm.Model.End.Repr (shimRepr)

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

sym_walk wH694 := run code jt cutsR h694.i h694.S

section
variable [Host] {c : SC}

theorem h694_success {tb : BitVec 64} (h : SHyp c) (hp : Placed code c.k) {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c h694 (Ret.P694K c tb) g s) :
    Eventually (step1 Host.exe) (Ret.RetPost c tb) s := by
  obtain ⟨o, prog, byPc, w, stacked, p', bl, σ, F⟩ := hA.p
  have hrs : h694.rs.take 6 = baseRs := rfl
  have hA0 : h694.rs[0]? = some (17, fsz + 8) := rfl
  have hf : fsz = 976 := rfl
  have := h.rsp
  have hbt := SC.base_toNat h
  have hb0 : (h694.envAt c.k g s.data).base 0 = c.base := Env.base_eq (base0 hA0 hA.fixed s.data _)
  have hslot : (Sym.load 0 616 8).eval (h694.envAt c.k g s.data) =
      BitVec.ofNat 64 (fieldOf s.data.dmem c.mapA 0) := by
    show (h694.envAt c.k g s.data).load 0 616 8 = _
    rw [Callees.load8, hb0]
    unfold fieldOf SC.mapA
    rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  have hflt : fieldOf s.data.dmem c.mapA 0 < 2 ^ 64 := ProverAsm.Runtime.LibcWitness.wordOf_lt _ _
  refine At2.walk hp hA wH694 ⟨rfl, trivial, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- The niche: `Program::new` failed. Not this arm.
    exfalso
    have e := Ret.cmpEq_true hc.1
    rw [hslot] at e
    exact F.hne (Ret.niche_of_eq hflt (N := 18446744073709551615) rfl e)
  · -- Not the niche: the program copied into `res`, the return.
    have hw : writesWithin wH694.S1 [(1, 0, 296)] = true := by decide +kernel
    have hlim : limOk h694 [(1, 0, 296)] = true := by decide +kernel
    obtain ⟨hn1, ht1, hsame⟩ := Ret.leaf_rt h h.got hrs hA hm hw hlim F.hn F.ht
    have hnwR : NoWrap c.res 296 := (h.pre.2.2.2.2.1 (c.res, 296) List.mem_cons_self).2.1
    have hres1 : (h694.envAt c.k g s.data).regions[1]? = some (c.res, 296) :=
      base1 (rs_get hrs (by decide)) hA.fixed s.data _
    have hlim1 : ∀ q ∈ [((1 : Nat), (0 : Nat), (296 : Nat))], q.1 = 1 ∧ q.2.2 ≤ 296 := by decide
    have hlimR : ∀ p, InLim (h694.envAt c.k g s.data) [(1, 0, 296)] p → InRange c.res 296 p := by
      rintro p ⟨q, hq, b, sz, hb, hp1, hp2⟩
      obtain ⟨hq1, hq2⟩ := hlim1 q hq
      rw [hq1, hres1, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      unfold NoWrap at hnwR
      rw [inRange_iff hnwR]
      omega
    have hsameR : ∀ p, ¬ InRange c.res 296 p → s1.data.dmem.get? p = s.data.dmem.get? p :=
      fun p hp ↦ hsame p fun hl ↦ hp (hlimR p hl)
    have hfr : ∀ b ∈ bl ++ wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat, ∀ i < b.2,
        s1.data.dmem.get? (b.1 + BitVec.ofNat 64 i) = s.data.dmem.get? (b.1 + BitVec.ofNat 64 i) :=
      fun b hb' i hi ↦ hsame _ (Ret.fresh_not_lim hrs hA.fixed h hlim ((F.ht.2 b hb').2.1 i hi))
    have hcopy := Ret.copy_of_match hrs hA.fixed hm (by decide +kernel : Ret.copyOk wH694.S1 = true)
      (fun i hi ↦ by
        have hh := held_frame h (show 616 + i < fsz + 8 by omega)
        exact hA.kept.getRt hh.2.1 hh.1) rfl
    have hprog1 : shimRepr.programAt s1.data.dmem c.res p' bl :=
      ProgramRepr.programAt_copy F.hprog (fun i hi ↦ by
        show _ = s.data.dmem.get? (c.base + BitVec.ofNat 64 616 + BitVec.ofNat 64 i)
        rw [Repr.addr_add]
        exact hcopy i hi) fun b hb' i hi ↦ hfr b (List.mem_append_left _ hb') i hi
    obtain ⟨hwv1, hWB⟩ := Ret.WitVec.frame F.hwv fun b hb' i hi ↦ hfr b (List.mem_append_right _ hb') i hi
    have hword : ∀ (k : Nat) (v : Sym), (∀ i < 8, findWrite 1 (8 * k + i) wH694.S1.mem = some (v, i)) →
        8 * k + 8 ≤ 296 → fieldOf s1.data.dmem c.res k = (v.eval (h694.envAt c.k g s.data)).toNat :=
      fun k v hv hk ↦ by
        rw [← Ret.field_shift]
        exact Ret.written_word hm hres1 hk hv
    have f27 : fieldOf s1.data.dmem c.res 27 = (g 52).toNat := hword 27 (.var 52) (by decide +kernel) (by omega)
    have f28 : fieldOf s1.data.dmem c.res 28 = (g 53).toNat := hword 28 (.var 53) (by decide +kernel) (by omega)
    have f29 : fieldOf s1.data.dmem c.res 29 = (g 54).toNat := hword 29 (.var 54) (by decide +kernel) (by omega)
    have f30 : fieldOf s1.data.dmem c.res 30 = ((Sym.ptr 3 0).eval (h694.envAt c.k g s.data)).toNat :=
      hword 30 (.ptr 3 0) (by decide +kernel) (by omega)
    have hf0 : fieldOf s1.data.dmem c.res 0 = fieldOf s.data.dmem c.mapA 0 := by
      unfold fieldOf
      refine ProverAsm.Model.End.wordOf_shift fun t ht ↦ ?_
      rw [Repr.addr_add, Repr.addr_add, Nat.mul_zero, Nat.zero_add, hcopy t (by omega)]
      unfold SC.mapA
      rw [Repr.addr_add]
    -- The leaf writes `res`: not `TABLES`, its buffers, the random statics.
    have hres56 : ∀ i < 56, ¬ InRange c.res 296 (tablesRegion.1 + BitVec.ofNat 64 i) :=
      fun i hi ↦ F.hres0 tablesRegion List.mem_cons_self i hi
    have hsT : ∀ i < 56, s1.data.dmem.get? (tablesRegion.1 + BitVec.ofNat 64 i) =
        s.data.dmem.get? (tablesRegion.1 + BitVec.ofNat 64 i) := fun i hi ↦ hsameR _ (hres56 i hi)
    have hbufD : ∀ b ∈ Build.X64.gPowBlocks s.data.dmem, ∀ i < b.2,
        ¬ InRange c.res 296 (b.1 + BitVec.ofNat 64 i) := by
      intro b hb i hi hin
      rcases F.htr.tabFrom.2.1 b hb with hm0 | hn0
      · exact F.hres0 b (List.mem_cons_of_mem _ hm0) i hi hin
      · have hl' := ProgramNew.gPowBlocks_live F.htr.tabAt hb
        obtain ⟨t, ht', he⟩ := ProverX64V3Clmul.Shim.inRange_exists hnwR hin
        have hfr' : c.rc.Fresh (b.1 + BitVec.ofNat 64 i) := F.htr.new b hl' hn0 i hi
        rw [he] at hfr'
        exact (held_res h ht').not_fresh hfr'
    obtain ⟨htabAt1, -, -⟩ := StartK.tab_leaf (σ := σ) hsameR hres56 hbufD F.htr.tabAt
    have htr1 : StartK.TabRet (c.S + fsz) c.σ₀ σ c.m0 s1.data :=
      { tabAt := htabAt1
        tabFrom := ProgramNew.TabFrom.same F.htr.tabFrom hsT
        new := F.htr.new
        live := hn1.2.1
        stack := F.htr.stack
        keptBuilt := fun hb0 r hr i hi ↦ by
          rw [hsameR _ (F.hres0 r hr i hi)]
          exact F.htr.keptBuilt hb0 r hr i hi }
    have hword1 : WordAt s1.data.dmem (tablesRegion.1 + 48#64) 4 0 :=
      F.hword.of_agree fun i hi ↦ by
        rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ProverAsm.Runtime.add_ofNat_add]
        exact hsT _ (by omega)
    have hleaves : StartK.StartLeaves (c.S + fsz) tb c.σ₀ σ c.res c.m0 s1.data := by
      refine ⟨F.hlv.1, fun b hb ↦ (F.hlv.2 b hb).imp id fun hf i hi ↦ hf i hi, htr1.left,
        fun _ ↦ ⟨hword1, fun b hb ↦ ?_⟩,
        Ret.randomStatics_frame F.hrand fun r hr i hi ↦ hsameR _ (F.hrapart r hr i hi),
        fun hk r hr i hi ↦ ?_, F.hhole.trans (HoleKept.of_sameOutside (R := InRange c.res 296) hsameR
          fun a ha ↦ ?_)⟩
      · rw [ProgramNew.gPowBlocks_frame hsT] at hb
        have := F.htabSlot b hb
        unfold StartK.startBlocks
        rw [← hprog1.2.2, f27, f28, f29, hWB]
        exact this
      · rw [hsameR _ (F.hrapart r hr i hi)]
        exact F.hkd hk r hr i hi
      · obtain ⟨t, ht', rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists hnwR ha
        exact hA.kept.getRt (held_res h ht').2.1 (held_res h ht').1
    have hpost : StartPost shimRepr c.x c.outp c.res c.σ₀ c.m0 σ s1.data.dmem := by
      refine startPost_of h (o := o) ?_
      unfold StartRes
      rw [F.hcons]
      refine ⟨by rw [hf0]; exact F.hne, p', bl, F.hperm, hprog1, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj ↦ ?_, ?_⟩
      · rw [f28]; exact hwv1.1
      · rw [f29]; exact hwv1.2.1
      · rw [f29, f27]; exact hwv1.2.2.1
      · rw [f27]; exact hwv1.2.2.2.1
      · rw [f28, f29]; exact hwv1.2.2.2.2
      · rw [f30]
        show (Env.base _ 3 + BitVec.ofInt 64 0).toNat = _
        have hb3 : (h694.envAt c.k g s.data).base 3 = c.outp :=
          Env.base_eq (base3 (rs_get hrs (by decide)) hA.fixed s.data _)
        rw [hb3]
        simp
      · rw [← F.hpi j hj]
        interval_cases j
        · exact hword 31 (.var 101) (by decide +kernel) (by omega)
        · exact hword 32 (.var 102) (by decide +kernel) (by omega)
        · exact hword 33 (.var 103) (by decide +kernel) (by omega)
        · exact hword 34 (.var 104) (by decide +kernel) (by omega)
        · exact hword 35 (.var 105) (by decide +kernel) (by omega)
        · exact hword 36 (.var 106) (by decide +kernel) (by omega)
      · rw [f27, f28, f29]
        show Owned c.σ₀ c.m0 σ (bl ++ wBlocks s1.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat)
        rw [hWB]
        exact ⟨ht1.1, fun b hb' ↦ let ⟨hl, hfrb, _, hpos⟩ := ht1.2 b hb'; ⟨hpos, hl, hfrb⟩⟩
    exact .done _ (Ret.exit_finalK h hA hrs rfl (by decide +kernel) F.hdf hm hpc (lim := [(1, 0, 296)])
      (by decide +kernel) hlim1 hn1 F.hth hpost hleaves)

end

end

end ProverX64V3Clmul.Shim.Start

#guard_axioms ProverX64V3Clmul.Shim.Start.h694_success
