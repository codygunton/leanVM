module

public import ProverX64V3Clmul.Shim.ProgramNew.Coll.CKit
public import ProverX64V3Clmul.Shim.ProgramNew.Iv.Inv
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Rt
public import ProverAsm.Runtime.X64.CallRule

/-!
# `Program::new`'s collect: a call of `free` on a block the function holds

`free_call`: a call leaf of `free` (RDI ghost `89`) on a block `x` the function holds, from a cut of
the base regions and regions inside the function's other blocks, the leaf writing only the return
address. The function then holds its other blocks, as they were.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Coll

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverX64V3Clmul.Shim.ProgramNew.Chunk (RtInAt rtIn_iff RtInAt.call)

set_option Elab.async false

@[expose] public section

variable {Tb : Prop}

section
variable [Host] {rt : Runtime} {S Sc : Nat} {r : Run}

omit [Host] in
theorem gC_nil' [Kraken.Labels] (env : Env) (d2 : MachineData) : gC [] [] [] env d2 = env.vars := by
  funext j; rfl

/-- **A call of `free`** on the block `x` the function holds, its address in RDI (ghost `89`). -/
theorem free_call (hfree : FreeSpec rt Sc) (hSc : Sc + fsz ≤ S) (hr : r.Ok rt S)
    {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st1 : MachineState} (hA : r.At S A P g st) (hbA : Iv.BaseOk A = true) {Sy : SState}
    (hm : Match (A.envAt r.k g st.data) Sy st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt r.k g st.data) r.k st1 (.call "free" i))
    (hww : writesWithin Sy [(0, 0, 8)] = true) (hrspS : Sy.reg .rsp = some (.ptr 0 0))
    (hrdiS : Sy.reg .rdi = some (.var 89))
    {nb : List HeapBlock} (hrt : RtIn Tb rt r.σ0 r.m0 nb st.data) {x : HeapBlock} (hx : x ∈ nb)
    (h89 : g 89 = x.1)
    (hreg : ∀ q b n, 11 ≤ q → (A.regions g)[q]? = some (b, n) →
      ∃ y ∈ nb, y ≠ x ∧ ∃ o, o + n ≤ y.2 ∧ b = y.1 + BitVec.ofNat 64 o)
    (hi : B.i = i) {p : Nat}
    (hok : callOk2 [] [] [] A B p Sy [(0, 0, 8)] [] [] = true)
    (hcov : (A.dirty ++ [(0, 0, 8)] ++ []).all (covered [] [] A B) = true)
    (hal : B.aliases = []) (hbd : B.bounds = [])
    (hfr : ∀ d2 : MachineData, Fresh2 r.m0 d2 (Out r.σ0 S r.m0) B g p)
    (hP : ∀ d2 : MachineData, RtIn Tb rt r.σ0 r.m0 (nb.erase x) d2 →
      AgreeBlks (nb.erase x) st.data.dmem d2.dmem → P' g d2) :
    Eventually (step1 Host.exe) (fun st2 => r.At S B P' g st2) st1 := by
  have hpre := hr.2
  have hS : fsz ≤ S := by omega
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel r.σ0.own) r.m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp := Iv.rsp_call hA hbA hm hrspS
  have hso1 := hm.sameOutside_within hA.wf hww
  have hstk : ∀ a, InLim (A.envAt r.k g st.data) [(0, 0, 8)] a → scratchRet r.m0 S a :=
    fun a ha => Iv.lim_stack hpre hS hA hbA (by decide) ha
  have hrt1 := RtIn.stack hpre hrt hso1 hk1 hm.df hstk
  have hag1 := RtIn.agree hpre hrt hso1 hstk
  obtain ⟨σ1, hB⟩ := rtIn_iff.mp hrt1
  have hB0 := hB
  obtain ⟨hdf1, hrtA, -, -, -, ⟨hnd, how⟩, hnf, -, -⟩ := hB0
  have hxl := (how x hx).2.1
  obtain ⟨-, hnwx, hx0, -, hxpos, -⟩ := hrtA.2.1.1.2.2 x hxl
  have hrdi : reg st1.data .rdi = x.1 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdiS]
    exact h89
  have hPc : FreePre rt Sc σ1 x.2 st1.data ∧ CallRule st1.data :=
    ⟨freePre_live (rtPre_call hpre hSc hrtA hk0 hrsp)
      (by rw [show st1.data.regs.get64 .rdi = x.1 from hrdi]; exact hxl) fun j hj h =>
        live_off_stack hpre hnf hxl hj (scratch_call hpre hSc hrsp (by rw [← hrdi]; exact h)), .of_sub hpre.2.2.1 hrsp (by decide) hdf1⟩
  -- a byte of the cut's regions is not in `free`'s footprint
  have hfx : ∀ j < x.2, Iv.Fresh r.σ0 r.m0 (x.1 + BitVec.ofNat 64 j) := fun j hj =>
    (how x hx).2.2 j hj
  have happ : ∀ (q : Nat) (b : BitVec 64) (n : Nat), (A.envAt r.k g st.data).regions[q]? = some (b, n) →
      ∀ j < n, ¬(σ1.own (b + BitVec.ofNat 64 j) ∨ scratch st1.data Sc (b + BitVec.ofNat 64 j) ∨
        InRange x.1 x.2 (b + BitVec.ofNat 64 j)) := by
    intro q b n hq j hj
    replace hq : (A.regions g)[q]? = some (b, n) := hq
    by_cases hq11 : q < 11
    · obtain ⟨hf, hs⟩ := Iv.base_byte hpre hSc hA hbA hrsp hq11 hq hj
      rintro (h | h | h)
      · exact hf (hrtA.2.2 _ h)
      · exact hs h
      · obtain ⟨j', hj', he⟩ := off_of_inRange hnwx h
        exact hf (he ▸ hfx j' hj')
    · obtain ⟨y, hy, hyx, o, hon, rfl⟩ := hreg q b n (by omega) hq
      have hyl := (how y hy).2.1
      obtain ⟨-, hnwy, -, -, -, hlty⟩ := hrtA.2.1.1.2.2 y hyl
      rw [Repr.addr_add]
      rintro (h | h | h)
      · exact hrtA.2.1.1.1 y hyl (o + j) (by omega) h
      · exact live_off_stack hpre hnf hyl (by omega) (Iv.scratch_m0 hpre hSc hrsp h)
      · exact not_inRange_of_apart hnwy hnwx (pairwise_apart hrtA.2.1.1.2.1 hyl hxl hyx)
          (by omega) h
  refine Eventually.mono (At2.call (B := B) (P' := fun g' d => P' g d ∧ g' = g) (H' := Hp r.σ0 r.m0)
    hA hm hpc (hfree σ1 x.2) hPc hi (σ := []) (res := []) (resM := []) (p := p)
    (lim := [(0, 0, 8)]) (clim := []) (cp := [])
    (Rc := fun a => σ1.own a ∨ scratch st1.data Sc a ∨ InRange x.1 x.2 a ∨
      (st1.data.dmem.get? a).isNone) hok ?_) fun st2 h => by
      obtain ⟨hp', he⟩ := h.p
      rw [he] at h
      exact { h with p := hp' }
  rintro st2 ⟨⟨σ2, hpost, hhq⟩, hdf2⟩
  rcases hpost with ⟨h0, -⟩ | ⟨-, hpost, hl⟩
  · exact absurd (hrdi.symm.trans h0) hx0
  rw [hrdi] at hpost hl
  have hnd1 : σ1.live.Nodup := Iv.live_nodup hrtA.2.1.1
  have hxnl : x ∉ σ2.live := by rw [hl]; exact hnd1.not_mem_erase
  have hrt2 : RtInAt Tb rt r.σ0 r.m0 (nb.erase x) σ2 st2.data :=
    RtInAt.call hpre hB hpost hk0 hdf2 (fun a h => ⟨x, hx, h⟩) (fun a h => Iv.scratch_m0 hpre hSc hrsp h)
      (fun b hb hbn => by
        rw [hl]; exact (List.mem_erase_of_ne fun he => hbn (by subst he; exact hx)).mpr hb)
      (fun b hb => .inl (by rw [hl] at hb; exact List.mem_of_mem_erase hb))
      (fun b hb hb2 => (List.mem_erase_of_ne fun he => hxnl (by subst he; exact hb2)).mpr hb)
      (hnd.erase x)
      (fun b hb => by
        have hbn := List.mem_of_mem_erase hb
        have hbx : b ≠ x := fun he => (hnd.mem_erase_iff.mp (he ▸ hb)).1 rfl
        rw [hl]; exact (List.mem_erase_of_ne hbx).mpr (how b hbn).2.1)
      (fun b hb hbn => absurd (List.mem_of_mem_erase hb) hbn) hhq
  have hgC : gC [] [] [] (A.envAt r.k g st.data) st2.data = g := gC_nil' _ _
  rw [hgC]
  refine ⟨CallEff.of_rt_free hpost hk0 hrtA.2.2 (fun a h => .inl (.inl h))
      (fun a h => .inl (Iv.scratch_out hpre hSc hrsp h))
      (fun a h => by
        obtain ⟨j, hj, rfl⟩ := off_of_inRange hnwx h
        exact hfx j hj)
      (fun q b n hq j hj => hk1 _ (hA.wf.mapped q b n hq j hj)) happ,
    (fun c hc => by cases hc), hfr _, (fun q hq => by rw [hal] at hq; cases hq),
    (fun q hq => by rw [hbd] at hq; cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (fun _ _ => rfl) hcov h))
      (fun h => .inr (.inl h)), hP _ (rtIn_iff.mpr ⟨σ2, hrt2⟩) (fun b hb j hj => ?_), rfl⟩
  -- the other blocks are kept
  have hbn := List.mem_of_mem_erase hb
  have hbx : b ≠ x := fun he => (hnd.mem_erase_iff.mp (he ▸ hb)).1 rfl
  have hbl := (how b hbn).2.1
  obtain ⟨hmapb, hnwb, -, -, -, -⟩ := hrtA.2.1.1.2.2 b hbl
  rw [hpost.2.2.2.1 _ fun h => ?_]
  · exact hag1 b hbn j hj
  · rcases h with h | h | h | h
    · exact hrtA.2.1.1.1 b hbl j hj h
    · exact live_off_stack hpre hnf hbl hj (Iv.scratch_m0 hpre hSc hrsp h)
    · exact not_inRange_of_apart hnwb hnwx (pairwise_apart hrtA.2.1.1.2.1 hbl hxl hbx) hj h
    · have := hmapb j hj
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this

/-- **A call of `__rust_alloc`** of `n` bytes, align 8 (RDI ghost `j`, RSI `8`), from a cut of the
base regions alone: a null result, or a new block `(RAX, n)` the function holds besides, the others
as they were. -/
theorem alloc_call (hra : RustAllocSpec rt Sc) (hSc : Sc + fsz ≤ S) (hr : r.Ok rt S)
    {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st1 : MachineState} (hA : r.At S A P g st) (hbA : Iv.BaseOk A = true)
    (hlen : A.rs.length = 11) {Sy : SState}
    (hm : Match (A.envAt r.k g st.data) Sy st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt r.k g st.data) r.k st1 (.call rustAllocLabel i))
    (hww : writesWithin Sy [(0, 0, 8)] = true) (hrspS : Sy.reg .rsp = some (.ptr 0 0))
    {j n : Nat} (hrdiS : Sy.reg .rdi = some (.var j)) (hj : g j = BitVec.ofNat 64 n) (hn : 0 < n)
    (hn64 : n < 2 ^ 64) (hrsiS : Sy.reg .rsi = some (.lit 8))
    {nb : List HeapBlock} (hrt : RtIn Tb rt r.σ0 r.m0 nb st.data) (hi : B.i = i)
    (hok : callOk2 [] [(.rax, 73)] [] A B 11 Sy [(0, 0, 8)] [] [] = true)
    (hcov : (A.dirty ++ [(0, 0, 8)] ++ []).all (covered [] (exOf [(.rax, 73)] []) A B) = true)
    (hal : B.aliases = []) (hbd : B.bounds = []) (hfr : B.rs.length = 11)
    (hP : ∀ (d2 : MachineData) (g' : Nat → BitVec 64), (∀ q, q ≠ 73 → g' q = g q) →
      ((g' 73 = 0 ∧ Host.refuses) ∨ (g' 73 ≠ 0 ∧ RtIn Tb rt r.σ0 r.m0 (nb ++ [(g' 73, n)]) d2 ∧ AgreeBlks nb st.data.dmem d2.dmem ∧
        Mapped d2.dmem (g' 73) n ∧ NoWrap (g' 73) n)) → P' g' d2) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', r.At S B P' g' st2) st1 := by
  have hpre := hr.2
  have hS : fsz ≤ S := by omega
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel r.σ0.own) r.m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp := Iv.rsp_call hA hbA hm hrspS
  have hso1 := hm.sameOutside_within hA.wf hww
  have hstk : ∀ a, InLim (A.envAt r.k g st.data) [(0, 0, 8)] a → scratchRet r.m0 S a :=
    fun a ha => Iv.lim_stack hpre hS hA hbA (by decide) ha
  have hrt1 := RtIn.stack hpre hrt hso1 hk1 hm.df hstk
  have hag1 := RtIn.agree hpre hrt hso1 hstk
  obtain ⟨σ1, hB⟩ := rtIn_iff.mp hrt1
  have hB0 := hB
  obtain ⟨hdf1, hrtA, -, -, -, ⟨hnd, how⟩, hnf, -, -⟩ := hB0
  have hrdi : (reg st1.data .rdi).toNat = n := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdiS]
    show (g j).toNat = n
    rw [hj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hrsi : reg st1.data .rsi = BitVec.ofNat 64 8 := hm.regs .rsi _ hrsiS
  have hPc : RtPre rt Sc σ1 st1.data ∧ 0 < (reg st1.data .rdi).toNat ∧
      PowTwo (reg st1.data .rsi).toNat ∧ CallRule st1.data :=
    ⟨rtPre_call hpre hSc hrtA hk0 hrsp, by rw [hrdi]; exact hn, ⟨3, by rw [hrsi]; rfl⟩, .of_sub hpre.2.2.1 hrsp (by decide) hdf1⟩
  refine Eventually.mono (At2.call (B := B) (P' := P') (H' := Hp r.σ0 r.m0) hA hm hpc (hra σ1) hPc hi
    (σ := []) (res := [(.rax, 73)]) (resM := []) (p := 11) (lim := [(0, 0, 8)]) (clim := []) (cp := [])
    (Rc := fun a => σ1.own a ∨ scratch st1.data Sc a ∨ False ∨ (st1.data.dmem.get? a).isNone) hok ?_)
    fun st2 h => ⟨_, h⟩
  rintro st2 ⟨⟨σ2, hal2⟩, hdf2⟩
  have hpost := hal2.1
  have hg73 : gC [] [(.rax, 73)] [] (A.envAt r.k g st.data) st2.data 73 = reg st2.data .rax := rfl
  -- the blocks the function holds are kept
  have hkeep : AgreeBlks nb st.data.dmem st2.data.dmem := by
    intro b hb q hq
    have hbl := (how b hb).2.1
    obtain ⟨hmapb, -, -, -, -, -⟩ := hrtA.2.1.1.2.2 b hbl
    rw [hpost.2.2.2.1 _ fun h => ?_]
    · exact hag1 b hb q hq
    · rcases h with h | h | h | h
      · exact hrtA.2.1.1.1 b hbl q hq h
      · exact live_off_stack hpre hnf hbl hq (Iv.scratch_m0 hpre hSc hrsp h)
      · exact h
      · have := hmapb q hq
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
  refine ⟨Iv.rt_callEff hpre hSc hA hbA hlen hm hrsp hrtA hpost.toFree (fun _ h => h.elim),
    (fun c hc => by cases hc), fresh2_none (by omega), (fun q hq => by rw [hal] at hq; cases hq),
    (fun q hq => by rw [hbd] at hq; cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 73)] []) (gC_gok _ _ _ _ _) hcov h))
      (fun h => .inr (.inl h)),
    hP _ _ (fun q hq => by
      show gC [] [(.rax, 73)] [] (A.envAt r.k g st.data) st2.data q = g q
      have h1 : ([(.rax, 73)] : List (Reg64 × Nat)).find? (fun x => x.2 == q) = none := by
        simp [Ne.symm hq]
      unfold gC
      rw [h1]
      rfl) ?_⟩
  rcases hal2.2.1 with ⟨h0, -, hrf⟩ | ⟨h0, hH, -, -⟩
  · exact .inl ⟨hg73.trans h0, hrf⟩
  · obtain ⟨hB2, -⟩ := RtInAt.alloc hpre hB hal2 h0 hk0 hdf2 fun a h => Iv.scratch_m0 hpre hSc hrsp h
    rw [hrdi] at hH hB2
    rw [hg73]
    exact .inr ⟨h0, rtIn_iff.mpr ⟨σ2, hB2⟩, hkeep, hH.1, hH.2.1⟩

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Coll
