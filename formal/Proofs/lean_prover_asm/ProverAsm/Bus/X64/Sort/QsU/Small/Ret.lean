module

public import ProverAsm.Bus.X64.Sort.QsU.Small.MgWalks
public import ProverAsm.Bus.X64.Sort.QsU.Facts
import ProverAsm.Runtime.X64.CallRule

/-!
# `small_sort_network`'s end: `memcpy` back and the return

`cr_step`: at `cr` the slice holds `pre` and a sorted permutation of `cur`, so the return ends the function
(`Qs.ret_done`). `cp_step`: at `cpF` the scratch (`spU`, `72(%rsp)`) holds a sorted permutation of `cur`, which
`memcpy`, under its contract, copies to `cur`'s place (`Qs.call_at`), to `cr`.
-/

namespace ProverAsm.Bus.X64.Sort.QsU.Small

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.Qs
open ProverAsm.Bus.X64.Sort.QsU (F jt Le cut_rs0 cut_dirty' got_regOk base_got)
open ProverAsm.Bus.X64.Sort.QsL (σOf limOf)
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open ProverAsm.Runtime.LibcWitness (LiveApart.kept GotSlots.frame)
open ProverX64V3Clmul.Std.UsizeLt4

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (xs : List Nat) (m0 : MachineData)

/-- At the return: the slice `pre ++ Y`, `Y` a sorted permutation of `cur`. -/
def PCr (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ ∃ σc pre cur Y, RtNow 8 rt S σ xs m0 σc d ∧ ElemsAt UsizeAt 8 d.dmem (reg m0 .rdi) (pre ++ Y) ∧
    (pre ++ cur).Perm xs ∧ Model.Sort.Done Le pre cur ∧ Y.Perm cur ∧ Y.Pairwise Le

/-- The scratch, `72(%rsp)` with the whole frame. -/
def spU : BitVec 64 := rspOf m0 - BitVec.ofNat 64 304

/-- Before `memcpy`: `pre` in place, the scratch `W` a sorted permutation of `cur` (at ghost 20, its length ghost 21). -/
def PCp (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ ∃ σc pre cur W, RtNow 8 rt S σ xs m0 σc d ∧ ElemsAt UsizeAt 8 d.dmem (reg m0 .rdi) pre ∧
    ElemsAt UsizeAt 8 d.dmem (spU m0) W ∧ (pre ++ cur).Perm xs ∧ Model.Sort.Done Le pre cur ∧ W.Perm cur ∧ W.Pairwise Le ∧
    g 20 = off (reg m0 .rdi) (8 * pre.length) ∧ g 21 = BitVec.ofNat 64 cur.length ∧ cur.length ≤ 32

end

/-- Elements moved: their bytes at `a'` in `d'` those at `a` in `d`. -/
theorem ElemsAt.move {α : Type} {At : DataMem → BitVec 64 → α → Prop} {sz : Nat} (hm : Moves At sz)
    {d d' : DataMem} {a a' : BitVec 64} {ys : List α} (h : ElemsAt At sz d a ys)
    (he : ∀ i < sz * ys.length, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    ElemsAt At sz d' a' ys := fun i hi =>
  hm _ _ _ _ _ (h i hi) fun t ht => by
    rw [off, off, addr_add, addr_add]
    exact he _ (by have := Nat.mul_le_mul_left sz (show i + 1 ≤ ys.length by omega); rw [Nat.mul_succ] at this; omega)

theorem ev_shl3 [Kraken.Labels] {E : Env} {a : Sym} {y : Nat} (ha : a.eval E = BitVec.ofNat 64 y)
    (hy : 8 * y < 2 ^ 64) : (Sym.bin .shl .W64 a (.lit 3)).eval E = BitVec.ofNat 64 (8 * y) := by
  show BinOp.apply .shl .W64 (a.eval E) (BitVec.ofNat 64 3) = _
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, shiftCount, shiftMask, Width.bits, BitVec.setWidth_eq,
    BitVec.toNat_ofNat]
  rw [ha, show (BitVec.setWidth 8 3#64).toNat &&& 63 = 3 by decide, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : y < 2 ^ 64)]
  congr 1
  omega

section
variable [Host] {k : Nat} {rt : Runtime} {S L : Nat} {σ : RtState} {xs : List Nat} {m0 : MachineData}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **The return**: the function's end. -/
theorem cr_step (hp : Placed code k) (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S)
    (hA : AtQ 8 F k S σ xs m0 cr (PCr rt S σ xs m0) g st) :
    Eventually (step1 Host.exe) (DonePS NoStop UsizeAt 8 Le rt S σ xs m0) st := by
  obtain ⟨hdf, σc, pre, cur, Y, hrt, hv, hperm, hdone, hYp, hYs⟩ := hA.p
  refine At2.walk hp hA (cuts := cutsN) (jt := jt) wCr ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hw : writesWithin wCr.S0 (limOf cr) = true := by
    have h := okCrRet
    simp only [exitOk, Bool.and_eq_true] at h
    exact h.2
  have hl0 : ∀ q ∈ limOf cr, q.1 = 0 ∧ q.2.2 ≤ F := fun q hq => by
    rw [show limOf cr = [(0, 0, F)] from rfl, List.mem_singleton] at hq
    subst hq
    exact ⟨rfl, le_rfl⟩
  obtain ⟨-, -, hrtf⟩ := leaf_so hpre hS hA cut_rs0 cut_dirty' hm hw fun q hq => .inl (hl0 q hq)
  have hlen : (pre ++ Y).length = xs.length := by
    simpa using (((List.Perm.refl pre).append hYp).trans hperm).length_eq
  have hv' := leaf_keep usizeAt_local hpre hS hA cut_rs0 hm hw hl0 hlen hv
  exact .done _ (ret_done hA hm hpc okCrRet (hrtf hrt) hv' hperm hdone hYp hYs ((Coarsen.df_leaf hm).trans hdf))

/-- **`memcpy` back**: the scratch's sorted permutation of `cur` to `cur`'s place, at `cr`. -/
theorem cp_step (hp : Placed code k) (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S) {Sc : Nat} (hcpy : MemcpySpec rt Sc)
    (hSc : Sc + F ≤ S) (hA : AtQ 8 F k S σ xs m0 cpF (PCp rt S σ xs m0) g st) :
    Eventually (step1 Host.exe)
      (fun st2 => (∃ g', AtQ 8 F k S σ xs m0 cr (PCr rt S σ xs m0) g' st2) ∨ NoStop st2) st := by
  obtain ⟨hdf, σc, pre, cur, W, hrt, hv, hW, hperm, hdone, hWp, hWs, e20, e21, h32⟩ := hA.p
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hpre.1.1.1.1.2.1
  have hend := slice_end hpre.1.1
  have hFv : F = 384 := rfl
  have hlen : pre.length + cur.length = xs.length := by simpa using hperm.length_eq
  refine At2.walk hp hA (cuts := cutsN) (jt := jt) wCpF ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  set E := cpF.envAt k g st.data with hE
  obtain ⟨rdi, rsi, rdx, rsp⟩ := regsCpF
  have hl : LimOk 8 F xs m0 cpF g (limOf cpF) := fun q hq => .inl (by
    rw [show limOf cpF = [(0, 0, F)] from rfl, List.mem_singleton] at hq
    subst hq
    exact ⟨rfl, le_rfl⟩)
  have hw := ww_of_callOk2 okCpFCr
  obtain ⟨-, hk1, hrtf⟩ := leaf_so hpre hS hA cut_rs0 cut_dirty' hm hw hl
  have hrt1 := hrtf hrt
  have hk01 : KeptRel (rtRel σ.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have b17 := base_fr hA
  have hF : (rspOf m0 - BitVec.ofNat 64 F).toNat = (rspOf m0).toNat - 384 := rsp_sub (by omega)
  have hE0 : E.base 0 = rspOf m0 - BitVec.ofNat 64 F := by
    rw [Env.base_eq (show E.regions[0]? = some (g 17, F + 8) from rfl), b17]
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 F := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ rsp]
    show E.base 0 + BitVec.ofInt 64 0 = _
    rw [hE0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have v21 : (Sym.var 21).eval E = BitVec.ofNat 64 cur.length := e21
  have hdi : reg st1.data .rdi = off (reg m0 .rdi) (8 * pre.length) := (hm.regs .rdi _ rdi).trans e20
  have hsi : reg st1.data .rsi = spU m0 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ rsi]
    show E.base 0 + BitVec.ofInt 64 80 = _
    apply BitVec.eq_of_toNat_eq
    rw [hE0, spU, rsp_sub (by omega), show BitVec.ofInt 64 80 = BitVec.ofNat 64 80 from rfl,
      toNat_add_ofNat _ _ (by rw [hF]; omega), hF]
    omega
  have hdx : (reg st1.data .rdx).toNat = 8 * cur.length := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ rdx, ev_shl3 v21 (by omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  have hS' : Sc + F ≤ S := hSc
  have hrp1 := hrt1.rtPre hpre hk01 hrsp hS'
  have hrp0 := hrt1.rtPre hpre hk01 hrsp (S' := 0) (by omega)
  have hreg := hrt1.region hpre hrsp hS' (j := pre.length) (n := cur.length) (by omega)
  set dst := off (reg m0 .rdi) (8 * pre.length) with hdst
  have tdst : dst.toNat = (reg m0 .rdi).toNat + 8 * pre.length := toNat_add_ofNat _ _ (by omega)
  have tsp : (spU m0).toNat = (rspOf m0).toNat - 304 := rsp_sub (by omega)
  -- a byte of the slice
  have sl_of : ∀ i < 8 * cur.length, Sl 8 xs m0 (dst + BitVec.ofNat 64 i) := fun i hi => by
    unfold Sl
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega), tdst]
    omega
  -- the leaf writes the return address's slot only: the scratch and the slice kept
  have hso1 := hm.sameOutside_within hA.wf wwCpF
  have keep1 : ∀ a : BitVec 64, ¬InLim E [(0, 0, 8)] a → st1.data.dmem.get? a = st.data.dmem.get? a := hso1
  have nfr : ∀ a : BitVec 64, InLim E [(0, 0, 8)] a → a.toNat < (rspOf m0).toNat - F + 8 ∧
      (rspOf m0).toNat - F ≤ a.toNat := fun a h => by
    obtain ⟨q, hq, b, n, hb, h1, h2⟩ := h
    rw [List.mem_singleton] at hq
    subst hq
    have hb' : E.regions[0]? = some (g 17, F + 8) := rfl
    rw [hb'] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    rw [b17, hF] at h1 h2
    dsimp only at h1 h2
    omega
  have hv1 : ElemsAt UsizeAt 8 st1.data.dmem (reg m0 .rdi) pre := ElemsAt.of_eq usizeAt_local hv fun t ht =>
    keep1 _ fun h => by
      have := nfr _ h
      have hs : Sl 8 xs m0 (reg m0 .rdi + BitVec.ofNat 64 t) := by
        unfold Sl
        rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
        omega
      exact (sl_byte hpre hs).2.2 (by
        unfold scratchRet
        rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
        omega)
  have hW1 : ElemsAt UsizeAt 8 st1.data.dmem (spU m0) W := ElemsAt.of_eq usizeAt_local hW fun t ht => by
    have hWl : W.length = cur.length := hWp.length_eq
    refine keep1 _ fun h => ?_
    have := nfr _ h
    rw [toNat_add_ofNat _ _ (by omega), tsp] at this
    omega
  have hWl : W.length = cur.length := hWp.length_eq
  -- the stack below the frame: mapped
  have src_map : ∀ i < 8 * cur.length, (st1.data.dmem.get? (spU m0 + BitVec.ofNat 64 i)).isSome := fun i hi => by
    refine (fun h => hk01.getRt (stack_byte hpre h).1 (stack_byte hpre h).2) ?_
    unfold scratchRet
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega), tsp]
    omega
  have hoff := (slice_facts hpre.1.1).1
  unfold OffStack NoWrap Apart at hoff
  rw [rsp_sub hS0] at hoff
  have hPc : MemcpyPre st1.data ∧ StackOk st1.data Sc ∧ DataRule rt (CopyMem Sc st1.data) st1.data := by
    refine ⟨?_, hrp1.1, .of_rt (.of_sub (pre_align hpre.1.1) hrsp (by decide) ((Coarsen.df_leaf hm).trans hdf)) hrp1
      fun q hq => ?_⟩
    swap
    · rw [hdi, hdx] at hq
      obtain ⟨i, hi, rfl⟩ := inRange_elim' hq
      exact hreg.2.1 i hi
    simp only [MemcpyPre, hdi, hsi, hdx]
    refine ⟨hrp0.1, fun i hi => hk01.getRt (sl_byte hpre (sl_of i hi)).1 (sl_byte hpre (sl_of i hi)).2.1, src_map, hreg.1.1, ?_, ?_, ?_⟩
    · unfold NoWrap; rw [tsp]; omega
    · unfold Apart; rw [tdst, tsp]; omega
    · unfold Apart; rw [tdst, hrsp, hF]; omega
  -- what `memcpy` writes: `cur`'s place
  let G : BitVec 64 → Prop := InRange dst (8 * cur.length)
  have hGsl : ∀ a, G a → Sl 8 xs m0 a := fun a h => by
    obtain ⟨i, hi, rfl⟩ := inRange_elim' h
    exact sl_of i hi
  have hGown : ∀ a, G a → ¬σc.own a := fun a h => by
    obtain ⟨i, hi, rfl⟩ := inRange_elim' h
    exact hreg.2.1 i hi
  have hGgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬G (gotAddr l + BitVec.ofNat 64 i) := fun l hl i hi h =>
    (got_off hpre l hl i hi).2 (hGsl _ h)
  refine Eventually.mono (call_at (B := cr) (P' := PCr rt S σ xs m0) (G := G) hpre hS hS' hA cut_rs0 cut_dirty'
    (fun r hr b n hb => ?_) hrt rfl rfl (fun _ _ q hq => by cases hq) rfl hm hrsp hpc
    (Pc := fun m => MemcpyPre m ∧ StackOk m Sc ∧ DataRule rt (CopyMem Sc m) m)
    (Qc := fun m m' => UpToScratch Sc MemcpyPost m m' ∧ m'.df = false)
    (fun m hm => (hcpy m hm).mono fun _ h => .inl h) hPc rfl okCpFCr hl (fun a h => .inl (hGsl a h))
    (fun r b n hr hb i hi h => ?_) (fun a h => by obtain ⟨q, hq, -⟩ := h; cases hq)
    (fun d2 ⟨⟨⟨d, hpost, hso⟩, hkept⟩, hdf2⟩ => ?_) (fun d2 σc' hq2 hrt2 _ hdf2 => ?_)) fun st2 h => h
  · -- the GOT slot
    match r, hr, hb with
    | 1, _, hb =>
      rw [Cut.regions_get, show cpF.rs[1]? = some (18, 8) from rfl, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [base_got hA rfl rfl]
      exact got_regOk hpre (by decide)
    | r + 2, _, hb => rw [Cut.regions_get, show cpF.rs[r + 2]? = none from rfl] at hb; cases hb
  · -- the frame is none of `cur`'s place
    rcases hb with hb | rfl
    · cases hb
    · rw [Cut.regions_get, show cpF.rs[0]? = some (17, F + 8) from rfl, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      refine absurd ?_ (sl_byte hpre (hGsl _ h)).2.2
      unfold scratchRet
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by rw [b17, hF]; omega), b17, hF]
      omega
  · -- `memcpy`'s return as `RtPost`
    have hchg : ∀ p, ¬scratch st1.data Sc p → ¬G p → d2.dmem.get? p = st1.data.dmem.get? p := fun p h1 h2 =>
      (hso p h1).trans (hpost.2.2.1 p (by simpa only [hdi, hdx] using h2))
    refine ⟨σc, ⟨⟨hpost.2.2.2.1, fun p _ h => hkept p h⟩, rt.inv_frame σc _ _ hrt1.1 fun p ho => hchg p
      (fun h => hrp1.2.2.2.1 p (scratch_scratchRet' h) ho) (fun h => hGown p h ho), LiveApart.kept hrt1.2.1 hkept,
      fun p hp => hchg p (fun h => hp (.inr (.inl h))) (fun h => hp (.inr (.inr (.inl h)))), fun p h => .inl h,
      GotSlots.frame hrt1.2.2.2.2.1 fun l hl i hi => hchg _ (fun h => hrp1.2.2.2.2.2 l hl i hi
        (scratch_scratchRet' h)) (hGgot l hl i hi), rfl, rfl⟩, rfl, hGown, hdf2⟩
  · -- the slice after the copy
    obtain ⟨⟨⟨d, hpost, hso⟩, hkept⟩, -⟩ := hq2
    have nsc : ∀ a, Sl 8 xs m0 a → ¬scratch st1.data Sc a := fun a ha h =>
      (sl_byte hpre ha).2.2 (scratchRet_sub hpre hrsp hS' (scratch_scratchRet' h)).1
    refine ⟨hdf2, σc', pre, cur, W, hrt2, ElemsAt.append.mpr ⟨ElemsAt.of_eq usizeAt_local hv1 fun t ht => ?_, ?_⟩,
      hperm, hdone, hWp, hWs⟩
    · have hs : Sl 8 xs m0 (reg m0 .rdi + BitVec.ofNat 64 t) := by
        unfold Sl
        rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
        omega
      rw [hso _ (nsc _ hs)]
      refine hpost.2.2.1 _ fun h => ?_
      simp only [hdi, hdx] at h
      have e1 : (reg m0 .rdi + BitVec.ofNat 64 t).toNat = (reg m0 .rdi).toNat + t := toNat_add_ofNat _ _ (by omega)
      rw [inRange_iff (by omega)] at h
      omega
    · refine ElemsAt.move usizeAt_moves hW1 fun i hi => ?_
      rw [hWl] at hi
      rw [hso _ (nsc _ (sl_of i hi))]
      have hb := hpost.2.1 i (by simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range, hdx]; exact hi)
      simp only [hdi, hsi, NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range] at hb
      rw [hb]
      have := src_map i hi
      revert this
      cases st1.data.dmem.get? (spU m0 + BitVec.ofNat 64 i) <;> simp

end

end

end ProverAsm.Bus.X64.Sort.QsU.Small
