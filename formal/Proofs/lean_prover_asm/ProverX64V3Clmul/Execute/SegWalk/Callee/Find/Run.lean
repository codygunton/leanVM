module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Find.Confined
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Dlog.Confined
public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Descend
public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Foot
public import ProverX64V3Clmul.Hints.Find.Miss
import ProverAsm.Heavy

/-!
# `GPow::find` on the segment's machine, proved for a run (x86-64)

`find_E`: `FindE` from `bounded_dlog`'s contract for the same run (`BoundedDlogE`). The walks are `Hints.Find`'s, for any run:
the table and its coarse index are only read, the frame is the call's stack.

- `find_ret`: the return, from the state at `b17` and the step of the segment's machine to it;
- `find_miss`: the call of `bounded_dlog`, its `out` 32 bytes of the frame, the pushes kept.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints ProverX64V3Clmul.Hints.FindProof
open ProverX64V3Clmul.Execute.GPowFind (code b5Offset b17Offset)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' not_isNone_of_isSome scratchRet_iff scratch_iff inRange_num toNat_add_of_lt)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow boundedDlog log2CeilUsize)

public section

variable [Host] {E : RunCfg} {k S : Nat} {σ : RtState} {sa : BitVec 64} {h : SegHdrs} {s : SegMem GPow}
  {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr} {tb : Option GPowHdr} {m0 : MachineData}

/-- What the walk ends in: the return with `find`'s result, or a stop of the run. -/
abbrev FindEnd (E : RunCfg) (S : Nat) (σ : RtState) (sa : BitVec 64) (h : SegHdrs) (s : SegMem GPow) (pg : Nat → BitVec 64)
    (pgt ga : BitVec 64) (n : Nat) (gh : GPowHdr) (tb : Option GPowHdr) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    SegCallPost E.rt (S + findFrame) σ sa h s pg pgt ga n gh tb s (fun _ ↦ False)
      (fun _ m' ↦ OptU32 m' (s.mem.g.findBelow ⟨UInt64.ofBitVec (reg m0 .rsi)⟩ (reg m0 .rdx).toNat)) m0 st.data) ∨ E.Stp st

/-- **The return**, from `b17`: the pops and `findBelow` in EAX:EDX. -/
theorem find_ret (hC : E.Ok) (hp : Placed code k) (O : SegOn E.rt (S + findFrame) σ sa h s pg pgt ga n gh tb m0)
    (hfE : ∀ i < 88, E.Mine (rspOf m0 - 80#64 + BitVec.ofNat 64 i)) {σ2 : RtState} {h2 : SegHdrs} {tb2 : Option GPowHdr}
    {st : MachineState} {r : Option Nat}
    (hs : SegStep E.rt (S + findFrame) σ sa h s pg pgt ga n gh tb (scratch m0 (S + findFrame)) σ2 h2 s tb2 m0 st.data)
    (hat : AtRet k m0 (reg m0 .rdx) (reg m0 .r13) r st) (hlt : ∀ v, r = some v → v < 2 ^ 64)
    (hr : s.mem.g.findBelow ⟨UInt64.ofBitVec (reg m0 .rsi)⟩ (reg m0 .rdx).toNat = r.filter (· < (reg m0 .rdx).toNat)) :
    Eventually E.tr (FindEnd E S σ sa h s pg pgt ga n gh tb m0) st := by
  have hff : findFrame = 80 := rfl
  refine exit17 hp hC (ProverX64V3Clmul.Runtime.StackOk.mono O.rt.1 (by omega)) hfE hat.pc hat.rsp hat.map hat.pushed hat.r13
    fun st' hpc' hrsp' hsv hd hdf hrax hrdx ↦ .done _ (.inl ⟨hpc', hrsp', ?_⟩)
  refine (hs.of_same (m2 := st'.data) fun p ↦ by rw [hd]).post hsv (hdf.trans hat.df) (fun _ hp ↦ .inl hp) ?_
  rw [hr]
  exact optU32_ret hat.rbx hat.rdx hat.al hlt hrax hrdx

/-- **A byte of the call's stack is off the machine's footprint**: mapped, none of the runtime's, none of the blocks'. -/
theorem SegOn.stk_off {rt : Runtime} {T : Nat} {m : MachineData} (O : SegOn rt T σ sa h s pg pgt ga n gh tb m) {p : BitVec 64}
    (hp : scratchRet m T p) : (m.dmem.get? p).isSome ∧ ¬ σ.own p ∧ ¬ Foot sa h s pg pgt ga n gh tb p ∧ ¬ InRegions h.blocks p :=
  ⟨mapped_byte O.rt.1.2.2 hp, O.rt.2.2.2.1 p hp, fun hf ↦ (O.foot hf).2.1 hp,
    fun ⟨b, hb, hin⟩ ↦ (O.foot (.inl ⟨b, mem_segRegions hb, hin⟩)).2.1 hp⟩

/-- **A write of the call's own stack is a step** of the segment's machine, which it leaves. -/
theorem SegOn.stk_step {rt : Runtime} {T : Nat} {m m' : MachineData} (O : SegOn rt T σ sa h s pg pgt ga n gh tb m)
    {X : BitVec 64 → Prop} (hk : Kept m.dmem m'.dmem) (hw : SameOutside m.dmem m'.dmem X) (hX : ∀ p, X p → scratch m T p) :
    SegStep rt T σ sa h s pg pgt ga n gh tb (scratch m T) σ h s tb m m' := by
  have hsr : ∀ p, X p → scratchRet m T p := fun p hp ↦ by
    have := hX p hp
    rw [scratch_iff O.rt.1.1] at this
    rw [scratchRet_iff O.rt.1.1 O.rt.1.2.1]; omega
  exact SegStep.of_writes O.rt.2.1 O.rt.2.2.1 O.rt.2.2.2.2.1 O.held.live hk hw (fun p hp ↦ .inr (hX p hp))
    (fun p hp ↦ (O.stk_off (hsr p hp)).2.1) (fun l hl i hi hp ↦ O.rt.2.2.2.2.2 l hl i hi (hsr _ hp))
    (O.held.agree hk fun p hp ↦ hw p fun h ↦ (O.stk_off (hsr p h)).2.2.1 hp) rfl fun p hp ↦ (O.stk_off (hsr p hp)).1

/-- **A miss of the coarse index**: `bounded_dlog(out, x, log2_ceil_usize(bound))` and its result. -/
theorem find_miss (hC : E.Ok) (hp : Placed code k) (hD : BoundedDlogE E E.rt S)
    (P : SegCallPre E.rt (S + findFrame) σ sa h s pg pgt ga n gh tb m0)
    (hin : SegIn E (S + findFrame) sa h s pg pgt ga n gh m0)
    (hfE : ∀ i < 88, E.Mine (rspOf m0 - 80#64 + BitVec.ofNat 64 i)) {c : Co} {d1 : DataMem} {st : MachineState}
    (hst : In k c (rspOf m0) (reg m0 .rdx) (reg m0 .rsi) (reg m0 .r13) d1 b5Offset st) (hpu : Pushed m0 d1)
    (hs01 : SameOutside m0.dmem d1 (InRange (rspOf m0 - 40#64) 40)) (hk01 : Kept m0.dmem d1)
    (hres : s.mem.g.resolve ⟨UInt64.ofBitVec (reg m0 .rsi)⟩ = none) :
    Eventually E.tr (FindEnd E S σ sa h s pg pgt ga n gh tb m0) st := by
  have O := P.toSegOn
  have hff : findFrame = 80 := rfl
  have hT : S + findFrame ≤ (rspOf m0).toNat := O.rt.1.1
  have htop : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := O.rt.1.2.1
  have h80 : (rspOf m0 - 80#64).toNat = (rspOf m0).toNat - 80 := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 80) (by omega)
  have h40 : (rspOf m0 - 40#64).toNat = (rspOf m0).toNat - 40 := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 40) (by omega)
  have hsr : ∀ p, scratchRet m0 (S + findFrame) p ↔ (rspOf m0).toNat - (S + findFrame) ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat + 8 :=
    fun p ↦ scratchRet_iff hT htop
  have hsc : ∀ p, scratch m0 (S + findFrame) p ↔ (rspOf m0).toNat - (S + findFrame) ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat :=
    fun p ↦ scratch_iff hT
  have hfa : ∀ i < 88, scratchRet m0 (S + findFrame) (rspOf m0 - 80#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [hsr, toNat_add_of_lt (by rw [h80]; omega), h80]; omega
  have hfrnw : NoWrap (rspOf m0 - 80#64) 88 := by unfold NoWrap; rw [h80]; omega
  refine block5 hp hC ⟨fun i hi ↦ hk01 _ (O.stk_off (hfa i hi)).1, hfrnw⟩ hfE hst
    fun st5 hpc5 hret5 hrsp5 hrdi5 hrsi5 hnb5 hrbx5 hr135 hk5 hs5 hdf5 ↦ ?_
  rw [hst.mem] at hk5 hs5
  have hk05 : Kept m0.dmem st5.data.dmem := fun p hm ↦ hk5 p (hk01 p hm)
  have hs05 : SameOutside m0.dmem st5.data.dmem (InRange (rspOf m0 - 80#64) 80) := fun p hn ↦ by
    rw [inRange_num h80 (by omega)] at hn
    exact (hs5 p fun h ↦ hn (by rw [inRange_num h80 (by omega)] at h; omega)).trans
      (hs01 p fun h ↦ hn (by rw [inRange_num h40 (by omega)] at h; omega))
  have hrsp5N : (rspOf st5.data).toNat = (rspOf m0).toNat - 80 := by rw [hrsp5]; exact h80
  have On : SegCallPre E.rt S σ sa h s pg pgt ga n gh tb st5.data :=
    ⟨O.descend (j := findFrame) hrsp5 (hdf5.trans hst.df) hk05 hs05, by have := P.align; omega⟩
  -- `out` is 32 bytes of the frame.
  have hoN : (reg st5.data .rdi).toNat = (rspOf m0).toNat - 72 := by
    rw [hrdi5, toNat_add_of_lt (by rw [h80]; omega), h80]
    omega
  have hoR : ∀ p, InRange (reg st5.data .rdi) 32 p ↔ (rspOf m0).toNat - 72 ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - 40 :=
    fun p ↦ by rw [inRange_num hoN (by omega)]; omega
  have hosr : ∀ p, InRange (reg st5.data .rdi) 32 p → scratchRet m0 (S + findFrame) p := fun p hq ↦ by
    rw [hoR] at hq; rw [hsr]; omega
  have hbase : (rspOf m0 - BitVec.ofNat 64 (S + findFrame)).toNat = (rspOf m0).toNat - (S + findFrame) := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hT
  have hbase5 : (rspOf st5.data - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - 80 - S := by
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega), hrsp5N]
  -- What is off the call's stack is off `out`.
  have hoff : ∀ {x : Region}, Apart x.1 x.2 (rspOf m0 - BitVec.ofNat 64 (S + findFrame)) (S + findFrame + 8) →
      Apart (reg st5.data .rdi) 32 x.1 x.2 := fun {x} ha ↦ by
    unfold Apart at ha ⊢
    rw [hbase] at ha
    rw [hoN]
    omega
  have hok : HeapOk σ st5.data S (reg st5.data .rdi, 32) [] := by
    refine ⟨nofun, fun i hi ↦ hk05 _ (O.stk_off (hosr _ (inRange_off0 hi))).1, ⟨?_, ?_⟩, ?_, fun l hl i hi hq ↦ ?_⟩
    · intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · unfold stackRegion NoWrap; dsimp only; rw [hbase5]; omega
      · rw [List.mem_singleton.1 hr]; unfold NoWrap; dsimp only; omega
    · refine List.Pairwise.cons (fun r hr ↦ ?_) (List.pairwise_singleton _ _)
      rw [List.mem_singleton.1 hr]
      unfold stackRegion Apart; dsimp only; rw [hbase5, hoN]; omega
    · rintro p ⟨r, hr, hq⟩
      rw [List.mem_singleton.1 hr] at hq
      exact (O.stk_off (hosr p hq)).2.1
    · exact O.rt.2.2.2.2.2 l hl i hi (hosr _ hq)
  have hoT : OffTable tb [(reg st5.data .rdi, 32)] := fun r hr ↦ by
    rw [List.mem_singleton.1 hr]
    exact ⟨hoff (x := (_, tableBytes)) O.tableOff.1, fun g hg b hb ↦ hoff (O.tableOff.2 g hg b hb)⟩
  have hspec := hD σ sa h s pg pgt ga n gh tb st5.data ⟨⟨On, hok, hoT, fun r hr ↦ hoff (O.stack r hr),
      fun e he ↦ hoff (x := (e, 16)) (O.emptyStack e he)⟩,
    { hin with stk := fun q hq ↦ hin.stk q (by
        rw [scratchRet_iff (by omega) (by omega), hrsp5N] at hq
        rw [hsr]; omega) },
    fun d q hq ↦ hC.stk d q (hin.stk q (hosr q hq))⟩
  rw [show st5 = ⟨st5.data, Kraken.label! boundedDlogLabel⟩ from by
    obtain ⟨_, _⟩ := st5; exact congrArg (fun q ↦ (⟨_, q⟩ : MachineState)) hpc5]
  refine Eventually.bindR hspec fun st6 h6 ↦ ?_
  rcases h6 with ⟨hpc6, hrsp6, hpost⟩ | hstop
  swap
  · exact .done _ (.inr hstop)
  obtain ⟨σ6, h6, tb6, hsv6, hdf6, hs6, -, htag, hval⟩ := SegStep.of_post hpost
  have hs : SegStep E.rt (S + findFrame) σ sa h s pg pgt ga n gh tb (scratch m0 (S + findFrame)) σ6 h6 s tb6 m0 st6.data := by
    refine (SegStep.trans O.rt.2.2.1 O.held.live (O.stk_step hk05 hs05 fun p hq ↦ by
      rw [inRange_num h80 (by omega)] at hq; rw [hsc]; omega) hs6 rfl fun p hq _ ↦
        ⟨(O.stk_off hq).1, (O.stk_off hq).2.1, (O.stk_off hq).2.2.2⟩).mono ?_
    rintro p (hq | hq | hq)
    · exact hq
    · rw [scratch_iff (by omega), hrsp5N] at hq; rw [hsc]; omega
    · rw [hoR] at hq; rw [hsc]; omega
  have O6 : SegOn E.rt (S + findFrame) σ6 sa h6 s pg pgt ga n gh tb6 { m0 with dmem := st6.data.dmem } :=
    O.of_step (hs.of_same (m2 := { m0 with dmem := st6.data.dmem }) fun _ ↦ rfl) rfl O.df fun p hq hr ↦ by
      obtain ⟨x, hx, -, hca, -⟩ := O.ro hr
      exact not_inRange_of_apart' hca.1 (stack_noWrap O.rt.1) hca.2.1 hx (by
        rw [hsc] at hq; exact (hsr p).2 (by omega))
  -- The pushes and the return address.
  have hag : ∀ p, (rspOf m0).toNat - 40 ≤ p.toNat → p.toNat < (rspOf m0).toNat + 8 → st6.data.dmem.get? p = d1.get? p := by
    intro p h1 h2
    have hps := (hsr p).2 (by omega)
    obtain ⟨hm, hno, hf, hbl⟩ := O.stk_off hps
    refine Eq.trans (hs6.frame.2.2.2.1 p ?_) (hs5 p fun h ↦ by rw [inRange_num h80 (by omega)] at h; omega)
    rintro (ho | (hw | hT6 | hw | hw) | hG | hun)
    · exact hno ho
    · exact hf (.inl (O.held.segW_notOwned hw))
    · exact (O6.stk_off (p := p) hps).2.2.1 (.inr (.inl hT6))
    · rw [scratch_iff (by omega), hrsp5N] at hw; omega
    · rw [hoR] at hw; omega
    · exact hbl hG
    · exact not_isNone_of_isSome (hk05 p hm) hun
  have hpw : ∀ o v, 40 ≤ o → o + 8 ≤ 88 → WordAt d1 (rspOf m0 - 80#64 + BitVec.ofNat 64 o) 8 v →
      WordAt st6.data.dmem (rspOf m0 - 80#64 + BitVec.ofNat 64 o) 8 v := fun o v ho1 ho2 hw ↦ hw.of_agree fun i hi ↦ by
    have e : (rspOf m0 - 80#64 + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 80 + o + i := by
      rw [toNat_add_of_lt (by rw [toNat_add_of_lt (by rw [h80]; omega), h80]; omega), toNat_add_of_lt (by rw [h80]; omega), h80]
    exact hag _ (by rw [e]; omega) (by rw [e]; omega)
  have hpu6 : Pushed m0 st6.data.dmem :=
    ⟨hpw 40 _ (by decide) (by decide) hpu.rbx, hpw 48 _ (by decide) (by decide) hpu.r12,
      hpw 56 _ (by decide) (by decide) hpu.r14, hpw 64 _ (by decide) (by decide) hpu.r15,
      hpw 72 _ (by decide) (by decide) hpu.rbp, fun j hj ↦ by
        have e : (rspOf m0 + BitVec.ofNat 64 j).toNat = (rspOf m0).toNat + j := toNat_add_of_lt (by omega)
        rw [hag _ (by rw [e]; omega) (by rw [e]; omega)]
        exact hpu.ret j hj⟩
  have hmap6 : Mapped st6.data.dmem (rspOf m0 - 80#64) 88 := fun i hi ↦ (O6.stk_off (p := rspOf m0 - 80#64 + BitVec.ofNat 64 i) (hfa i hi)).1
  rw [hrsi5, hnb5, hrdi5] at htag hval
  refine block6 hp hC hfE ⟨hmap6, hfrnw⟩ (hpc6.trans hret5) (by rw [hrsp6, hrsp5]; bv_omega) htag hval
    fun st7 hpc7 hrsp7 hrbx7 hr137 hd7 hdf7 hrdx7 hal7 ↦ ?_
  refine find_ret hC hp O hfE (hs.of_same (m2 := st7.data) fun p ↦ by rw [hd7])
    ⟨hpc7, hrsp7, hrbx7.trans ((hsv6 .rbx rfl).trans hrbx5), hr137.trans ((hsv6 .r13 rfl).trans hr135), hd7 ▸ hmap6, hd7 ▸ hpu6,
      hdf7.trans hdf6, hrdx7, hal7⟩ (fun v hv ↦ ?_) ?_
  · obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp hv
    exact Nat.mod_lt _ (by decide)
  · simp only [GPow.findBelow, hres, Option.orElse_none]

/-- **`GPow::find` meets its contract under a run**, from `bounded_dlog`'s. -/
theorem find_E (hC : E.Ok) (hp : Placed code k) (hD : BoundedDlogE E E.rt S) : FindE E E.rt (S + findFrame) := by
  rintro σ sa h s pg pgt ga n gh tb m0 ⟨⟨P, hrdi, -⟩, hin⟩
  have O := P.toSegOn
  obtain ⟨⟨hrt, hdf, -, -, hg, hinv, ⟨-, hamap, hdis, -, -⟩, -⟩, -⟩ := O.findPre (T := S) P.align hrdi.symm
  have hff : findFrame = 80 := rfl
  have hT : S + findFrame ≤ (rspOf m0).toNat := hrt.1.1
  have htop : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hrt.1.2.1
  have h80 : (rspOf m0 - 80#64).toNat = (rspOf m0).toNat - 80 := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 80) (by omega)
  have hfa : ∀ i < 88, scratchRet m0 (S + findFrame) (rspOf m0 - 80#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [scratchRet_iff hT htop, toNat_add_of_lt (by rw [h80]; omega), h80]; omega
  have hfE : ∀ i < 88, E.Mine (rspOf m0 - 80#64 + BitVec.ofNat 64 i) := fun i hi d ↦ hC.stk d _ (hin.stk _ (hfa i hi))
  show Eventually E.tr (FindEnd E S σ sa h s pg pgt ga n gh tb m0) ⟨m0, Kraken.label! gpowFindLabel⟩
  refine entry (S := S) hp hC hrt.1 hdf hg hinv hamap hdis hfE (fun d i hi ↦ by rw [hrdi]; exact hin.ga d _ (inRange_off0 hi))
    fun st hst hco hrdx hr15 hpu hs01 hk01 ↦ ?_
  have hs1 : SegStep E.rt (S + findFrame) σ sa h s pg pgt ga n gh tb (scratch m0 (S + findFrame)) σ h s tb m0 st.data :=
    O.stk_step hk01 hs01 fun p hq ↦ by
      rw [inRange_num (ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 40) (by omega)) (by omega)] at hq
      rw [scratch_iff hT]; omega
  have hcr : ∀ d, CoRd E (coarseOf gh s.mem.g) d := fun d ↦
    ⟨fun i hi ↦ hin.gblocks d _ ⟨(gh.coarse.tags, s.mem.g.coarse.slots.size), by simp [GPowHdr.blocks, IndexHdr.blocks], inRange_off0 hi⟩,
      fun i hi ↦ hin.gblocks d _ ⟨(gh.coarse.slots, 16 * s.mem.g.coarse.slots.size), by simp [GPowHdr.blocks, IndexHdr.blocks], inRange_off0 hi⟩⟩
  refine outer hp hC hco (hcr _)
    ⟨fun i hi ↦ hk01 _ (O.stk_off (hfa i hi)).1, by unfold NoWrap; rw [h80]; omega⟩ hfE
    (res := s.mem.g.resolve ⟨UInt64.ofBitVec (reg m0 .rsi)⟩) (fun st' r hres hf ↦ ?_) (fun st' hst' hres ↦ ?_)
    64 0 _ st rfl (by decide) hst hrdx hr15 rfl
  · -- A hit in the coarse index.
    refine find_ret (r := some r) hC hp O hfE (hs1.of_same (m2 := st'.data) fun p ↦ by rw [hf.mem])
      ⟨hf.pc, hf.rsp, hf.rbx, hf.r13, hf.mem ▸ fun i hi ↦ hk01 _ (O.stk_off (hfa i hi)).1, hf.mem ▸ hpu, hf.df,
        fun v hv ↦ by cases hv; exact hf.rdx, hf.al⟩
      (fun v hv ↦ by cases hv; exact resolve_lt hinv hres) ?_
    simp only [GPow.findBelow, hres, Option.orElse_some]
  · -- A miss: `bounded_dlog`.
    exact find_miss hC hp hD P hin hfE hst' hpu hs01 hk01 hres

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.find_E

end ProverX64V3Clmul.Execute.SegWalk
