module

public import ProverAsm.Bus.X64.Products.BIN.Chl
public import ProverAsm.Bus.X64.Products.BIN.Values
public import ProverAsm.Bus.X64.Products.R.Call

/-!
# `gkr::prove_products_with`: the binary layer's new point's block

At `BIN.chl` the leaf folds the values into `2944(%rsp)` (`binVals a y`, `fold_values`) and calls
`malloc(24)` for the point `vec![y]`; at `BIN.ml` (RAX the block, ghost 181) the block is null or a
block of 24 bytes the runtime handed out during the call (`NewPt`, as `PointAt` asks of a point's
block of capacity `1`).

- `handed_entry`: a block `malloc` hands out, along the call, handed out since the entry;
- `handed_not_live`: such a block was no live block before the call;
- `chl_ml`: `chl → ml` (`PMl`).
-/

namespace ProverAsm.Bus.X64.Products.R

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open ProverAsm.Statement.Transcript (sampled)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

set_option Elab.async false

@[expose] public section

/-- **A new point's block** of 24 bytes at `p`, at the runtime's `σ`: `PointAt`'s block for capacity
`1`, and none of the `ProverState`'s blocks (the proof's `Vec` `h` read at `240(ps)`). -/
def NewPt [Kraken.Labels] (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat) (sc : Scratches)
    (a : ProductsArgs) (p : BitVec 64) (σ : RtState) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (p, 24) ∈ σ.live ∧ Handed S σ0 σ (a.freed T sc) m0 d p 24 ∧ ¬CallBlk T sc a g d (p, 24) ∧
    ∀ h : TranscriptTier.VecHdr, WordAt d.dmem (reg m0 .rdx + BitVec.ofNat 64 240) 8 h.cap.toNat →
      WordAt d.dmem (reg m0 .rdx + BitVec.ofNat 64 240 + 8#64) 8 h.ptr.toNat →
        (p, 24) ∉ ({ a.ps.heap with proof := h } : TranscriptTier.PsHeap).blocks

/-- **At `BIN.ml`**, the challenge `y` drawn from `sp`: `PR` with the walk from `D - 1` at `[y]` left,
the block (ghost 181) null or new (`NewPt`); `BinL`, `y`'s limbs, the values `binVals a y` at 2944;
the block 8-aligned (`malloc`'s alignment, which the result's `Vec` asks). -/
def PMl [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches) (a : ProductsArgs) (sp : Sponge) (bytes : List UInt8)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PR rt S σ0 m0 T pool wp cell sc a (fromLayer a (a.D - 1) ⟨binVals a (sampled sp).1, [(sampled sp).1]⟩)
      (sampled sp).2 bytes (sampled sp).2 g d
      (fun σ g d => g 181 = 0 ∨ NewPt S σ0 m0 T sc a (g 181) σ g d) ∧
    BinL a g ∧ XLanes (sampled sp).1 178 g ∧ EsAt d.dmem (g 24 + BitVec.ofNat 64 2944) (binVals a (sampled sp).1) ∧
    (g 181).toNat % 8 = 0

end

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **A block `malloc` hands out** (from the runtime at `σ`, along the call) was the runtime's at the
entry, not data memory then, or a block the call may free; off the entry's stack. -/
theorem handed_entry (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {Sr : Nat}
    {σ σ' : RtState} {d1 d2 : MachineData} (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d1)
    (hk0 : Kept m0.dmem d1.dmem) {p : BitVec 64} {n : Nat} (hH : Handed Sr σ σ' (fun _ => False) d1 d2 p n) :
    Handed S σ0 σ' (a.freed T sc) m0 d2 p n := by
  have unm : ∀ x, (d1.dmem.get? x).isNone → Unm m0 x := fun x h => by
    unfold Unm
    cases h0 : m0.dmem.get? x
    · rfl
    · have := hk0 x (by rw [h0]; rfl)
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  refine ⟨hH.1, hH.2.1, fun i hi => ?_⟩
  obtain ⟨h1, h2, -⟩ := hH.2.2 i hi
  have hx : RtMem σ0 T sc.lines m0.dmem (p + BitVec.ofNat 64 i) ∨ InRegions (freedB a) (p + BitVec.ofNat 64 i) := by
    rcases h1 with h | h | h
    · exact hrt.2.2 _ h
    · exact .inl (.inr (.inl (unm _ h)))
    · exact h.elim
  refine ⟨?_, h2, rtMemT_not_stack hpre hx⟩
  rcases hx with (h | h | h) | ⟨r, hr, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · obtain ⟨r, hr, h⟩ := line_blocks h
    exact .inr (.inr ⟨r, List.mem_append_right _ hr, h⟩)
  · exact .inr (.inr ⟨r, List.mem_append_left _ hr, h⟩)

omit [Host] in
/-- **The `ProverState`'s blocks are live**: the proof's, the openings' and each opening's. -/
theorem psHeap_live {σ : RtState} {d : DataMem} {p : BitVec 64} {sp : Sponge} {proof : List UInt8}
    {ops : List (List UInt8)} {h : TranscriptTier.PsHeap} (hP : TranscriptTier.ProverStateAt σ d p sp proof ops h) :
    ∀ b ∈ h.blocks, b ∈ σ.live := by
  obtain ⟨-, hpf, -, hob, hsl, hslots, -⟩ := hP
  intro b hb
  simp only [TranscriptTier.PsHeap.blocks, List.mem_append, List.mem_flatMap] at hb
  rcases hb with (hb | hb) | ⟨s, hs, hb⟩
  · exact (hpf.2.1 b hb).1
  · exact (hob b hb).1
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    exact ((hslots i (hsl ▸ hi) hi).2.1 b hb).1

omit [Host] in
/-- **A block `malloc` hands out was no live block** before the call. -/
theorem handed_not_live {Sr : Nat} {σ σ' : RtState} {d1 d2 : MachineData} {p : BitVec 64} {n : Nat}
    (hH : Handed Sr σ σ' (fun _ => False) d1 d2 p n) (hn : 0 < n) (hla : LiveApart σ d1.dmem) : (p, n) ∉ σ.live :=
  fun hl => by
    rcases (hH.2.2 0 hn).1 with h | h | h
    · exact hla.1 _ hl 0 hn h
    · have := (hla.2.2 _ hl).1 0 hn
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
    · exact h

/-- **`chl → ml`**: the values folded at 2944 (`binVals a y`), the call of `malloc(24)`, back at
`BIN.ml` with its block (ghost 181) null or new (`PMl`). -/
theorem chl_ml (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hmal : MallocSpec rt Sr)
    {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) BIN.chl
      (fun g d => Base m0 g d ∧ PChl rt S σ0 m0 T pool wp cell sc a sp bytes g d) g st)
    (hm : Match (BIN.chl.envAt k g st.data) BIN.wkChl.S0 st1.data)
    (hpc : Stop.Ok (BIN.chl.envAt k g st.data) k st1 (.call "malloc" BIN.ml.i)) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) BIN.ml
      (fun g d => Base m0 g d ∧ PMl rt S σ0 m0 T pool wp cell sc a sp bytes g d)
      (gC [] [(.rax, 181)] [] (BIN.chl.envAt k g st.data) st2.data) st2) st1 := by
  obtain ⟨hσ0, hrsp, hrdi, hw⟩ := BIN.chlCall
  have hok := BIN.callChlMl
  rw [hσ0] at hok
  have hb := hA.p.1
  obtain ⟨hpr, hbl, hy⟩ := hA.p.2
  have hfx := hA.fixed
  have hAs : Std BIN.chl := cut2_std
  have hBs : Std BIN.ml := cut2_std
  let env := BIN.chl.envAt k g st.data
  have hl := hb.loc
  have hr : rspOf st1.data = g 24 - 8#64 := E.rsp_call hAs hm hrsp
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hso1 := hm.sameOutside_within hA.wf hw
  have hR1 : ∀ x, InLim env stk x → scratchRet m0 S x := fun x h =>
    E.stackLim_scratch hpre hS hAs hfx hb (by decide) h
  have hb1 : Base m0 g st1.data := ⟨hm.df.trans hb.df, hb.loc, hb.ret⟩
  have hpr1 := PR.stack hpre hpr hb1 (fun _ _ => rfl) hso1 hk1 hR1
  have h8 : env.regions[8]? = some (g 24, 3072) := by
    rw [show env.regions = BIN.chl.regions g from rfl, hAs.region g (by decide)]; rfl
  /- the values at 2944 -/
  have hv1 : EsAt st1.data.dmem (g 24 + BitVec.ofNat 64 2944) (binVals a (sampled sp).1) :=
    fold_values hm h8 (by have := (rspOf m0).isLt; unfold LocOk at hl; omega) BIN.foldChl hbl.2.2.2.2 hy
  /- the runtime at the call -/
  obtain ⟨σ, hrt, hlive, hpool, hcl, hpsAt, hly, -⟩ := hpr1.rt
  have hσ : PRRt rt S σ0 m0 T pool wp cell sc a bytes (sampled sp).2 (fun _ _ _ => True) σ g st1.data :=
    ⟨hrt, hlive, hpool, hcl, hpsAt, hly, trivial⟩
  have hla := hrt.2.1.1
  have hps := ps_mem (m0 := m0) (a := a)
  have h3 : g 3 = reg m0 .rdx := hfx.regs .rdx
  have hnw3 : (reg m0 .rdx).toNat + 288 ≤ 2 ^ 64 := (region_ok hpre hps).1
  have hreg0 : env.regions[own 0]? = some (g 3, 288) :=
    regions_some (show BIN.chl.rs[own 0]? = some (3, 288) from rfl)
  have hstk : ∀ y, scratch st1.data Sr y → scratchRet m0 S y := fun y hy =>
    (callee_stack hpre hSr hl hr (Nat.lt_of_lt_of_le hy (Nat.le_add_right _ _))).1
  /- the cut's own region, the `ProverState`: off the call's footprint -/
  have hap := BL.rt_apart hpre hS hSr hAs (fun r hr => by
      simp only [BIN.chl, BIN.cutB, cut3, cut2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega) (cut3_task g) hA hpr.task hk1 hr hrt (fun r hr25 b n hbr i hi => by
      have hr26 : r < 26 := (show BIN.chl.rs.length = 26 from rfl) ▸ regions_lt hbr
      obtain rfl : r = 25 := by omega
      rw [show (25 : Nat) = own 0 from rfl, hreg0] at hbr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr)
      rw [h3]
      have hxr : InRange (reg m0 .rdx) 288 (reg m0 .rdx + BitVec.ofNat 64 i) := inRange_add_self hi
      have hreg : InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)])
          (reg m0 .rdx + BitVec.ofNat 64 i) := ⟨_, List.mem_append_left _ hps, hxr⟩
      refine ⟨fun h => ?_, regionsRc_not_stack hpre hreg⟩
      rcases h with h | h | h
      · exact psRc_not_own hpre hrt (.inl hxr) h
      · exact regionsRc_not_stack hpre hreg (hstk _ h)
      · obtain ⟨pv, hP, -, -⟩ := hpsAt
        have hmp := ProverAsm.Transcript.X64Tier.ProverStateAt.mapped hP _ (List.mem_cons_self ..) i hi
        rw [Option.isNone_iff_eq_none.mp h] at hmp
        cases hmp)
  have hgC : ∀ d2 : MachineData, ∀ j, j ≠ 181 → gC [] [(.rax, 181)] [] env d2 j = g j := fun d2 j hj => by
    simp [gC, sv, show (181 == j) = false from by simpa using Ne.symm hj, Sym.eval]
    rfl
  have h24 : (reg st1.data .rdi).toNat = 24 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]; rfl
  refine pcall hpre hS hAs hBs hA hm hpc (hmal σ)
    ⟨callee_rtPreM hpre hSr hl hr hk0 hrt, by rw [h24]; decide, hm.df.trans hb.df⟩
    (σ := []) (res := [(.rax, 181)]) (resM := []) (p := 26) (lim := lims) (clim := [])
    hok (by decide) (by decide) (fun q hq => ?_) (Rc := fun x => RtFoot σ Sr st1.data x ∨ False)
    fun st2 ⟨⟨σ', hal⟩, hdf2⟩ => ?_
  · simp only [show BIN.chl.dirty.tail = [(24, 0, 1)] from rfl, lims, List.append_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact .inr fun x h st2 => .inl (task_dirty (cut3_task g) (cut3_task _) (by decide)
        (hgC st2.data taskG (by decide)) h)
    · exact .inl rfl
    · exact .inl rfl
    · refine .inr fun x ⟨q, hq, b, sz, hrb, h1, h2⟩ _ => .inr (.inr ?_)
      obtain rfl := List.mem_singleton.mp hq
      rw [hreg0] at hrb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
      rw [h3] at h1 h2
      exact ⟨_, hps, (inRange_iff hnw3).mpr ⟨by simp only at h1; omega, by simp only at h2; omega⟩⟩
    · exact .inr fun x ⟨q, hq, b, sz, hrb, _⟩ => by
        obtain rfl := List.mem_singleton.mp hq
        exact absurd (regions_lt (B := BIN.chl) hrb) (by decide)
  have hpost := hal.1
  obtain ⟨hce, hrt2⟩ := rt_callEffE hpre hSr hA hm hr (List.Subset.refl _) hrt hpost (E := fun _ => False)
    (fun _ h => h.elim) (clim := []) (fun _ h => h.elim) (fun _ h => h.elim) (.allocated hrt hk0 hal.2.1)
    (fun r b n hbr i hi h => h.elim (hap r b n hbr i hi) id) (B := BIN.ml) (p := 26)
    (g' := gC [] [(.rax, 181)] [] env st2.data)
  have hkl : KeepsLive σ σ' := by
    intro b hb'
    rcases hal.2 with ⟨-, hl'⟩ | ⟨-, -, -, hl'⟩ <;> rw [hl'] <;> simp [hb']
  let g2 := gC [] [(.rax, 181)] [] env st2.data
  have hg2 := hgC st2.data
  have hb2 : Base m0 g2 st2.data := Base.next (fun j hj => gC_base (by decide) (by decide) hj) hb hdf2
  have e181 : g2 181 = reg st2.data .rax := by simp [g2, gC]
  have hso2 := hpost.2.2.2.1
  have hk2 : Kept st1.data.dmem st2.data.dmem := hpost.1.2
  obtain ⟨hhdr, hlay, hcell⟩ := rtCall_misses hpre hSr hl hr hσ (G := fun _ => False) (fun _ h => h.elim)
    (fun _ h => h.elim) (fun _ h => h.elim)
  /- the block: null, or handed out during the call and no block live before it -/
  have hX : g2 181 = 0 ∨ NewPt S σ0 m0 T sc a (g2 181) σ' g2 st2.data := by
    rw [e181]
    rcases hal.2 with ⟨h0, -⟩ | ⟨-, hH, -, hl'⟩
    · exact .inl h0
    have h24 : (reg st1.data .rdi).toNat = 24 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]; rfl
    rw [h24] at hH hl'
    have hnl := handed_not_live hH (by decide) hla
    refine .inr ⟨by rw [hl']; exact List.mem_cons_self .., handed_entry hpre hrt hk0 hH, fun hcb => ?_,
      fun h w0 w8 hin => ?_⟩
    · /- a block of the call's after it was one before, so live before it -/
      have hcb1 := CallBlk.frame (g := g) (fun j hj => hg2 j (by
        rcases hj with ⟨t, rfl⟩ | hj
        · fin_cases t <;> decide
        · omega)) hso2 hlay hcell hcb
      exact hnl (CallBlk.live (fun t => let ⟨ls, h, _⟩ := hly t; ⟨ls, h⟩) hcl hpool hcb1 (by show 0 < 24; decide))
    · /- the `ProverState`'s blocks: the proof's header kept, so the state's, live before the call -/
      have hso2' : SameOutside st2.data.dmem st1.data.dmem
          (fun x => σ.own x ∨ scratch st1.data Sr x ∨ False ∨ (st1.data.dmem.get? x).isNone) :=
        fun q hq => (hso2 q hq).symm
      have w0' := WordAt.of_sameOutside w0 hso2' fun i hi _ => by
        rw [addr_add]; exact hhdr i (by omega)
      have w8' := WordAt.of_sameOutside w8 hso2' fun i hi _ => by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add, addr_add]; exact hhdr (8 + i) (by omega)
      obtain ⟨pv, hP, -, -⟩ := hpsAt
      obtain ⟨c0, c8, -, -⟩ := hP.2.1.1
      have ecap : h.cap = pv.cap := BitVec.eq_of_toNat_eq (w0'.2.symm.trans c0.2)
      have eptr : h.ptr = pv.ptr := BitVec.eq_of_toNat_eq (w8'.2.symm.trans c8.2)
      have eh : h = pv := by cases h; cases pv; simp_all
      rw [eh] at hin
      exact hnl (psHeap_live hP _ hin)
  refine ⟨hce, fresh2_none (by decide), ps_alias rfl rfl, fun q hq => absurd hq (by
      rw [List.drop_eq_nil_of_le (by simp [BIN.ml, BIN.cutB, cut3, cut2, alignB, constAl, consts_length])]
      exact List.not_mem_nil), hdf2, ?_, ?_, ?_, ?_, ?_⟩
  · exact PR.rtCall (X' := fun σ g d => g 181 = 0 ∨ NewPt S σ0 m0 T sc a (g 181) σ g d) hpre hSr hpr1 hr hb2 (fun j hj => hg2 j (by
      rcases hj with rfl | rfl | ⟨t, rfl⟩ | hj | ⟨hj1, hj2⟩
      · decide
      · decide
      · fin_cases t <;> decide
      · omega
      · interval_cases j <;> decide)) hσ hpost hkl (fun _ h => h.elim) hrt2 hX (fun _ h => h.elim) (fun _ h => h.elim)
  · exact BinL.congr (fun j _ hj => hg2 j (by omega)) hbl
  · exact fun j => by rw [hg2 _ (by have := j.isLt; omega)]; exact hy j
  · rw [hg2 24 (by decide)]
    refine EsAt.keep hv1 hso2 fun i hi hx => ?_
    have hlt : i < 72 := by rw [show (binVals a (sampled sp).1).length = 3 from rfl] at hi; exact hi
    rw [addr_add] at hx
    have hf := hap 8 (g 24) 3072 h8 (2944 + i) (by omega)
    rcases hx with hx | hx | hx | hx
    · exact hf (.inl hx)
    · exact hf (.inr (.inl hx))
    · exact hx
    · exact hf (.inr (.inr hx))
  · -- the block 8-aligned: `malloc(24)`'s alignment, or null
    show (g2 181).toNat % 8 = 0
    rw [e181]
    rcases hal.2 with ⟨h0, -⟩ | ⟨-, -, hal8, -⟩
    · rw [h0]; rfl
    have h24 : (reg st1.data .rdi).toNat = 24 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]; rfl
    rw [h24] at hal8
    exact hal8 3 (by decide) (by decide)

end

end

end ProverAsm.Bus.X64.Products.R
