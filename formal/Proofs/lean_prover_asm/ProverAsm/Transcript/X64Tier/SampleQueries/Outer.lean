module

public import ProverAsm.Transcript.X64Tier.SampleQueries.Facts
public import ProverAsm.Transcript.X64Tier.Callees

/-!
# `sample_queries_ordered`'s outer loop

- `edgeO`: from the outer head, one challenge in the frame: the waiting one copied (`edgeO_copy`), or `duplex` called
  (`edgeO_dup`).
- `edgeD`: from there to the inner head, the challenge's limbs and a zero limb in the frame, no position of it out.
-/

namespace ProverAsm.Transcript.X64Tier.SampleQueries

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime
open ProverAsm.Statement.Commit (UsizeAt)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Whir.WhirSampleQueriesOrdered
open ProverAsm.Model.Whir.Recursive (window)
open LeanVM.Protocol.Compile LeanVM.Parameters LeanVM.Semantics

set_option Elab.async false

public section

/-! ## The writes of the walks before the inner loop -/

section
variable [Kraken.Labels] {N : Nat} {m0 : MachineData} {g : Nat → BitVec 64}

/-- A byte that a walk before the inner loop writes. -/
theorem lim_base (hl : QNums N m0 g) (hdi : g Reg64.rdi.idx = reg m0 .rdi) (hsi : g Reg64.rsi.idx = reg m0 .rsi)
    {c : Cut} (hrs : c.rs = baseRs) {d : MachineData} {ret : BitVec 64} {lim : List (Nat × Nat × Nat)}
    (hlim : lim.all (fun q ↦ (q.1 == 0 && decide (q.2.2 ≤ 176)) || (q.1 == 1 && decide (q.2.2 ≤ 24)) ||
      (q.1 == 2 && decide (q.2.2 ≤ 240)) || (q.1 == 4 && decide (q.2.2 ≤ 8))) = true)
    (h4 : ∀ q ∈ lim, q.1 ≠ 4) {a : BitVec 64} (ha : InLim (c.env g d ret) lim a) : Low N m0 a := by
  have hreg := regions_base (c := c) hrs (g := g) (d := d) (ret := ret)
  have := inLim_num (env := c.env g d ret) (f := g 17) (o := reg m0 .rdi) (p := reg m0 .rsi) (e := 0)
    (by rw [hreg]; rfl) (by rw [hreg, hdi]; rfl) (by rw [hreg, hsi]; rfl) (by rw [hreg]; intro x hx; cases hx)
    hlim ha
  refine low_of hl ?_
  rcases this with h | h | h | ⟨⟨q, hq, h⟩, -⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · exact absurd h (h4 q hq)

end

section
variable [Host] {k : Nat} {rt : Runtime} {Sm N D : Nat} {σ : RtState} {sp : Sponge} {pf : List UInt8}
  {os : List (List UInt8)} {ph : PsHeap} {m0 : MachineData}

/-! ## A challenge -/

/-- **The waiting challenge copied.** -/
theorem edgeO_copy (h : CallPre rt N σ sp pf os ph D m0) (hN : frameSize ≤ N) {g : Nat → BitVec 64}
    {st st' : MachineState}
    (hA : At2 k m0 frameSize (OutQ N σ m0) Hh hO (PO rt Sm N σ sp pf D m0) g st (rtRel σ.own))
    (hm : Match (hO.envAt k g st.data) wO.S1 st'.data)
    (hc : (hO.envAt k g st.data).load 2 0 8 = BitVec.ofNat 64 1) (hpc : st'.pc = Host.addrOf (k + 79)) :
    ∃ g', At2 k m0 frameSize (OutQ N σ m0) Hh dC (PD rt Sm N σ sp pf D m0) g' st' (rtRel σ.own) ∧
      g' 28 = g 28 := by
  obtain ⟨hcst, f, out, s, ho, hfs⟩ := hA.p
  have hreg : (hO.envAt k g st.data).regions = _ := regions_base (c := hO.toCut) rfl
  have hdi : g Reg64.rdi.idx = reg m0 .rdi := hA.fixed.regs .rdi
  have hsi : g Reg64.rsi.idx = reg m0 .rsi := hA.fixed.regs .rsi
  have hl := qnums h hN hcst.mal hcst.ne hA.fixed.base
  have hb0 : (hO.envAt k g st.data).regions[0]? = some (g 17, 184) := by rw [hreg]; rfl
  have hb2 : (hO.envAt k g st.data).regions[2]? = some (reg m0 .rsi, 240) := by rw [hreg, hsi]; rfl
  have hlt : (g 28).toNat < nOf m0 := ho.len ▸ ho.lt
  rw [SampleVec.load_tagOf (by rw [Env.base_eq hb2]; exact hfs)] at hc
  obtain ⟨c, hgr⟩ : ∃ c, s.ground = some c := by
    cases hg : s.ground with
    | none => rw [SampleVec.tagOf, hg] at hc; exact absurd hc (by decide)
    | some c => exact ⟨c, rfl⟩
  obtain ⟨hch, hfs'⟩ := ground_taken hm hb2 hfs hgr ok_wO.2.2.2.1 ok_wO.2.2.2.2
  have hlen : (sampled s).1.toBytes.length = 24 := NativeProver.Transcript.length_toBytes _
  have hel := copy24_at hm hb0 (o := 40) (by omega) hlen hch ok_wO.2.2.1
  have hso := hm.sameOutside_within hA.wf (SampleVec.edgeOkF_writes ok_wO.1)
  have hk := hm.kept_ro hA.wf
  have hV : ∀ a, InLim (hO.envAt k g st.data) limT a → Low N m0 a ∨ El (g 21) (g 28).toNat a := fun a ha ↦
    .inl (lim_base hl hdi hsi (c := hO.toCut) rfl (by decide) (by decide) ha)
  have hg' : gOf [] (hO.envAt k g st.data) = g := rfl
  refine ⟨gOf [] (hO.envAt k g st.data), ?_, rfl⟩
  refine hA.nextF (H' := Hh) (P' := PD rt Sm N σ sp pf D m0) (B := dC) hm hpc ok_wO.1
    (fresh2_none (Nat.le_of_eq rfl)) (fun q hq ↦ by cases hq) (bounds_align h rfl rfl (by rw [hg']; exact hl))
    (fun a ha ↦ ha.elim (fun ha ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_wO.2.1 ha)) .inr) ?_
  rw [hg']
  exact ⟨hcst.step hl hN hk hm.df hso hlt hV fun _ _ ↦ rfl, f, out, s,
    ⟨ho.len, ho.lt, ho.fuel, ho.small, ho.el.keep hl (Nat.le_of_eq ho.len) (Nat.le_of_lt hlt) hso hV, ho.drv⟩,
    hfs', hel⟩

/-- **No challenge waits**: `duplex(32(%rsp), ch)`. -/
theorem edgeO_dup (h : CallPre rt N σ sp pf os ph D m0) (hSm : Sm + frameSize ≤ N) (hD : DuplexSpec)
    (hND : duplexStack + frameSize ≤ N) {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 frameSize (OutQ N σ m0) Hh hO (PO rt Sm N σ sp pf D m0) g st (rtRel σ.own))
    (hm : Match (hO.envAt k g st.data) wO.S0 st1.data)
    (hc : (hO.envAt k g st.data).load 2 0 8 ≠ BitVec.ofNat 64 1)
    (hpc : Stop.Ok (hO.envAt k g st.data) k st1
      (.call "_RNvMs_CsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmulNtB4_15FiatShamirState6duplex" 79)) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k m0 frameSize (OutQ N σ m0) Hh dC (PD rt Sm N σ sp pf D m0) g' st' (rtRel σ.own) ∧
        g' 28 = g 28) st1 := by
  have hN : frameSize ≤ N := by omega
  obtain ⟨hcst, f, out, s, ho, hfs⟩ := hA.p
  have hmal := hcst.mal
  have hne := hcst.ne
  have hreg : (hO.envAt k g st.data).regions = _ := regions_base (c := hO.toCut) rfl
  have hdi : g Reg64.rdi.idx = reg m0 .rdi := hA.fixed.regs .rdi
  have hsi : g Reg64.rsi.idx = reg m0 .rsi := hA.fixed.regs .rsi
  have hl := qnums h hN hmal hne hA.fixed.base
  have hb0 : (hO.envAt k g st.data).regions[0]? = some (g 17, 184) := by rw [hreg]; rfl
  have hb2 : (hO.envAt k g st.data).regions[2]? = some (reg m0 .rsi, 240) := by rw [hreg, hsi]; rfl
  have hlt : (g 28).toNat < nOf m0 := ho.len ▸ ho.lt
  rw [SampleVec.load_tagOf (by rw [Env.base_eq hb2]; exact hfs)] at hc
  have hgr : s.ground = none := by
    cases hg : s.ground with
    | none => rfl
    | some c => exact absurd (by rw [SampleVec.tagOf, hg]; rfl) hc
  have hfs1 := fsAt_untagged hm hb2 hfs hgr ok_wO_dup.2.2.2.2.2.2.1 ok_wO_dup.2.2.2.2.2.2.2
  have hso := hm.sameOutside_within hA.wf ok_wO_dup.2.1
  have hk := hm.kept_ro hA.wf
  have hV : ∀ a, InLim (hO.envAt k g st.data) limT a → Low N m0 a ∨ El (g 21) (g 28).toNat a := fun a ha ↦
    .inl (lim_base hl hdi hsi (c := hO.toCut) rfl (by decide) (by decide) ha)
  have hcst1 := hcst.step (g' := g) hl hN hk hm.df hso hlt hV fun _ _ ↦ rfl
  have hmal1 := hcst1.mal
  have hel1 := ho.el.keep hl (Nat.le_of_eq ho.len) (Nat.le_of_lt hlt) hso hV
  have hrsp1 : rspOf st1.data = g 17 := by
    rw [show rspOf st1.data = _ from (hm.regs .rsp (.ptr 0 0) ok_wO_dup.2.2.2.2.2.1).trans
      (eval_ptr (sz := 184) hb0 0)]
    exact BitVec.add_zero _
  have hrsi1 : reg st1.data .rsi = reg m0 .rsi := by
    rw [show reg st1.data .rsi = _ from (hm.regs .rsi (.ptr 2 0) ok_wO_dup.2.2.2.2.1).trans
      (eval_ptr (sz := 240) hb2 0), BitVec.add_zero]
  have hrdi1 : reg st1.data .rdi = g 17 + BitVec.ofNat 64 40 :=
    (hm.regs .rdi (.ptr 0 40) ok_wO_dup.2.2.2.1).trans (eval_ptr (sz := 184) hb0 40)
  have hDS : duplexStack = 296 := rfl
  have hF := hl.f
  have hR8 := hl.pre.r8
  have hRN := hl.pre.hN
  have hsN := hl.s
  rw [hDS] at hND
  simp only [frameSize] at hND hSm
  have hS296 : (g 17 - BitVec.ofNat 64 296).toNat = (g 17).toNat - 296 := by
    rw [toNat_sub_of_le _ _ (by simp; omega)]
    simp
  have h40 : (g 17 + BitVec.ofNat 64 40).toNat = (g 17).toNat + 40 := toNat_add_ofNat _ _ (by omega)
  have hpre : DuplexPre s st1.data := by
    simp only [DuplexPre, hrsi1, hrdi1, stackRegion, hrsp1]
    refine ⟨hm.df.trans hmal.df, ⟨by rw [hrsp1, hDS]; omega, by rw [hrsp1]; omega,
      fun i hi ↦ ?_⟩, ?_, hfs1, fun i hi ↦ ?_, ?_⟩
    · rw [hrsp1, hDS]
      rw [hDS] at hi
      have := h.base.stackOk.2.2 (N - 472 + i) (by omega)
      have e : rspOf m0 - BitVec.ofNat 64 N + BitVec.ofNat 64 (N - 472 + i) =
          g 17 - BitVec.ofNat 64 296 + BitVec.ofNat 64 i := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat _ _ (by rw [hsN]; omega), hsN,
          toNat_add_ofNat _ _ (by rw [hS296]; omega), hS296]
        omega
      have hnS : ¬σ.own (rspOf m0 - BitVec.ofNat 64 N + BitVec.ofNat 64 (N - 472 + i)) :=
        h.base.rtPre.2.2.2.1 _ (by
          unfold scratchRet InRange
          rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          omega)
      rw [e] at hnS
      exact (hA.kept.trans hk).getRt hnS (e ▸ this)
    · have hrc := h.base.rc
      have hrcl : ProverAsm.Statement.Keccak.rcBytes.length = 192 := rfl
      intro i hi
      have hi' : i < 192 := hrcl ▸ hi
      have hin : InRange rcAddr rcSize (rcAddr + BitVec.ofNat 64 i) := ProverAsm.Commit.X64.inRange_add _ hi'
      have hsol : NewVec.Solid σ m0 rcAddr 192 :=
        ⟨by decide, by unfold NoWrap; exact hl.pre.rcNw, fun j hj ↦
          ⟨by rw [hrc j (hrcl ▸ hj)]; rfl, h.base.own_rc (ProverAsm.Commit.X64.inRange_add _ hj)⟩⟩
      have hnW := NewVec.notW_of_solid h.base hN hmal1 hne hsol
          (by unfold Apart; rw [hsN]; have := hl.pre.rc; omega)
          (by unfold Apart; have := hl.pre.outRc; omega)
          (by unfold Apart; have := hl.pre.rcPs; simp only [stateSize]; omega) hi'
      rw [NewVec.Mal.same hmal1 (by simp only [frameSize]; omega) hRN (h.base.own_rc hin)
        (by rw [hrc i hi]; rfl) hnW]
      exact hrc i hi
    · rw [addr_add]
      simp only [scalarSize] at hi
      exact hm.get?_some_ro hA.wf hb0 (by omega)
    · have := hl.pre.rc
      have := hl.pre.rcNw
      have := hl.pre.ps
      have := hl.pre.psNw
      have := hl.pre.rcPs
      refine disjoint4_iff.mpr ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [NoWrap, Apart, hDS, hS296, h40, rcSize, stateSize, scalarSize] <;> omega
  -- `duplex`'s writes: the state, its output in the frame, its stack below the frame.
  have hDW : ∀ a, (InRange (reg m0 .rsi) stateSize a ∨
      InRange (g 17 + BitVec.ofNat 64 40) scalarSize a ∨ scratch st1.data duplexStack a) → Low N m0 a := fun a ha ↦ by
    unfold Low
    rcases ha with ha | ha | ha
    · rw [inRange_iff (by have := hl.pre.psNw; simp only [stateSize]; omega)] at ha
      simp only [stateSize] at ha
      omega
    · rw [inRange_iff (by rw [h40]; simp only [scalarSize]; omega), h40] at ha
      simp only [scalarSize] at ha
      omega
    · unfold scratch at ha
      rw [hrsp1, hDS, inRange_iff (by rw [hS296]; omega), hS296] at ha
      omega
  have hg' : ∀ d2 : MachineData, gC [] [] [] (hO.envAt k g st.data) d2 = g := fun d2 ↦
    funext fun j ↦ (gC_gok [] [] [] _ d2 j (by simp [exOf])).trans rfl
  refine (At2.call (B := dC) (H' := Hh) (P' := PD rt Sm N σ sp pf D m0) hA hm hpc (hD s) hpre rfl
    (σ := []) (res := []) (resM := []) (p := 4) (lim := limT) (clim := climD) (cp := [])
    (Rc := scratch st1.data duplexStack) ok_wO_dup.1 (fun st2 hq ↦ ?_)).mono
    fun st2 h' ↦ ⟨_, h', by rw [hg']⟩
  obtain ⟨hch, hfs2, hso2, hsv2, hdf2⟩ := hq
  rw [hrsi1, hrdi1] at hso2
  rw [hrsi1] at hfs2
  rw [hrdi1] at hch
  have hno := base_out h hN (c := hO.toCut) rfl hcst.lab hA.fixed.base hdi hsi
  have hbelow : ∀ a, scratch st1.data duplexStack a → OutQ N σ m0 a := fun a ha ↦ by
    refine .inr ?_
    unfold scratch at ha
    rw [hrsp1, hDS, inRange_iff (by rw [hS296]; omega), hS296] at ha
    unfold NewVec.Below
    rw [inRange_iff (by rw [hsN]; omega), hsN]
    simp only [frameSize]
    omega
  refine ⟨⟨hso2.mono fun a ha ↦ ?_, fun a ha ↦ .inl (hbelow a ha),
    fun r b n hr i hi ha ↦ hno r b n hr i hi (hbelow _ ha), Kept.toRel hsv2.2, hsv2.1⟩,
    (fun c hc ↦ by cases hc), fresh2_none (Nat.le_of_eq rfl), (fun q hq ↦ by cases hq),
    bounds_align h (c := dC) rfl rfl (by rw [hg']; exact hl),
    (fun a ha ↦ ha.elim
      (fun ha ↦ .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) ok_wO_dup.2.2.1 ha))
      (fun ha ↦ .inr (.inl (by rw [hg']; exact ha)))),
    ?_⟩
  · rcases ha with ha | ha | ha
    · rw [inRange_iff (by have := hl.pre.psNw; simp only [stateSize]; omega)] at ha
      simp only [stateSize] at ha
      exact .inl ⟨(2, 0, 240), by simp [climD], reg m0 .rsi, 240, hb2, by dsimp only; omega, by dsimp only; omega⟩
    · rw [inRange_iff (by rw [h40]; simp only [scalarSize]; omega), h40] at ha
      simp only [scalarSize] at ha
      exact .inl ⟨(0, 40, 64), by simp [climD], g 17, 184, hb0, by dsimp only; omega, by dsimp only; omega⟩
    · exact .inr (.inl ha)
  · rw [hg']
    refine ⟨hcst1.step hl hN hsv2.2 (hdf2.trans hmal1.df.symm) hso2 hlt (fun a ha ↦ .inl (hDW a ha)) fun _ _ ↦ rfl,
      f, out, s, ⟨ho.len, ho.lt, ho.fuel, ho.small,
        hel1.keep hl (Nat.le_of_eq ho.len) (Nat.le_of_lt hlt) hso2 (fun a ha ↦ .inl (hDW a ha)), ho.drv⟩, ?_, ?_⟩
    · rw [SampleVec.sampled_none hgr]; exact hfs2
    · rw [SampleVec.sampled_none hgr]; exact hch

/-- **From the outer head**: one challenge in the frame. -/
theorem edgeO (h : CallPre rt N σ sp pf os ph D m0) (hSm : Sm + frameSize ≤ N) (hD : DuplexSpec)
    (hND : duplexStack + frameSize ≤ N) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (OutQ N σ m0) Hh hO (PO rt Sm N σ sp pf D m0) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k m0 frameSize (OutQ N σ m0) Hh dC (PD rt Sm N σ sp pf D m0) g' st' (rtRel σ.own) ∧
        g' 28 = g 28) st := by
  refine At2.walk hp hA wO ⟨rfl, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ edgeO_dup h hSm hD hND hA hm (fun he ↦ ?_) hpc,
      fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (edgeO_copy h (by omega) hA hm (eq_cond hc.1) hpc), trivial⟩
  have hc1 := hc.1
  simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, he, beq_self_eq_true, Bool.not_true] at hc1
  cases hc1

/-! ## To the inner head -/

omit [Host] in
/-- The positions to take, `min(per, count - R12)`. -/
theorem take_apply {n c p : BitVec 64} (hc : c.toNat ≤ n.toNat) :
    (if (!(CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 n c) p)) = true then p else BinOp.apply .sub .W64 n c).toNat =
      min p.toNat (n.toNat - c.toNat) := by
  have hs : (BinOp.apply .sub .W64 n c).toNat = n.toNat - c.toNat := by
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr hc)
  simp only [CmpOp.apply, low_W64, BitVec.ult, hs]
  by_cases hlt : n.toNat - c.toNat < p.toNat
  · simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs]
    omega
  · simp only [hlt, decide_false, Bool.not_false, ↓reduceIte]
    omega

omit [Host] in
/-- The alias of the inner head: the block's next word is region 4. -/
theorem alias_inner [Kraken.Labels] {g : Nat → BitVec 64} {d : MachineData} {ret : BitVec 64}
    (h30 : g 30 = g 21 + BitVec.ofNat 64 (8 * (g 28).toNat)) :
    ∀ q ∈ hI.aliases, q.1.eval (hI.env g d ret) = (hI.env g d ret).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have hb : (hI.env g d ret).base 4 = g 30 := by simp [Env.base, regions_loop (c := hI.toCut) rfl]
  intro q hq
  rw [show hI.aliases = [(.bin .add .W64 bufS (.bin .mul .W64 (.var 28) (.lit 8)), 4, 0)] from rfl,
    List.mem_singleton] at hq
  subst hq
  rw [hb, h30]
  show BinOp.apply .add .W64 (g 21) (BinOp.apply .mul .W64 (g 28) (BitVec.ofNat 64 8)) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.mul_comm, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact (BitVec.add_zero _).symm

omit [Host] in
/-- The bound of the inner head: the position's first limb is one of the challenge's. -/
theorem bounds_inner [Kraken.Labels] {g : Nat → BitVec 64} {d : MachineData} {ret : BitVec 64} {t : Nat} (ht : t < 192)
    (h32 : g 32 = BitVec.ofNat 64 t) : ∀ q ∈ hI.bounds, (q.1.eval (hI.env g d ret)).toNat < q.2 := by
  intro q hq
  rw [show hI.bounds = [(.bin .shr .W64 (.var 32) (.lit 6), 3)] from rfl, List.mem_singleton] at hq
  subst hq
  show (BinOp.apply .shr .W64 (g 32) (BitVec.ofNat 64 6)).toNat < 3
  rw [h32]
  exact limb_lt t ht

/-- **After the challenge**: its limbs and a zero limb in the frame, then the inner head with no position of it out.
The other leaf needs `R12 = count`, and a position is left. -/
theorem edgeD (h : CallPre rt N σ sp pf os ph D m0) (hN : frameSize ≤ N) (hp : Placed code k) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 frameSize (OutQ N σ m0) Hh dC (PD rt Sm N σ sp pf D m0) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k m0 frameSize (OutQ N σ m0) Hh hI (PI rt Sm N σ sp pf D m0) g' st' (rtRel σ.own) ∧
        g' 28 = g 28) st := by
  obtain ⟨hcst, f, out, s, ho, hfs, hch⟩ := hA.p
  have hvars : (dC.envAt k g st.data).vars = g := rfl
  have hreg : (dC.envAt k g st.data).regions = _ := regions_base (c := dC.toCut) rfl
  have hdi : g Reg64.rdi.idx = reg m0 .rdi := hA.fixed.regs .rdi
  have hsi : g Reg64.rsi.idx = reg m0 .rsi := hA.fixed.regs .rsi
  have h2 : g 2 = reg m0 .rcx := hA.fixed.regs .rcx
  have hl := qnums h hN hcst.mal hcst.ne hA.fixed.base
  have hb0 : (dC.envAt k g st.data).regions[0]? = some (g 17, 184) := by rw [hreg]; rfl
  have hb2 : (dC.envAt k g st.data).regions[2]? = some (reg m0 .rsi, 240) := by rw [hreg, hsi]; rfl
  have hlt : (g 28).toNat < nOf m0 := ho.len ▸ ho.lt
  have hd1 := h.d1
  have hd64 := h.d64
  refine At2.walk hp hA wD ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨_, hc, _⟩ ↦ ?_, fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · exfalso
    have hc1 := hc.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, hvars, beq_iff_eq] at hc1
    rw [show g 2 = reg m0 .rcx from h2] at hc1
    rw [← hc1] at hlt
    exact Nat.lt_irrefl _ hlt
  have hlen : (sampled s).1.toBytes.length = 24 := NativeProver.Transcript.length_toBytes _
  have hlo := copy24_at hm hb0 (o := 40) (by omega) hlen (by rw [Env.base_eq hb0]; exact hch) ok_wD.2.2.1
  have hz := hm.bytesAt_write (n := 8) hb0 (o := 64) (by omega) ok_wD.2.2.2.1
  have hlimbs : Limbs st'.data.dmem (g 17 + BitVec.ofNat 64 40) (sampled s).1 := by
    refine BytesAt.append hlo ?_
    rw [hlen, addr_add, ← SampleVec.byteOf_zero_bytes]
    exact hz
  have hfs' := fsAt_none hm hb2 hfs ok_wD.2.2.2.2
  have hso := hm.sameOutside_within hA.wf (SampleVec.edgeOkF_writes ok_wD.1)
  have hk := hm.kept_ro hA.wf
  have hV : ∀ a, InLim (dC.envAt k g st.data) lim0 a → Low N m0 a ∨ El (g 21) (g 28).toNat a := fun a ha ↦
    .inl (lim_base hl hdi hsi (c := dC.toCut) rfl (by decide) (by decide) ha)
  obtain ⟨g', hg'⟩ : ∃ g', g' = gOf σD (dC.envAt k g st.data) := ⟨_, rfl⟩
  have hkeep : ∀ j ∈ [18, 21, 42, 43, 44], g' j = g j := fun j hj ↦ by
    rw [hg']
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> rfl
  have h17 : g' 17 = g 17 := by rw [hg']; rfl
  have h28 : g' 28 = g 28 := by rw [hg']; rfl
  have h21 := hkeep 21 (by decide)
  have h30 : g' 30 = g' 21 + BitVec.ofNat 64 (8 * (g' 28).toNat) := by
    rw [h21, h28, hg']
    show BinOp.apply .add .W64 (g 21) (BinOp.apply .mul .W64 (g 28) (BitVec.ofNat 64 8)) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.mul_comm, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h32 : g' 32 = BitVec.ofNat 64 0 := by rw [hg']; rfl
  have h33 : g' 33 = BitVec.ofNat 64 0 := by rw [hg']; rfl
  have hper : (g 44).toNat = 192 / D := by
    rw [hcst.per, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
  have h34 : g' 34 = BitVec.ofNat 64 (min (192 / D) (nOf m0 - out.length)) := by
    apply BitVec.eq_of_toNat_eq
    rw [hg']
    refine (take_apply (n := g 2) (c := g 28) (p := g 44) (by rw [h2]; exact Nat.le_of_lt hlt)).trans ?_
    rw [hper, h2, ← ho.len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _)
      (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide))
  have hp3 : 0 < 192 / D := Nat.div_pos (by omega) hd1
  have hlt' := ho.lt
  have hfu := ho.fuel
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  have hdr := ho.drv
  unfold Drives at hdr
  rw [drive_step ho.lt] at hdr
  have hcst' := hcst.step hl hN hk hm.df hso hlt hV hkeep
  have hel' := ho.el.keep hl (Nat.le_of_eq ho.len) (Nat.le_of_lt hlt) hso hV
  have h17' : g' 17 + BitVec.ofNat 64 frameSize = rspOf m0 := by rw [h17]; exact hA.fixed.base
  have hdi' : g' Reg64.rdi.idx = reg m0 .rdi := by rw [hg']; exact hdi
  have hsi' : g' Reg64.rsi.idx = reg m0 .rsi := by rw [hg']; exact hsi
  refine .done _ ⟨g', ?_, h28⟩
  have hfin : PI rt Sm N σ sp pf D m0 g' st'.data := by
    refine ⟨hcst', h30, f', out, (sampled s).1, (sampled s).2, 0, min (192 / D) (nOf m0 - out.length),
      ⟨rfl, ho.lt, by omega, by rw [h28, Nat.add_zero]; exact ho.len, by rw [h32, Nat.zero_mul], h33, h34, by omega,
        ho.small, ?_, hdr⟩, hfs', by rw [h17]; exact hlimbs⟩
    rw [h21, show wins D (sampled s).1 0 = [] from rfl, List.append_nil]
    exact hel'
  have hfr := elem_fresh h hN hcst'.mal hcst'.ne hcst'.lab h17' hdi' hsi' (c := (g' 28).toNat)
    (by rw [h28]; exact hlt) h30
  have hal := fun d ret ↦ alias_inner (g := g') (d := d) (ret := ret) h30
  have hbd := fun d ret ↦ bounds_inner (g := g') (d := d) (ret := ret) (t := 0) (by decide) h32
  have hHh : ∀ a, Hh g a → Hh g' a := fun a ha ↦ by unfold Hh at *; rw [h21, h28]; exact ha
  subst hg'
  exact hA.nextF (H' := Hh) (P' := PI rt Sm N σ sp pf D m0) (B := hI) hm hpc ok_wD.1 hfr (hal _ _) (hbd _ _)
    (fun a ha ↦ ha.elim (fun ha ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_wD.2.1 ha)) fun ha ↦ .inr (hHh a ha))
    hfin

end

end

end ProverAsm.Transcript.X64Tier.SampleQueries
