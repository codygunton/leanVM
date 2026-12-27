module

public import ProverAsm.Bus.X64.Balance.SamplesStep

/-!
# `leaf::prove_balance`: a sample's call of `duplex`

`sample_call`: from a leaf of a walk from a cut of the samples after `j` draws, `duplex`'s precondition holds, and after
it the next cut's facts after `j + 1` draws. The two slots `duplex` writes, `272(%rsp)` and `1216(%rsp)`, are 16-aligned
(`alignS_ok`), RSP 8 above a multiple of 16 at the entry.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64
open ProverAsm.Statement.Whir ProverAsm.Model.Bus.Balance
open ProverAsm.Statement.TranscriptTier (FsAt RcAt rcSize duplexStack duplexed DuplexSpec DuplexPre)
open ProverAsm.Transcript.X64Tier (LimbsAt sampledN_ground sampledN_duplex getD_sampledN_succ getD_sampledN_last
  sampled_none limbsAt_of)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverX64V3Clmul.Bus ProverX64V3Clmul.Bus.LeafProveBalance

local notation "rcAddr" => ProverAsm.Statement.TranscriptTier.rcAddr

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] {m0 : MachineData}

/-- The challenge's slot at `o` of region 0. -/
def outA (m0 : MachineData) (o : Nat) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o

/-- A 16-aligned frame slot meets `alignFactAt`. -/
theorem alignAt_ok {env : Env} {o : Nat} (h : (env.base 0 + BitVec.ofInt 64 (o : Int)).toNat % 16 = 0) :
    ((alignFactAt 0 o 16).1.eval env).toNat < (alignFactAt 0 o 16).2 := by
  simp only [alignFactAt, Sym.eval, BinOp.apply]
  generalize env.base 0 + BitVec.ofInt 64 (o : Int) = x at h ⊢
  simp [ext, low, Width.bits]
  rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The frame's aligned slots meet `alignS`, RSP 8 above a multiple of 16 at the entry. -/
theorem alignS_ok {env : Env} (hb : env.base 0 = rspOf m0 - BitVec.ofNat 64 fsz) (h8 : (rspOf m0).toNat % 16 = 8)
    (hR : fsz ≤ (rspOf m0).toNat) : ∀ q ∈ alignS, (q.1.eval env).toNat < q.2 := by
  have hfz : fsz = 2464 := rfl
  have hlt := (rspOf m0).isLt
  have key : ∀ o : Nat, o < 2000 → o % 16 = 8 → (env.base 0 + BitVec.ofInt 64 (o : Int)).toNat % 16 = 0 :=
      fun o ho h16 => by
    rw [hb, BitVec.ofInt_natCast, toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega),
      toNat_sub_ofNat (by omega)]
    omega
  intro q hq
  simp only [alignS, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact alignAt_ok (key 280 (by decide) (by decide))
  · exact alignAt_ok (key 1224 (by decide) (by decide))

end

/-- The regions of the samples' cuts after `malloc`: the frame's, the `FiatShamirState`, `w`'s block. -/
abbrev rsW : List (Nat × Nat) := rsS ++ [(79, 384)]

/-- The samples' regions, the frame's spelt out (`rsF_eq`): the kernel then never unfolds `c0`. -/
theorem rsS_eq : rsS = [(17, fsz + 72), (5, 120), (18, 8), (19, 8), (20, 8), (21, 8), (22, 8), (30, 240)] := by
  rw [rsS, rsF_eq]; rfl

theorem rsW_eq : rsW = [(17, fsz + 72), (5, 120), (18, 8), (19, 8), (20, 8), (21, 8), (22, 8), (30, 240), (79, 384)]
    := by
  rw [rsW, rsS_eq]; rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- The `FiatShamirState`'s ghost (30, the eighth stack argument) is the `ProverState`'s address. -/
theorem g30_eq (h : BalanceEntry rt S σ0 a m0) {g : Nat → BitVec 64} (hargs : ArgsG g m0) :
    g 30 = psOf m0 := by
  have ht := arg_toNat (pre_frame h).2.2.2.2.1 (k := 7) (by decide)
  show g (23 + 7) = BitVec.ofNat 64 (stackArg m0 (7 + 1))
  rw [hargs 7 (by decide), ← ht, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A write of a sample's walk**: to the frame below the return address, the ground's tag, or `w`'s block. -/
theorem lim_cases (h : BalanceEntry rt S σ0 a m0) (hS : fsz ≤ S) {A : Cut2}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H A P g st (rtRel σ0.own))
    {rest : List (Nat × Nat)} (hrs : A.rs = rsS ++ rest) (h8 : ∀ x, rest[0]? = some x → x = (79, 384))
    (h30 : g 30 = psOf m0) (hnw : NoWrap (g 79) 384) {lim : List (Nat × Nat × Nat)}
    (hlim : ∀ q ∈ lim, q = (0, 0, fsz) ∨ q = (7, 0, 8) ∨ (q.1 = 8 ∧ q.2.2 ≤ 384)) {d : MachineData}
    {p : BitVec 64} (hp : InLim (A.envAt k g d) lim p) :
    scratchRet m0 S p ∨ InRange (psOf m0) 8 p ∨ InRange (g 79) 384 p := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hp
  have h0 : A.rs[0]? = some (17, fsz + 72) := by rw [hrs, rsS_eq]; rfl
  rcases hlim q hq with rfl | rfl | ⟨hq8, hle⟩
  · exact .inl (frame_lim h hS hA h0 ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2⟩).1
  · have e : (A.envAt k g d).regions[7]? = some (psOf m0, 240) := by
      show (A.regions g)[7]? = _
      rw [Cut.regions_get, hrs, rsS_eq, ← h30]
      rfl
    rw [e, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hnw8 : (psOf m0).toNat + 8 ≤ 2 ^ 64 :=
      Nat.le_trans (Nat.add_le_add_left (by decide) _) (ps_region h).1.1
    exact .inr (.inl ((inRange_iff hnw8).mpr ⟨Nat.le_trans (Nat.le_add_right _ _) h1, h2⟩))
  · have hb' : (A.regions g)[8]? = some (b, sz) := by rw [← hq8]; exact hb
    rw [Cut.regions_get, hrs, rsS_eq, List.getElem?_append_right (by simp)] at hb'
    obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.mp hb'
    rw [h8 x hx] at hxe
    simp only [Prod.mk.injEq] at hxe
    obtain ⟨rfl, rfl⟩ := hxe
    exact .inr (.inr ((inRange_iff hnw).mpr
      ⟨Nat.le_trans (Nat.le_add_right _ _) h1, Nat.lt_of_lt_of_le h2 (Nat.add_le_add_left hle _)⟩))

/-- **A sample's call of `duplex`**: from a leaf of a walk from a cut `A` of the samples after `j` draws, the
challenge's slot at `o` (`272(%rsp)` or `1216(%rsp)`), to `B` after `j + 1` draws, the challenge in ghosts
`80 + 3 j` on. -/
theorem sample_call (hD : DuplexSpec) (h : BalanceEntry rt S σ0 a m0) (hS : fsz ≤ S)
    (hDS : duplexStack + fsz ≤ S) {Q : (Nat → BitVec 64) → Prop}
    (hQ : ∀ g g' : Nat → BitVec 64, (∀ i < 78, g' i = g i) → Q g → Q g') {n j o : Nat} (ho : o = 280 ∨ o = 1224)
    {A B : Cut2} {rest : List (Nat × Nat)} {p : Nat} (hrsA : A.rs = rsS ++ rest)
    (hrest : (rest = [(79, 384)] ∧ p = 9) ∨ (rest = [] ∧ p = 8)) (hlabA : A.labels = labsF) (hrsB : B.rs = rsW)
    (hbnB : B.born = [7, 8])
    (halB : B.aliases = [(.var 30, 7, 0), (.var 79, 8, 0)]) (hbdB : B.bounds = alignS)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A P g st (rtRel σ0.own)) (hP : PSm rt σ0 m0 a Q n j g
      st.data)
    {lim : List (Nat × Nat × Nat)} (hlim : ∀ q ∈ lim, q = (0, 0, fsz) ∨ q = (7, 0, 8) ∨ (q.1 = 8 ∧ q.2.2 ≤ 384))
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call ProverAsm.Statement.TranscriptTier.duplexSym B.i))
    (hok : callOk2 [] [] (resD o j) A B p Sy lim (climD o) [] = true)
    (hcov : (A.dirty ++ lim ++ climD o).all (covered [] (exOf [] (resD o j)) A B) = true)
    (hw : writesWithin Sy lim = true) (hleaf : drawOk o Sy = true) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g',
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) B (PSm rt σ0 m0 a Q n (j + 1)) g' st2 (rtRel σ0.own)) st1
          := by
  have hfz : fsz = 2464 := rfl
  have hDS' : duplexStack = 296 := rfl
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have ho' : o + 24 ≤ fsz := by rcases ho with rfl | rfl <;> decide
  obtain ⟨σ, hb, hfs, hlimbs⟩ := hP
  have hL := hb.1
  have hnbw := hb.2.2.2.1
  have hargs := hL.2.1
  have hdf := hL.1
  have hgr : (sampledN a.ps.sponge j).2.ground = none := sampledN_ground (.inl (pre_ps h).2.1)
  have h30 := g30_eq h hargs
  have h0 : A.rs[0]? = some (17, fsz + 72) := by rw [hrsA, rsS_eq]; rfl
  have hb0 := region0 hA h0 (d := st.data)
  have hr7 : (A.envAt k g st.data).regions[7]? = some (psOf m0, 240) := by
    show (A.regions g)[7]? = _
    rw [Cut.regions_get, hrsA, rsS_eq, ← h30]
    rfl
  have h8 : ∀ x, rest[0]? = some x → x = (79, 384) := fun x hx => by
    rcases hrest with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp at hx
    exact hx.symm
  have hpsnw : NoWrap (psOf m0) 288 := (ps_region h).1.1
  unfold NoWrap at hpsnw
  -- the leaf
  simp only [drawOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hleaf
  obtain ⟨⟨⟨hrdiS, hrsiS⟩, hrspS⟩, htag⟩ := hleaf
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp := call_rsp hA h0 hm hrspS
  have hrdi : reg st1.data .rdi = outA m0 o := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdiS]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 _ = _
    rw [Env.base_eq hb0]
    unfold outA
    congr 1
  have hrsi : reg st1.data .rsi = psOf m0 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsiS]
    exact h30
  have hO : (outA m0 o).toNat = (rspOf m0).toNat - fsz + o := by
    unfold outA
    rw [toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]
  -- the walk: the frame, the ground's tag and `w`'s block
  have hwk := hm.sameOutside_within hA.wf hw
  have hcase := fun {p : BitVec 64} (hp : InLim (A.envAt k g st.data) lim p) =>
    lim_cases h hS hA hrsA h8 h30 hnbw.2.1 hlim hp
  have hs1 : SameOutside st.data.dmem st1.data.dmem (SampW m0 S g) := hwk.mono fun p hp => by
    rcases hcase hp with hx | hx | hx
    · exact .inl hx
    · exact .inr (.inl (ProverAsm.Transcript.X64Tier.InRange.mono hx (by decide)))
    · exact .inr (.inr hx)
  have hb1 := psm_keep h hb hs1 hk1 (hm.df.trans hdf)
  have hrt1 := hb1.1.2.2.2.2.2.2.2.1
  have hfs1 : FsAt st1.data.dmem (psOf m0) (sampledN a.ps.sponge j).2 := by
    refine ProverAsm.Transcript.X64Tier.FsAt.retag hfs hgr (fun i hi => ?_) fun i hi8 hi => ?_
    · have hbw := hm.bytesAt_write hr7 (o := 0) (n := 8) (by decide) (v := .lit 0) fun t ht => by
        rw [Nat.zero_add]; exact htag t ht
      have e := hbw i (by simp only [List.length_map, List.length_range]; exact hi)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, List.getElem_map, List.getElem_range] at e
      rw [e]
      simp [Sym.eval, Sym.byteOf]
    · refine hwk _ fun hp => ?_
      have hpi : (psOf m0 + BitVec.ofNat 64 i).toNat = (psOf m0).toNat + i := toNat_add_ofNat _ _ (by omega)
      rcases hcase hp with hx | hx | hx
      · exact (ps_facts h (ps240_in (ProverAsm.Transcript.X64Tier.inRange_add _ hi))).2.1 hx
      · rw [inRange_iff (by omega), hpi] at hx
        omega
      · exact ps_not_new h hnbw (ps240_in (ProverAsm.Transcript.X64Tier.inRange_add _ hi)) hx
  -- `duplex`'s precondition
  have hPc := callee_rtPre h hDS hrsp hk0 hrt1
  have hpre : DuplexPre (sampledN a.ps.sponge j).2 st1.data := by
    refine ⟨hm.df.trans hdf, hPc.1, hb1.2.2.2.2.2.2, by rw [hrsi]; exact hfs1, ?_, ?_⟩
    · rw [hrdi]
      intro i hi
      have hf := (frame_byte h hS (o := o + i)
        (by simp only [ProverAsm.Statement.Transcript.scalarSize] at hi; omega))
      rw [outA, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hk0.getRt hf.2.1 hf.1
    · rw [hrdi, hrsi, ProverAsm.Transcript.X64Tier.disjoint4_iff]
      obtain ⟨⟨-, hpst⟩, -, -⟩ := ps_region h
      obtain ⟨⟨hrnw, hrst⟩, -, hpr⟩ := rc_region h
      have hR : (rspOf st1.data - BitVec.ofNat 64 duplexStack).toNat = (rspOf m0).toNat - 2760 := by
        rw [hrsp, toNat_sub_ofNat (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]
        omega
      have hO' : (outA m0 o).toNat = (rspOf m0).toNat - 2464 + o := by rw [hO, hfz]
      have hif : (rspOf m0).toNat - S ≤ (rspOf m0).toNat - 2760 := by omega
      have h2464 : 2760 ≤ (rspOf m0).toNat := by omega
      unfold Apart at hpst hrst hpr
      unfold NoWrap at hrnw
      rw [toNat_sub_ofNat hS0] at hpst hrst
      simp only [ProverAsm.Statement.TranscriptTier.stackRegion, Apart, NoWrap, hR, hO',
        ProverAsm.Statement.Transcript.stateSize, ProverAsm.Statement.Transcript.scalarSize, rcSize, duplexStack]
        at hpr hrnw hrst ⊢
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  -- the call
  have hgr1 : (duplexed (sampledN a.ps.sponge j).2).ground = none := by
    have e := congrArg Prod.snd (sampledN_duplex hgr)
    simp only at e
    rw [← e]
    exact sampledN_ground (.inr (Nat.succ_pos j))
  refine Eventually.mono (At2.call (B := B) (H' := Hp σ0 m0) (P' := PSm rt σ0 m0 a Q n (j + 1)) hA hm hpc
    (hD (sampledN a.ps.sponge j).2) hpre rfl (σ := []) (res := []) (resM := resD o j) (p := p) (lim := lim)
    (clim := climD o) (cp := []) (Rc := scratch st1.data duplexStack) hok ?_) fun st2 h => ⟨_, h⟩
  rintro st2 ⟨hbytes2, hfs2, hso2, hsv2, hdf2⟩
  simp only [hrdi, hrsi] at hbytes2 hfs2 hso2
  set g' := gC [] [] (resD o j) (A.envAt k g st.data) st2.data with hg'
  -- `duplex`'s writes: the sponge, the challenge's slot, its stack
  have hout : ∀ {x : BitVec 64}, InRange (outA m0 o) ProverAsm.Statement.Transcript.scalarSize x →
      (rspOf m0).toNat - fsz + o ≤ x.toNat ∧ x.toNat < (rspOf m0).toNat - fsz + o + 24 := fun hx => by
    rw [inRange_iff (by rw [hO]; simp only [ProverAsm.Statement.Transcript.scalarSize]; omega), hO] at hx
    exact hx
  have hs2 : SameOutside st1.data.dmem st2.data.dmem (SampW m0 S g) := hso2.mono fun x hx => by
    rcases hx with hx | hx | hx
    · exact .inr (.inl hx)
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hx
      refine .inl ?_
      rw [outA, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (frame_byte h hS (by simp only [ProverAsm.Statement.Transcript.scalarSize] at hi; omega)).2.2
    · exact .inl (scratch_below h hDS hrsp hx).1
  have hb2 := psm_keep h hb1 hs2 hsv2.2 hdf2
  refine ⟨⟨fun x hx => ?_, fun x hx => .inl (callee_out h hDS hrsp hx), fun r b m hr i hi hsc => ?_,
      Kept.toRel hsv2.2, hsv2.1⟩,
    (fun c hc => by cases hc), ?_, fun q hq => ?_, ?_,
    fun x hx => hx.elim (fun hx => .inl (covered_all (gC_gok _ _ _ _ _) hcov hx)) (fun hx => .inr (.inl hx)),
    σ, ⟨hb2.congr hQ fun i hi => gC_resD_lt _ _ (by omega), ?_, fun i hi => ?_⟩⟩
  · -- the frame of the call: the tag's bytes `0` before and after
    by_cases ht : InRange (psOf m0) 8 x
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists ht
      rw [ProverAsm.Transcript.X64Tier.FsAt.tag_zero hfs2 hgr1 i hi,
        ProverAsm.Transcript.X64Tier.FsAt.tag_zero hfs1 hgr i hi]
    · refine hso2 x fun hc => hx ?_
      rcases hc with hc | hc | hc
      · rw [inRange_iff (by simp only [ProverAsm.Statement.Transcript.stateSize]; omega)] at hc
        rw [inRange_iff (by omega)] at ht
        simp only [ProverAsm.Statement.Transcript.stateSize] at hc
        exact .inl ⟨(7, 8, 240), by simp [climD], _, _, hr7, by dsimp only; omega, by dsimp only; omega⟩
      · obtain ⟨h1, h2⟩ := hout hc
        exact .inl ⟨(0, o, o + 24), by simp [climD], _, _, hb0,
          by dsimp only; rw [toNat_sub_ofNat (by omega)]; omega,
          by dsimp only; rw [toNat_sub_ofNat (by omega)]; omega⟩
      · exact .inr (.inl hc)
  · -- the cut's regions are off `duplex`'s stack
    obtain ⟨hret, -⟩ := scratch_below h hDS hrsp hsc
    rcases Nat.lt_or_ge r 7 with h7 | h7
    · exact regs_off7 h hS hDS hA (rest := (30, 240) :: rest)
        (by rw [hrsA, rsS, List.append_assoc]; rfl) hlabA hrt1 hrsp r h7 b m hr i hi (.inr hsc)
    have hrA : (A.regions g)[r]? = some (b, m) := hr
    rcases hrest with ⟨rfl, -⟩ | ⟨rfl, -⟩
    swap
    · rw [Cut.regions_get, hrsA] at hrA
      rcases Nat.lt_or_ge r 8 with h8' | h8'
      · interval_cases r
        simp only [rsS, rsF_eq, List.cons_append, List.nil_append, List.append_nil, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrA
        obtain ⟨rfl, rfl⟩ := hrA
        rw [h30] at hret
        exact (ps_facts h (ps240_in (ProverAsm.Transcript.X64Tier.inRange_add _ hi))).2.1 hret
      · rw [List.getElem?_eq_none] at hrA
        · cases hrA
        · simp only [rsS, rsF_eq, List.length_append, List.length_cons, List.length_nil]; omega
    rw [Cut.regions_get, hrsA] at hrA
    rcases Nat.lt_or_ge r 9 with h9 | h9
    swap
    · rw [List.getElem?_eq_none] at hrA
      · cases hrA
      · simp only [rsS, rsF_eq, List.length_append, List.length_cons, List.length_nil]; omega
    interval_cases r
    · simp only [rsS, rsF_eq, List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrA
      obtain ⟨rfl, rfl⟩ := hrA
      rw [h30] at hret
      exact (ps_facts h (ps240_in (ProverAsm.Transcript.X64Tier.inRange_add _ hi))).2.1 hret
    · simp only [rsS, rsF_eq, List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrA
      obtain ⟨rfl, rfl⟩ := hrA
      obtain ⟨hm', hn'⟩ := ret_entry h hret
      rcases (hnbw.2.2 i hi).1 with ho | hu
      · exact hn' ho
      · unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu] at hm'; cases hm'
  · -- `w`'s region: inherited, or new at the first call
    rcases hrest with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fresh2_none (by rw [hrsB, rsW_eq]; decide)
    have hnb2 := hb2.2.2.2.1
    have e79 : g' 79 = g 79 := gC_resD_lt _ _ (by omega)
    have hreg : ∀ r < 8, (B.regions g')[r]? = (A.regions g)[r]? := fun r hr => by
      rw [Cut.regions_get, Cut.regions_get, hrsB, hrsA]
      interval_cases r <;> simp only [rsW, rsS, rsF_eq, List.cons_append, List.nil_append,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, hg'] <;>
        rw [gC_resD_lt _ _ (by omega)] <;> rfl
    refine fresh2_new (by rw [hrsB, rsW_eq]; rfl) (by rw [hbnB]; decide)
      (show (B.regions g')[8]? = some (g 79, 384) by rw [Cut.regions_get, hrsB, rsW_eq, ← e79]; rfl) hnb2.1 hnb2.2.1
      (fun r2 b2 n2 hne hb2' _ => ?_) fun i hi => ?_
    · have hr8 : r2 < 8 := by
        rcases Nat.lt_or_ge r2 9 with h | h
        · omega
        · rw [Cut.regions_get, hrsB, List.getElem?_eq_none (by rw [rsW_eq]; simp; omega)] at hb2'
          cases hb2'
      rw [hreg r2 hr8] at hb2'
      rcases Nat.lt_or_ge r2 7 with h7 | h7
      · rw [regions_rsF hA (rest := (30, 240) :: []) (by rw [hrsA, rsS]; rfl) hlabA h7] at hb2'
        exact new_apart h hS hnb2 (by decide) hb2'
      · obtain rfl : r2 = 7 := by omega
        have e7 : (A.regions g)[7]? = some (psOf m0, 240) := hr7
        rw [e7, Option.some.injEq, Prod.mk.injEq] at hb2'
        obtain ⟨rfl, rfl⟩ := hb2'
        refine Classical.byContradiction fun hap => ?_
        obtain ⟨x, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart (by decide) (by decide) hap
        exact ps_not_new h hnb2 (ps240_in ((inRange_iff (by omega)).mpr ⟨h3, h4⟩))
          ((inRange_iff hnb2.2.1).mpr ⟨h1, h2⟩)
    · rcases (hnb2.2.2 i hi).1 with ho | hu
      · exact .inl (.inl ho)
      · exact .inr (Option.isNone_iff_eq_none.mp hu)
  · -- the aliases: the `FiatShamirState`'s and `w`'s bases
    rw [halB] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show g' 30 = (B.envAt k g' st2.data).base 7 + BitVec.ofInt 64 0
      rw [Env.base_eq (show (B.regions g')[7]? = some (g' 30, 240) by rw [Cut.regions_get, hrsB, rsW_eq]; rfl)]
      simp
    · show g' 79 = (B.envAt k g' st2.data).base 8 + BitVec.ofInt 64 0
      rw [Env.base_eq (show (B.regions g')[8]? = some (g' 79, 384) by rw [Cut.regions_get, hrsB, rsW_eq]; rfl)]
      simp
  · -- the aligned slots
    rw [hbdB]
    refine alignS_ok (m0 := m0) (Env.base_eq (show (B.regions g')[0]? = some (g' 17, fsz + 72) by
      rw [Cut.regions_get, hrsB, rsW_eq]; rfl) |>.trans ?_) h.align (by omega)
    rw [hg', gC_resD_lt _ _ (by omega)]
    exact base17 hA
  · -- the sponge after `j + 1` draws
    rw [sampledN_duplex hgr]
    exact hfs2
  · -- the challenges
    by_cases hij : i < j
    · rw [getD_sampledN_succ _ hij]
      intro t ht u hu
      rw [hg', gC_resD_lt _ _ (by omega)]
      exact hlimbs i hij t ht u hu
    · obtain rfl : i = j := by omega
      rw [getD_sampledN_last, sampled_none hgr]
      refine limbsAt_of (d := st2.data.dmem) (a := outA m0 o) (fun t ht => ?_) fun t ht => ?_
      · have hl := NativeProver.Transcript.length_toBytes (LeanVM.Protocol.Compile.challengeOf
            (duplexed (sampledN a.ps.sponge i).2).state)
        rw [hbytes2 t (by rw [hl]; exact ht), List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [hl]; exact ht), Option.getD_some]
      · rw [hg', gC_resD_t _ _ ht, Env.base_eq hb0, outA, BitVec.add_assoc, ← BitVec.ofNat_add]

end

end

end ProverAsm.Bus.X64.Balance
