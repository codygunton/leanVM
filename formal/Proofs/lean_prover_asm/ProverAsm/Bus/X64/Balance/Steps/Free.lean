module

public import ProverAsm.Bus.X64.Balance.Steps.Reserve
import Elf.X64.Sym.Cfg.RtPost

/-!
# `prove_balance`'s part B: a block freed

`StateB.shrink`: the state's facts across a call that takes back blocks `blk` of the blocks (`free`), the older
blocks' bytes kept.

`free_stepB`: a call leaf `free(p)` (`FreeSpec`) of one of the blocks `x` (its address in RDI), from a cut with the
frame's regions only, returning at `c.B` (the frame's regions only): at `c.B` with `BaseB c.B Q'`, given, after the
return with the runtime at `σ'`, the blocks `L.erase x` and their bytes kept, `Q'`.
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Commit.X64 (toNat_sub_ofNat unm_of_kept)

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {σ : RtState}

/-- **The state's facts across a call that takes back the newest blocks** `blk` of the blocks, entered at the
frame's base with `Sr` bytes of stack: the call's gift on the entry's stack or in `blk`, the runtime owning none of
it but `blk`'s bytes; `blk` no longer live. The older blocks' bytes kept. -/
theorem StateB.shrink (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) {d1 d2 : MachineData}
    (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz) {blk L0 : List (BitVec 64 × Nat)}
    (hs : StateB rt σ0 m0 a σ (blk ++ L0) d1) {σ' : RtState} {G Gr : BitVec 64 → Prop}
    (hpost : RtPostGive rt Sr σ σ' G Gr d1 d2) (hGr : ∀ p, Gr p → InRegions blk p)
    (hG : ∀ p, G p → scratchRet m0 S p ∨ InRegions blk p)
    (hGo : ∀ p, G p → σ'.own p → InRegions blk p) (hlive : σ'.live = blk.foldl List.erase σ.live) :
    StateB rt σ0 m0 a σ' L0 d2 ∧ ∀ q, InBlk L0 q → d2.dmem.get? q = d1.dmem.get? q := by
  obtain ⟨hrt, hk0, hB, hin, hls⟩ := hs
  have hfr := hpost.2.2.2.1
  have hk := hpost.keepGive
  obtain ⟨-, hpL0, hap⟩ := List.pairwise_append.mp hB.1
  have hsrc : ∀ p, InRegions blk p → σ0.own p ∨ Unm m0 p := fun p ⟨x, hx, hp⟩ => by
    obtain ⟨-, ⟨-, hnwO, hsrcO⟩, -⟩ := hB.2 x (List.mem_append_left _ hx)
    rw [inRange_iff hnwO] at hp
    obtain ⟨i, hi, rfl⟩ := addr_of_range hp.1 hp.2
    exact (hsrcO i hi).1
  have hstk : ∀ p, scratchRet m0 S p → ¬(σ0.own p ∨ Unm m0 p) := fun p hp =>
    not_src (stack_entry h hp).1 (stack_entry h hp).2
  have hblk : ∀ q, InBlk L0 q → d2.dmem.get? q = d1.dmem.get? q := fun q hq => hfr q fun hc => by
    obtain ⟨hsq, hno, hmq⟩ := blk_byte hB (InBlk.of_append_right hq)
    rcases hc with hc | hc | hc | hc
    · exact hno hc
    · exact hstk q (scratch_byte h hSr hd hc).2 hsq
    · rcases hG q hc with hc | ⟨x, hx, hc⟩
      · exact hstk q hc hsq
      · obtain ⟨y, hy, h3, h4⟩ := hq
        have hxy := hap x hx y hy
        rw [inRange_iff (hB.2 x (List.mem_append_left _ hx)).2.1.2.1] at hc
        unfold Apart at hxy
        omega
    · rw [Option.isNone_iff_eq_none.mp hc] at hmq
      cases hmq
  have hown : ∀ q, σ'.own q → σ0.own q ∨ Unm m0 q := fun q hq => by
    rcases hpost.2.2.2.2.1 q hq with h1 | h1 | h1
    · exact hrt.2.2 q h1
    · exact hk0.isNoneRt h1
    · exact hsrc q (hGo q h1 hq)
  have hla := hpost.2.2.1
  have hmemL : ∀ x ∈ L0, x ∈ σ'.live := fun x hx => by
    rw [hlive]
    exact mem_foldl_erase blk _ (hB.2 x (List.mem_append_right _ hx)).2.2 fun y hy he => by
      have hxy := hap y hy x hx
      have hx0 := (hB.2 x (List.mem_append_right _ hx)).1
      rw [he] at hxy
      unfold Apart at hxy
      omega
  refine ⟨⟨⟨hpost.2.1, ⟨hla, hpost.got, hpost.threads.1.trans hrt.2.1.2.2.1, hpost.threads.2.trans hrt.2.1.2.2.2⟩,
      hown⟩, hk0.trans_rt hk (fun _ h => h) (fun q hq => hq.elim (hrt.2.2 q) fun hq => hsrc q (hGr q hq)),
      ⟨hpL0, fun x hx => ?_⟩, fun q hq => ?_, ?_⟩, hblk⟩
  · obtain ⟨hxn, ⟨hmx, hnwx, hsx⟩, -⟩ := hB.2 x (List.mem_append_right _ hx)
    exact ⟨hxn, ⟨fun i hi => by rw [hblk _ (inBlk_of hx hnwx hi)]; exact hmx i hi, hnwx,
        fun i hi => ⟨(hsx i hi).1, hla.1 x (hmemL x hx) i hi⟩⟩,
      hmemL x hx⟩
  · obtain ⟨hmq, hnq, hsq⟩ := input_byte h hq
    refine (hfr q fun hc => ?_).trans (hin q hq)
    rcases hc with hc | hc | hc | hc
    · exact entry_not_own hrt hmq hnq hc
    · exact hsq (scratch_byte h hSr hd hc).2
    · rcases hG q hc with hc | hc
      · exact hsq hc
      · exact not_src hmq hnq (hsrc q hc)
    · have := hk0.getRt hnq hmq
      rw [Option.isNone_iff_eq_none.mp hc] at this
      cases this
  · refine hls.step (fun b hb hb1 => ?_) fun b hb => .inl ?_
    · rw [hlive]
      exact mem_foldl_erase blk _ hb1 fun y hy he =>
        Blocks.not_old (pre_rt h.toBalanceEntry) hB (List.mem_append_left _ hy) (he ▸ hb)
    · rw [hlive] at hb
      exact mem_of_foldl_erase blk _ hb

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- **`free(p)` of one of the blocks** `x` (its address in RDI), from `A` (the frame's regions only) with `BaseB A Q`,
returning at `c.B` (the frame's regions only): at `c.B` with `BaseB c.B Q'`, given, after the return, the runtime at
`σ'`, the blocks `L.erase x`, their bytes kept, and `Q'`. -/
theorem free_stepB (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hfree : FreeSpec rt Sr)
    {A : Cut2} {Q Q' : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A (BaseB rt S σ0 m0 a A Q) g st (rtRel σ0.own))
    (hrsA : A.rs = rsF ++ []) (hlabA : A.labels = labsF) {c : CallB} {lf : Leaf}
    (hok : leafOk A (.callTo c) lf = true) {st1 : MachineState} (hl : lf.Holds (A.envAt k g st.data) k st1)
    (hstop : lf.stop = .call "free" c.B.i) (hp7 : c.p = 7) (hcp : c.cp = []) (hclim : c.clim = []) (hwsc : c.ws =
      some [⟨0, 0, 8, .retAddr⟩])
    (hrsB : c.B.rs = rsF ++ []) (hbdB : c.B.bounds = alignF ++ []) (halB : c.B.aliases = [])
    {x : BitVec 64 × Nat} (hQ : ∀ σ L, Q σ L g st.data → x ∈ L) (hrdi : reg st1.data .rdi = x.1)
    (hB : ∀ (st2 : MachineState) σ σ' L, Q σ L g st.data → StateB rt σ0 m0 a σ' (L.erase x) st2.data →
      (∀ q, InBlk (L.erase x) q → st2.data.dmem.get? q = st.data.dmem.get? q) →
      Q' σ' (L.erase x) (c.ghosts A lf.S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c.B
      (BaseB rt S σ0 m0 a c.B Q') g' st2 (rtRel σ0.own)) st1 := by
  have hS : fsz ≤ S := by omega
  obtain ⟨hlim, hlow, hex, hrsp⟩ := leafOk_call_low hok
  have hw := leafOk_call_within hok
  have hws := leafOk_call_ws hwsc hok
  obtain ⟨hdf, hargs, σ, L, hs, hreg, hq⟩ := hA.p
  have hxL := hQ σ L hq
  have hperm : L.Perm ([x] ++ L.erase x) := List.perm_cons_erase hxL
  have hm := hl.1
  have h0 : A.rs[0]? = some (17, fsz + 72) := by rw [hrsA, List.append_nil, rsF_eq]; rfl
  have hb0 := region0 hA h0 (d := st.data)
  have hs1 := StateB.leaf h hS hA hreg hs hm hw (limOk_of hlim)
  have hrsp1 := call_rsp hA h0 hm hrsp
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hkB : ∀ q, InBlk L q → st1.data.dmem.get? q = st.data.dmem.get? q :=
    blk_kept h hS hA hreg hs1.2.2.1 hm hw (limOk_of hlim) (by unfold limOf; rw [hws]; rfl)
  have hB1 : Blocks σ0 m0 σ st1.data ([x] ++ L.erase x) :=
    ⟨(hperm.pairwise_iff fun h => Or.symm h).mp hs1.2.2.1.1, fun y hy => hs1.2.2.1.2 y (hperm.mem_iff.mpr hy)⟩
  obtain ⟨hxn, ⟨hmapx, hnwx, hsrcx⟩, hlivex⟩ := hB1.2 x (List.mem_append_left _ List.mem_cons_self)
  have hx0 : x.1 ≠ 0 := (hs1.1.2.1.1.2.2 _ hlivex).2.2.1
  have hsrc : ∀ q, InRegions [x] q → σ0.own q ∨ Unm m0 q := fun q ⟨y, hy, hq⟩ => by
    rw [List.mem_singleton] at hy
    subst hy
    rw [inRange_iff hnwx] at hq
    obtain ⟨j, hj, rfl⟩ := addr_of_range hq.1 hq.2
    exact (hsrcx j hj).1
  have hpre : FreePre rt Sr σ x.2 st1.data ∧ st1.data.df = false :=
    ⟨⟨callee_rtPre h.toBalanceEntry hSr hrsp1 hs1.2.1 hs1.1, .inr ⟨by rw [hrdi]; exact hlivex,
      by rw [hrdi]; exact hmapx,
      by rw [hrdi]; exact hnwx, fun i hi hs => by
        rw [hrdi] at hs
        have hs' := (callee_stack h.toBalanceEntry hSr hrsp1 hs).1
        exact not_src (stack_entry h hs').1 (stack_entry h hs').2 (hsrcx i hi).1⟩⟩, hm.df.trans hdf⟩
  have he : callEntry (A.envAt k g st.data) lf.stop = some (Kraken.Labels.label! "free") := by
    rw [hstop]; rfl
  refine (Balance.At2.callStep (Stp := fun _ => False) hA hok hl he
    (Qc := fun m m' => FreePost rt Sr σ x.2 m m' ∧ m'.df = false)
    (fun m hm => (hfree σ x.2 m hm).mono fun _ h => .inl h) hpre
    (Rc := fun q => σ.own q ∨ scratch st1.data Sr q ∨ InRegions [x] q ∨ (st1.data.dmem.get? q).isNone)
    (H' := Hp σ0 m0) (P' := BaseB rt S σ0 m0 a c.B Q') (fun _ _ h => .inl h) fun st2 hq2 => ?_).mono
    fun _ h => ⟨_, h.resolve_right id⟩
  obtain ⟨⟨σ', hpost', -⟩, hdf2⟩ := hq2
  rw [hrdi] at hpost'
  obtain ⟨-, hpost', hlive⟩ := hpost'.resolve_left fun h0 => hx0 h0.1
  have hcall := rt_call_eff_mix (B := c.B)
    (g' := c.ghosts A lf.S (A.envAt k g st.data) st2.data) (p := 7) h hSr hA h0 hrsp1 hk1 hs1.1 hpost'
    (Gx := InRegions [x]) (clim := [])
    (fun q hq => .inr ⟨x, List.mem_singleton_self _, hq⟩) hsrc (fun q hq => ⟨x, List.mem_singleton_self _, hq⟩)
    (fun r b n hr j hj hc => by
      rcases Nat.lt_or_ge r 7 with h7 | h7
      · have := old_byte h hS hreg (.inl h7) hr j hj
        exact not_src this.1 this.2 (hsrc _ hc)
      · exact (no_new (by rw [hrsA]; rfl) h7 hr).elim)
    (fun r b n hr j hj => RegOk.bytes h hS hreg hs1.1 hs1.2.2.1 hr hj)
  obtain ⟨hs2, hkeep⟩ := StateB.shrink h hSr hrsp1 ⟨hs1.1, hs1.2.1, hB1, hs1.2.2.2⟩ hpost'
    (fun q hq => ⟨x, List.mem_singleton_self _, hq⟩) (fun q hq => .inr ⟨x, List.mem_singleton_self _, hq⟩)
    (fun q hq _ => ⟨x, List.mem_singleton_self _, hq⟩)
    (by rw [hlive]; rfl)
  set g' := c.ghosts A lf.S (A.envAt k g st.data) st2.data with hg'
  have hg : ∀ j < 31, g' j = g j := fun j hj => gC_low hlow hex _ _ hj
  have hregB : RegOk σ0 S m0 c.B entryB g' (L.erase x) :=
    regOkB_of h hA hrsA hlabA hg hrsB fun r b n h7 hb => (no_new (by rw [hrsB]; rfl) h7 hb).elim
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 fsz := base17 hA
  have h0B : (c.B.envAt k g' st2.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72) := by
    show (c.B.regions _)[0]? = _
    rw [Cut.regions_get, hrsB, List.append_nil, rsF_eq]
    simp only [List.getElem?_cons_zero, Option.map_some, hg 17 (by decide), h17]
  have hposC : c.B.rs.all (0 < ·.2) = true := by rw [hrsB]; decide
  exact ⟨by rw [hp7, hclim]; exact hcall, (fun q hq => by rw [hcp] at hq; cases hq),
    hp7 ▸ freshB h hS hregB hs2.2.2.1 (fun q hq => by simpa using List.all_eq_true.mp hposC q hq)
      (fun r h7 hr => absurd hr (by rw [hrsB]; show ¬r < 7; omega))
      (fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new (by rw [hrsB]; rfl) h7 hb).elim),
    (fun _ hq => by rw [halB] at hq; cases hq),
    fun q hq => alignF_ok h hS h0B q (by rw [hbdB, List.append_nil] at hq; exact hq), hdf2,
    fun j hj => (hg _ (by omega)).trans (hargs j hj), σ', L.erase x, hs2, hregB,
    hB st2 σ σ' L hq hs2 fun q hq => (hkeep q hq).trans (hkB q (by
      obtain ⟨y, hy, h1, h2⟩ := hq
      exact ⟨y, List.mem_of_mem_erase hy, h1, h2⟩))⟩

end

end

end ProverAsm.Bus.X64.Balance.Steps
